-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
public import PowersSlicing.Proofs.Spherical
public import PowersSlicing.Proofs.ParallelSections
public import PowersSlicing.Proofs.EquatorialVar
public import PowersSlicing.Proofs.SmallDim11_12
public import PowersSlicing.Proofs.Cert.Cert7_10
public import PowersSlicing.Proofs.Cert.Cert3
public import PowersSlicing.Proofs.Cert.Cert4
public import PowersSlicing.Proofs.Cert.Cert5
public import PowersSlicing.Proofs.Cert.Cert6

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
open PowersSlicing.Cert.IA

namespace PowersSlicing.Proofs.SmallDim3_10

/-! # Proposition 4.1 for All Small Dimensions `3 ≤ n ≤ 12` (§4–§5)

Combines:
- `SmallDim11_12.prop_4_1_lower_11_12` (`n = 11, 12`)
- Kernel-verified single-threshold interval certificates `Cert7_10` (`n = 7, 8, 9, 10`)
- Kernel-verified multi-threshold radial & central certificates `Cert3..Cert6` (`n = 3, 4, 5, 6`)
to prove `prop_4_1_lower_proof` completely.
-/

private lemma sphereProb_isProb {n : ℕ} (hn : 3 ≤ n) : IsProbabilityMeasure (sphereProb n) := by
  constructor
  unfold sphereProb
  have hne : volume.toSphere (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    rw [hdim]
    have hvol : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    exact (ENNReal.mul_pos (by exact_mod_cast (show n ≠ 0 by omega)) hvol.ne').ne'
  have htop : volume.toSphere (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ≠ ⊤ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ball_lt_top.ne)
  rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne htop]

private lemma integrable_list_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {β : Type*}
    (l : List β) (f : β → α → ℝ) (hf : ∀ b ∈ l, Integrable (f b) μ) :
    Integrable (fun x => (l.map fun b => f b x).sum) μ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact (h1.add h2).congr (.of_forall fun x => by simp)

private lemma integral_list_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {β : Type*}
    (l : List β) (f : β → α → ℝ) (hf : ∀ b ∈ l, Integrable (f b) μ) :
    (∫ x, (l.map fun b => f b x).sum ∂μ) = (l.map fun b => ∫ x, f b x ∂μ).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := hf a (List.mem_cons_self ..)
    have h2 : Integrable (fun x => (t.map fun b => f b x).sum) μ :=
      integrable_list_sum t f fun b hb => hf b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add h1 h2, ih fun b hb => hf b (List.mem_cons_of_mem _ hb)]

/-- Strict pointwise inequality between two integrable functions on a probability space yields
strict integral inequality. -/
private lemma integral_lt_integral_of_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hlt : ∀ x, f x < g x) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hdiff_pos : ∀ x, 0 < g x - f x := fun x => sub_pos.mpr (hlt x)
  have hne : (μ Set.univ) ≠ 0 := by rw [measure_univ]; exact one_ne_zero
  have hint : Integrable (fun x => g x - f x) μ := hg.sub hf
  have hpos : 0 < ∫ x, (g x - f x) ∂μ := by
    have hnn : 0 ≤ᵐ[μ] fun x => g x - f x := .of_forall fun x => (hdiff_pos x).le
    have hge : 0 ≤ ∫ x, (g x - f x) ∂μ := integral_nonneg_of_ae hnn
    rcases hge.eq_or_lt with h0 | hlt0
    · exfalso
      have hae : (fun x => g x - f x) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
      have hbad : ∀ᵐ x ∂μ, False := by
        filter_upwards [hae] with x hx
        exact (hdiff_pos x).ne' hx
      exact hne (measure_mono_null (fun x _ => by simp) hbad)
    · exact hlt0
  rw [integral_sub hg hf] at hpos
  linarith

/-- Generic `DimConstsValid` prover for `3 ≤ C.n ≤ 10` from pure rational inequalities. -/
private theorem dimConstsValid_of_rat (C : DimConsts) (hn3 : 3 ≤ C.n) (hn10 : C.n ≤ 10)
    (haLo_pos : (0 : ℚ) < (C.aLo : ℚ) / (S : ℚ))
    (haLo_sq : ((C.aLo : ℚ) / (S : ℚ)) ^ 2 ≤ 2 / ((C.n : ℚ) + 1))
    (haHi_pos : (0 : ℚ) < (C.aHi : ℚ) / (S : ℚ))
    (haHi_sq : 2 / ((C.n : ℚ) + 1) ≤ ((C.aHi : ℚ) / (S : ℚ)) ^ 2)
    (hDLo_pos : (0 : ℚ) < (C.DLo : ℚ) / (S : ℚ))
    (hDLo_sq : ((C.DLo : ℚ) / (S : ℚ)) ^ 2 ≤ ((C.n : ℚ) + 1) * ((C.n : ℚ) + 2) / 6)
    (hDHi_pos : (0 : ℚ) < (C.DHi : ℚ) / (S : ℚ))
    (hDHi_sq : ((C.n : ℚ) + 1) * ((C.n : ℚ) + 2) / 6 ≤ ((C.DHi : ℚ) / (S : ℚ)) ^ 2)
    (hTHi_pos : 0 < C.THi)
    (hTHi_q : Cert.THi C.n ≤ (C.THi : ℚ) / (S : ℚ))
    (hinvT_pos : 0 < C.invTLo)
    (hinvT_q : ((C.invTLo : ℚ) / (S : ℚ)) * ((C.THi : ℚ) / (S : ℚ)) ≤ 1)
    (hALo_pos : 0 < C.ALo)
    (hALo_q : (C.ALo : ℚ) / (S : ℚ) ≤ ((C.aLo : ℚ) / (S : ℚ)) * (C.n : ℚ) * Cert.betaRat Cert.piHi C.n)
    (hAHi_q : ((C.aHi : ℚ) / (S : ℚ)) * (C.n : ℚ) * Cert.betaRat Cert.piLo C.n ≤ (C.AHi : ℚ) / (S : ℚ))
    (hcLo_pos : 0 < C.cLo)
    (hcLo_q : (C.cLo : ℚ) / (S : ℚ) ≤ 2 * Cert.kappaRat Cert.piLo (C.n - 1) / Cert.kappaRat Cert.piHi C.n)
    (hcHi_q : 2 * Cert.kappaRat Cert.piHi (C.n - 1) / Cert.kappaRat Cert.piLo C.n ≤ (C.cHi : ℚ) / (S : ℚ))
    (haNLo_pos : 0 < C.aNLo)
    (haNLo_q : (C.aNLo : ℚ) / (S : ℚ) ≤ ((C.aLo : ℚ) / (S : ℚ)) ^ C.n)
    (haNHi_q : ((C.aHi : ℚ) / (S : ℚ)) ^ C.n ≤ (C.aNHi : ℚ) / (S : ℚ))
    (hlinLo_pos : 0 < C.linLo)
    (hlinLo_q : (C.linLo : ℚ) / (S : ℚ) ≤ ((C.aLo : ℚ) / (S : ℚ)) ^ (C.n + 1))
    (hpowBase_q : ((C.aHi : ℚ) / (S : ℚ)) ^ C.n * ((C.AHi : ℚ) / (S : ℚ)) ≤ (C.powBaseHi : ℚ) / (S : ℚ)) :
    DimConstsValid C := by
  have hval_q : ∀ x : Int, (((x : ℚ) / (S : ℚ) : ℚ) : ℝ) = val x := by
    intro x; unfold val; push_cast; rfl
  have haLo_int : 0 < C.aLo := by
    have h := Rat.cast_lt (K := ℝ).mpr haLo_pos
    rw [Rat.cast_zero, hval_q] at h
    unfold val at h
    exact_mod_cast (div_pos_iff_of_pos_right S_pos).mp h
  have haLo_R : val C.aLo ≤ aConst C.n := by
    unfold aConst
    rw [← hval_q, show (2 : ℝ) / ((C.n : ℝ) + 1) = ((2 / ((C.n : ℚ) + 1) : ℚ) : ℝ) by push_cast; rfl]
    exact Cert.sqrt_lo_le haLo_pos.le haLo_sq
  have haHi_R : aConst C.n ≤ val C.aHi := by
    unfold aConst
    rw [← hval_q, show (2 : ℝ) / ((C.n : ℝ) + 1) = ((2 / ((C.n : ℚ) + 1) : ℚ) : ℝ) by push_cast; rfl]
    exact Cert.sqrt_le_hi haHi_pos.le haHi_sq
  have hD_eq : HConst C.n / Real.sqrt 3 = Real.sqrt (((((C.n : ℚ) + 1) * ((C.n : ℚ) + 2) / 6 : ℚ) : ℝ)) := by
    unfold HConst
    rw [← Real.sqrt_div (by positivity)]
    congr 1; push_cast; ring
  have hDLo_int : 0 < C.DLo := by
    have h := Rat.cast_lt (K := ℝ).mpr hDLo_pos
    rw [Rat.cast_zero, hval_q] at h
    unfold val at h
    exact_mod_cast (div_pos_iff_of_pos_right S_pos).mp h
  have hDLo_R : val C.DLo ≤ HConst C.n / Real.sqrt 3 := by
    rw [hD_eq, ← hval_q]; exact Cert.sqrt_lo_le hDLo_pos.le hDLo_sq
  have hDHi_R : HConst C.n / Real.sqrt 3 ≤ val C.DHi := by
    rw [hD_eq, ← hval_q]; exact Cert.sqrt_le_hi hDHi_pos.le hDHi_sq
  have hTHi_R : TConst C.n ≤ val C.THi :=
    le_trans (Cert.TConst_le_THi hn3 (by omega)) (by rw [← hval_q]; exact_mod_cast hTHi_q)
  have hinvT_R : val C.invTLo ≤ (TConst C.n)⁻¹ := by
    have h1 : val C.invTLo * val C.THi ≤ 1 := by
      have hq := Rat.cast_le (K := ℝ).mpr hinvT_q
      simpa [hval_q] using hq
    have h2 : val C.invTLo ≤ (val C.THi)⁻¹ := by
      rw [le_inv_comm₀ (val_pos hinvT_pos) (val_pos hTHi_pos), inv_eq_one_div,
        le_div_iff₀ (val_pos hinvT_pos)]
      linarith
    exact le_trans h2 (inv_anti₀ (Cert.TConst_pos C.n) hTHi_R)
  have hALo_R : val C.ALo ≤ AConst C.n := by
    have hq := Rat.cast_le (K := ℝ).mpr hALo_q
    rw [hval_q] at hq
    push_cast [hval_q] at hq
    unfold AConst
    have hb := Cert.betaRat_hi_le_betaConst C.n (by omega)
    have h1 : val C.aLo * (C.n : ℝ) ≤ aConst C.n * (C.n : ℝ) :=
      mul_le_mul_of_nonneg_right haLo_R (by positivity)
    have hb_nn : 0 ≤ (Cert.betaRat Cert.piHi C.n : ℝ) := by
      have hpos : 0 < val C.ALo := val_pos hALo_pos
      have ha : 0 < val C.aLo * (C.n : ℝ) := mul_pos (val_pos haLo_int) (by exact_mod_cast (show 0 < C.n by omega))
      nlinarith
    exact le_trans hq (mul_le_mul h1 hb hb_nn (mul_nonneg (le_trans (val_pos haLo_int).le haLo_R) (by positivity)))
  have hAHi_R : AConst C.n ≤ val C.AHi := by
    have hq := Rat.cast_le (K := ℝ).mpr hAHi_q
    rw [hval_q] at hq
    push_cast [hval_q] at hq
    unfold AConst
    have hb := Cert.betaConst_le_betaRat_lo C.n (by omega)
    have h1 : aConst C.n * (C.n : ℝ) ≤ val C.aHi * (C.n : ℝ) :=
      mul_le_mul_of_nonneg_right haHi_R (by positivity)
    have ha_nn : 0 ≤ val C.aHi * (C.n : ℝ) :=
      mul_nonneg (le_trans (le_trans (val_pos haLo_int).le haLo_R) haHi_R) (by positivity)
    exact le_trans (mul_le_mul h1 hb (Cert.betaConst_pos (by omega)).le ha_nn) hq
  have hcLo_R : val C.cLo ≤ ParallelSections.cConst C.n := by
    have hq := Rat.cast_le (K := ℝ).mpr hcLo_q
    rw [hval_q] at hq
    push_cast [hval_q] at hq
    unfold ParallelSections.cConst
    have hk1 := Cert.kappaRat_lo_le_kappa (C.n - 1)
    have hk2 := Cert.kappa_le_kappaRat_hi C.n
    have hk_pos : 0 < (Cert.kappaRat Cert.piLo (C.n - 1) : ℝ) := by exact_mod_cast Cert.kappaRat_lo_pos (C.n - 1)
    exact le_trans hq (div_le_div₀ (by linarith [Cert.kappa_pos (C.n - 1)]) (by linarith) (Cert.kappa_pos C.n) hk2)
  have hcHi_R : ParallelSections.cConst C.n ≤ val C.cHi := by
    have hq := Rat.cast_le (K := ℝ).mpr hcHi_q
    rw [hval_q] at hq
    push_cast [hval_q] at hq
    unfold ParallelSections.cConst
    have hk1 := Cert.kappa_le_kappaRat_hi (C.n - 1)
    have hk2 := Cert.kappaRat_lo_le_kappa C.n
    have hk_pos : 0 < (Cert.kappaRat Cert.piLo C.n : ℝ) := by exact_mod_cast Cert.kappaRat_lo_pos C.n
    exact le_trans (div_le_div₀ (by linarith [Cert.kappa_pos (C.n - 1)]) (by linarith) hk_pos hk2) hq
  have haNLo_R : val C.aNLo ≤ (aConst C.n) ^ C.n := by
    have hq := Rat.cast_le (K := ℝ).mpr haNLo_q
    rw [hval_q, Rat.cast_pow, hval_q] at hq
    exact le_trans hq (pow_le_pow_left₀ (val_pos haLo_int).le haLo_R C.n)
  have haNHi_R : (aConst C.n) ^ C.n ≤ val C.aNHi := by
    have hq := Rat.cast_le (K := ℝ).mpr haNHi_q
    rw [hval_q, Rat.cast_pow, hval_q] at hq
    exact le_trans (pow_le_pow_left₀ (le_trans (val_pos haLo_int).le haLo_R) haHi_R C.n) hq
  have hlinLo_R : val C.linLo ≤ (aConst C.n) ^ (C.n + 1) := by
    have hq := Rat.cast_le (K := ℝ).mpr hlinLo_q
    rw [hval_q, Rat.cast_pow, hval_q] at hq
    exact le_trans hq (pow_le_pow_left₀ (val_pos haLo_int).le haLo_R (C.n + 1))
  have hpowBase_R : (aConst C.n) ^ C.n * AConst C.n ≤ val C.powBaseHi := by
    have hq := Rat.cast_le (K := ℝ).mpr hpowBase_q
    rw [hval_q, Rat.cast_mul, Rat.cast_pow, hval_q, hval_q] at hq
    have h1 : (aConst C.n) ^ C.n ≤ (val C.aHi) ^ C.n :=
      pow_le_pow_left₀ (le_trans (val_pos haLo_int).le haLo_R) haHi_R C.n
    exact le_trans (mul_le_mul h1 hAHi_R (Cert.AConst_pos (by omega)).le (pow_nonneg (le_trans (le_trans (val_pos haLo_int).le haLo_R) haHi_R) _)) hq
  exact ⟨hn3, haLo_int, haLo_R, haHi_R, hDLo_int, hDLo_R, hDHi_R, hTHi_pos, hTHi_R,
    hinvT_pos, hinvT_R, hALo_pos, hALo_R, hAHi_R, hcLo_pos, hcLo_R, hcHi_R,
    haNLo_pos, haNLo_R, haNHi_R, hlinLo_pos, hlinLo_R, hpowBase_R⟩

/-- Generic `MultiParamsValid` prover from `DimConstsValid`, rational checks, and threshold witnesses. -/
private theorem multiParamsValid_of_rat (P : MultiParams) (hC : DimConstsValid P.C)
    (hiso : 0 < P.iso) (hvol : 0 < P.vol) (hcoeff : 0 < P.coeff) (hvar : 0 < P.var)
    (hs : 0 < P.sInt) (heta : 0 ≤ P.etaInt)
    (hm_lo : (P.mInt : ℚ) / (S : ℚ) - (P.etaInt : ℚ) / (S : ℚ) ≤
      ((P.C.cLo : ℚ) / (S : ℚ)) / ((P.C.aHi : ℚ) / (S : ℚ)))
    (hm_hi : ((P.C.cHi : ℚ) / (S : ℚ)) * (P.C.n : ℚ) * Cert.betaRat Cert.piLo P.C.n ≤
      (P.mInt : ℚ) / (S : ℚ) + (P.etaInt : ℚ) / (S : ℚ))
    (hlam4 : (3 / ((((P.C.n : ℚ) - 1) * ((P.C.n : ℚ) + 1)))) ^ 2 ≤ (P.lam4SqHi : ℚ) / (S : ℚ))
    (hlamDiff : (1 / ((P.C.n : ℚ) - 1)) ^ 2 - (3 / ((((P.C.n : ℚ) - 1) * ((P.C.n : ℚ) + 1)))) ^ 2 ≤
      (P.lamDiffHi : ℚ) / (S : ℚ))
    (hmass : ((P.C.AHi : ℚ) / (S : ℚ)) ^ P.C.n ≤ (P.massfactorHi : ℚ) / (S : ℚ))
    (hetaSq : ((P.etaInt : ℚ) / (S : ℚ)) ^ 2 ≤ (P.etaSqHi : ℚ) / (S : ℚ))
    (hth : P.thresholds.all (fun th => decide (0 < th.1) && decide (0 < th.2.1) &&
      checkUnivWitness P.C.n th.1 th.2.2.1 th.2.2.2) = true) :
    MultiParamsValid P := by
  have hval_q : ∀ x : Int, (((x : ℚ) / (S : ℚ) : ℚ) : ℝ) = val x := by
    intro x; unfold val; push_cast; rfl
  have ha_pos : 0 < aConst P.C.n := lt_of_lt_of_le (val_pos hC.haLo_pos) hC.haLo
  have hc_pos : 0 < ParallelSections.cConst P.C.n := lt_of_lt_of_le (val_pos hC.hcLo_pos) hC.hcLo
  have hA_pos : 0 < AConst P.C.n := lt_of_lt_of_le (val_pos hC.hALo_pos) hC.hALo
  refine ⟨hC, hiso, hvol, hcoeff, hvar, hs, heta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hq := Rat.cast_le (K := ℝ).mpr hm_lo
    push_cast [hval_q] at hq
    exact le_trans hq (div_le_div₀ hc_pos.le hC.hcLo ha_pos hC.haHi)
  · have hq := Rat.cast_le (K := ℝ).mpr hm_hi
    push_cast [hval_q] at hq
    have hsimp : ParallelSections.cConst P.C.n * AConst P.C.n / aConst P.C.n =
        ParallelSections.cConst P.C.n * (P.C.n : ℝ) * betaConst P.C.n := by
      unfold AConst
      field_simp [ha_pos.ne']
    rw [hsimp]
    have hb := Cert.betaConst_le_betaRat_lo P.C.n (by have := hC.hn3; omega)
    have h1 : ParallelSections.cConst P.C.n * (P.C.n : ℝ) ≤ val P.C.cHi * (P.C.n : ℝ) :=
      mul_le_mul_of_nonneg_right hC.hcHi (by positivity)
    have h2 : ParallelSections.cConst P.C.n * (P.C.n : ℝ) * betaConst P.C.n ≤
        val P.C.cHi * (P.C.n : ℝ) * (Cert.betaRat Cert.piLo P.C.n : ℝ) :=
      mul_le_mul h1 hb (Cert.betaConst_pos (by have := hC.hn3; omega)).le
        (mul_nonneg (le_trans hc_pos.le hC.hcHi) (by positivity))
    exact le_trans h2 hq
  · have hq := Rat.cast_le (K := ℝ).mpr hlam4
    push_cast [hval_q] at hq; exact hq
  · have hq := Rat.cast_le (K := ℝ).mpr hlamDiff
    push_cast [hval_q] at hq; exact hq
  · have hq := Rat.cast_le (K := ℝ).mpr hmass
    rw [hval_q, Rat.cast_pow, hval_q] at hq
    exact le_trans (pow_le_pow_left₀ hA_pos.le hC.hAHi P.C.n) hq
  · have hq := Rat.cast_le (K := ℝ).mpr hetaSq
    rw [hval_q, Rat.cast_pow, hval_q] at hq; exact hq
  · intro th hmem
    have h := List.all_eq_true.mp hth th hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- Helper: integrability of `f (scaledGauge K θ / aConst n) * (scaledGauge K θ)^(-n)` for continuous `f`. -/
private lemma integrable_comp_scaledGauge {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : IsIsotropicBody K) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 1)) :
    Integrable (fun θ => f (scaledGauge K θ / aConst n) * (scaledGauge K θ) ^ (-(n : ℝ))) (sphereProb n) := by
  have _ := sphereProb_isProb hn
  obtain ⟨hi1, hi2, _⟩ := Spherical.scaledGauge_integrable hn hK
  have ha_pos : 0 < aConst n := by unfold aConst; positivity
  have hcomp_cont : ContinuousOn f (Set.Icc 1 (HConst n / Real.sqrt 3)) :=
    hf.mono (fun x hx => hx.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_cont
  have hmeas_u : AEStronglyMeasurable (fun θ => scaledGauge K θ / aConst n) (sphereProb n) := by
    have h : AEStronglyMeasurable (fun θ => scaledGauge K θ * (aConst n)⁻¹) (sphereProb n) :=
      hi1.aestronglyMeasurable.mul_const _
    simpa [div_eq_mul_inv] using h
  have hmeas_f : AEStronglyMeasurable (fun θ => f (scaledGauge K θ / aConst n)) (sphereProb n) := by
    -- Extend f continuously from [1, ∞) to ℝ via max 1
    let g : ℝ → ℝ := fun t => f (max 1 t)
    have hg_cont : Continuous g := by
      have hsub : Continuous (fun t : ℝ => (⟨max 1 t, le_max_left 1 t⟩ : Set.Ici (1 : ℝ))) :=
        (continuous_const.max continuous_id).subtype_mk fun t => le_max_left 1 t
      exact (continuousOn_iff_continuous_domRestrict.mp hf).comp hsub
    have hae : (fun θ => g (scaledGauge K θ / aConst n)) = fun θ => f (scaledGauge K θ / aConst n) := by
      ext θ
      have hu1 : 1 ≤ scaledGauge K θ / aConst n := by
        rw [one_le_div ha_pos]; exact (Spherical.scaledGauge_bounds hn hK θ).1
      simp [g, max_eq_right hu1]
    rw [← hae]
    exact hg_cont.comp_aestronglyMeasurable hmeas_u
  refine (hi2.const_mul (max M 0)).mono' (hmeas_f.mul hi2.aestronglyMeasurable) (.of_forall fun θ => ?_)
  have hb := Spherical.scaledGauge_bounds hn hK θ
  have hu1 : 1 ≤ scaledGauge K θ / aConst n := (one_le_div ha_pos).mpr hb.1
  have huD : scaledGauge K θ / aConst n ≤ HConst n / Real.sqrt 3 := (div_le_iff₀ ha_pos).mpr (by linarith [hb.2])
  have hXpos : 0 < scaledGauge K θ := lt_of_lt_of_le ha_pos hb.1
  have hXn_nn : 0 ≤ (scaledGauge K θ) ^ (-(n : ℝ)) := Real.rpow_nonneg hXpos.le _
  rw [norm_mul, Real.norm_of_nonneg hXn_nn]
  exact mul_le_mul_of_nonneg_right (le_trans (hM _ ⟨hu1, huD⟩) (le_max_left M 0)) hXn_nn

/-- Generic proof of Proposition 4.1 for single-threshold dimensions `7 ≤ n ≤ 10`. -/
private theorem prop_4_1_lower_single {P : SingleParams} (hC : DimConstsValid P.C)
    (hiso_p : 0 < P.iso) (hvol_p : 0 < P.vol) (hpdf_p : 0 < P.pdf) (ht0 : 0 < P.tPct) (ht100 : P.tPct < 100)
    (huw : checkUnivWitness P.C.n P.tPct P.zS P.bndHi = true)
    {ivs : List SingleIv}
    (hchain : checkChain SingleIv.L SingleIv.R S P.C.DHi ivs = true)
    (hall : ivs.all (checkSingleIv P) = true)
    {K : Set (Vec P.C.n)} (hiso : IsIsotropicBody K) (hQ : QVal K ≤ TConst P.C.n) :
    AConst P.C.n < meanGauge K := by
  have hn := hC.hn3
  have _ := sphereProb_isProb hn
  by_contra hle
  push Not at hle
  set t : ℝ := (P.tPct : ℝ) / 100
  have ha_pos : 0 < aConst P.C.n := by unfold aConst; positivity
  have hQ_pos : 0 < QVal K := Spherical.eq_iso_pos (by omega) hiso
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin P.C.n)) 1 → ℝ := fun θ =>
    (scaledGauge K θ - AConst P.C.n) +
    val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1) +
    val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) - (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2))) +
    val P.pdf * (ParallelSections.DtFn P.C.n t (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) -
      val P.bndHi * (scaledGauge K θ) ^ (-(P.C.n : ℝ)))
  have hF_pos : ∀ θ, 0 < F θ := by
    intro θ
    have hb := Spherical.scaledGauge_bounds hn hiso θ
    have hu1 : 1 ≤ scaledGauge K θ / aConst P.C.n := (one_le_div ha_pos).mpr hb.1
    have huD : scaledGauge K θ / aConst P.C.n ≤ HConst P.C.n / Real.sqrt 3 := (div_le_iff₀ ha_pos).mpr (by linarith [hb.2])
    have hXpos : 0 < scaledGauge K θ := lt_of_lt_of_le ha_pos hb.1
    have hcov := checkSingleCover_sound hC ht0 hchain hall (scaledGauge K θ / aConst P.C.n) hu1 huD
    have hax : aConst P.C.n * (scaledGauge K θ / aConst P.C.n) = scaledGauge K θ := mul_div_cancel₀ _ ha_pos.ne'
    dsimp only at hcov
    rw [hax] at hcov
    have hXn_pos : 0 < (scaledGauge K θ) ^ (-(P.C.n : ℝ)) := Real.rpow_pos_of_pos hXpos _
    have hmul := mul_pos hcov hXn_pos
    have hprod1 : (scaledGauge K θ) ^ P.C.n * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hXpos, add_neg_cancel, Real.rpow_zero]
    have hprod2 : (scaledGauge K θ) ^ (-2 : ℤ) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) =
        (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hXpos]
      congr 1; push_cast; ring
    have heq : ((scaledGauge K θ) ^ P.C.n * (scaledGauge K θ - AConst P.C.n) +
        val P.vol * ((TConst P.C.n)⁻¹ - (scaledGauge K θ) ^ P.C.n) +
        val P.iso * (1 - (scaledGauge K θ) ^ (-2 : ℤ)) +
        val P.pdf * (ParallelSections.DtFn P.C.n t (scaledGauge K θ / aConst P.C.n) - val P.bndHi)) *
        (scaledGauge K θ) ^ (-(P.C.n : ℝ)) = F θ := by
      dsimp only [F]
      calc _ = ((scaledGauge K θ) ^ P.C.n * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) * (scaledGauge K θ - AConst P.C.n) +
          val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) -
            (scaledGauge K θ) ^ P.C.n * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) +
          val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) -
            (scaledGauge K θ) ^ (-2 : ℤ) * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) +
          val P.pdf * (ParallelSections.DtFn P.C.n t (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) -
            val P.bndHi * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) := by ring
        _ = _ := by rw [hprod1, hprod2, one_mul]
    linarith
  obtain ⟨hi1, hi2, hi3⟩ := Spherical.scaledGauge_integrable hn hiso
  have hiDt : Integrable (fun θ => ParallelSections.DtFn P.C.n t (scaledGauge K θ / aConst P.C.n) *
      (scaledGauge K θ) ^ (-(P.C.n : ℝ))) (sphereProb P.C.n) := by
    refine integrable_comp_scaledGauge hn hiso (f := ParallelSections.DtFn P.C.n t) ?_
    unfold ParallelSections.DtFn
    have hcont : Continuous (fun u : ℝ => ParallelSections.cConst P.C.n * u *
        (max 0 (1 - t ^ 2 * u ^ 2)) ^ (((P.C.n : ℝ) - 1) / 2)) := by
      refine (continuous_const.mul continuous_id).mul ?_
      refine Continuous.rpow_const (continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_pow 2)))) ?_
      intro x; right
      have : (3 : ℝ) ≤ (P.C.n : ℝ) := by exact_mod_cast hn
      linarith
    exact hcont.continuousOn
  have hI1 : Integrable (fun θ => scaledGauge K θ - AConst P.C.n) (sphereProb P.C.n) := hi1.sub (integrable_const _)
  have hI2 : Integrable (fun θ => val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1)) (sphereProb P.C.n) :=
    ((hi2.const_mul _).sub (integrable_const _)).const_mul _
  have hI3 : Integrable (fun θ => val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) - (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2)))) (sphereProb P.C.n) :=
    (hi2.sub hi3).const_mul _
  have hI4 : Integrable (fun θ => val P.pdf * (ParallelSections.DtFn P.C.n t (scaledGauge K θ / aConst P.C.n) *
      (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - val P.bndHi * (scaledGauge K θ) ^ (-(P.C.n : ℝ)))) (sphereProb P.C.n) :=
    (hiDt.sub (hi2.const_mul _)).const_mul _
  have hI12 : Integrable (fun θ => (scaledGauge K θ - AConst P.C.n) +
      val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1)) (sphereProb P.C.n) := hI1.add hI2
  have hI123 : Integrable (fun θ => (scaledGauge K θ - AConst P.C.n) +
      val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1) +
      val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) - (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2)))) (sphereProb P.C.n) := hI12.add hI3
  have hIF : Integrable F (sphereProb P.C.n) := hI123.add hI4
  have hpos := integral_lt_integral_of_lt (integrable_const (0 : ℝ)) hIF hF_pos
  rw [integral_const, smul_zero] at hpos
  have hsum : (∫ θ, F θ ∂sphereProb P.C.n) =
      (meanGauge K - AConst P.C.n) +
      val P.vol * ((TConst P.C.n)⁻¹ * QVal K - 1) +
      val P.iso * (QVal K - ∫ θ, (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2)) ∂sphereProb P.C.n) +
      val P.pdf * ((∫ θ, ParallelSections.DtFn P.C.n t (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) -
        val P.bndHi * QVal K) := by
    dsimp only [F]
    rw [integral_add hI123 hI4, integral_add hI12 hI3, integral_add hI1 hI2,
      integral_sub hi1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub (hi2.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hi2 hi3,
      integral_const_mul, integral_sub hiDt (hi2.const_mul _), integral_const_mul]
    rfl
  rw [hsum, Spherical.eq_iso_trace (by omega) hiso, sub_self, mul_zero, add_zero] at hpos
  have h1 : meanGauge K - AConst P.C.n ≤ 0 := by linarith
  have h2 : val P.vol * ((TConst P.C.n)⁻¹ * QVal K - 1) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (val_pos hvol_p).le ?_
    have hTpos : 0 < TConst P.C.n := Cert.TConst_pos P.C.n
    have : (TConst P.C.n)⁻¹ * QVal K ≤ (TConst P.C.n)⁻¹ * TConst P.C.n := mul_le_mul_of_nonneg_left hQ (inv_pos.mpr hTpos).le
    rw [inv_mul_cancel₀ hTpos.ne'] at this
    linarith
  have havg := ParallelSections.sectionDensity_sphere_avg hn hiso (t := t)
    (by dsimp [t]; positivity)
    (by dsimp [t]; have hlt : (P.tPct : ℝ) < 100 := by exact_mod_cast ht100
        linarith)
  have hsec_avg_le : (∫ v, ParallelSections.sectionDensity K v t ∂sphereProb P.C.n) ≤ val P.bndHi := by
    by_cases hint_s : Integrable (fun v => ParallelSections.sectionDensity K v t) (sphereProb P.C.n)
    · have hmono := integral_mono hint_s (integrable_const (val P.bndHi))
        (fun v => checkUnivWitness_sound hn huw hiso v)
      rwa [integral_const, probReal_univ, one_smul] at hmono
    · rw [integral_undef hint_s]
      have hv0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin P.C.n)) 1 :=
        ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp [Metric.mem_sphere]⟩
      exact le_trans (ParallelSections.sectionDensity_nonneg hn hiso hv0 t)
        (checkUnivWitness_sound hn huw hiso hv0)
  rw [havg] at hsec_avg_le
  have hdt_le : (∫ θ, ParallelSections.DtFn P.C.n t (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) ≤
      val P.bndHi * QVal K := by
    have hm := mul_le_mul_of_nonneg_left hsec_avg_le hQ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hQ_pos.ne', one_mul] at hm
    linarith
  have h4 : val P.pdf * ((∫ θ, ParallelSections.DtFn P.C.n t (scaledGauge K θ / aConst P.C.n) *
      (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) - val P.bndHi * QVal K) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (val_pos hpdf_p).le (by linarith)
  linarith

/-- Generic proof of Proposition 4.1 for multi-threshold dimensions `3 ≤ n ≤ 6`. -/
private theorem prop_4_1_lower_multi {P : MultiParams} (hP : MultiParamsValid P)
    (htgt : 0 < P.tr + P.tc)
    {radIvs : List RadIv} {cenIvs : List CenIv}
    (hrChain : checkChain RadIv.L RadIv.R S P.C.DHi radIvs = true)
    (hrAll : radIvs.all (checkRadIv P) = true)
    (hcChain : checkChain CenIv.L CenIv.R P.C.DLo ((P.C.n : Int) * S) cenIvs = true)
    (hcAll : cenIvs.all (checkCenIv P) = true)
    {K : Set (Vec P.C.n)} (hiso : IsIsotropicBody K) (hQ : QVal K ≤ TConst P.C.n) :
    AConst P.C.n < meanGauge K := by
  have hn := hP.hC.hn3
  have _ := sphereProb_isProb hn
  by_contra hle
  push Not at hle
  have ha_pos : 0 < aConst P.C.n := by unfold aConst; positivity
  have hQ_pos : 0 < QVal K := Spherical.eq_iso_pos (by omega) hiso
  obtain ⟨hi1, hi2, hi3⟩ := Spherical.scaledGauge_integrable hn hiso
  let FRad : Metric.sphere (0 : EuclideanSpace ℝ (Fin P.C.n)) 1 → ℝ := fun θ =>
    (scaledGauge K θ - AConst P.C.n) +
    val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1) +
    val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) - (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2))) -
    val P.coeff * (ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) -
    val P.var * (EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) *
        (scaledGauge K θ) ^ (-(P.C.n : ℝ)) + (val P.etaInt) ^ 2 * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) +
    (P.thresholds.map fun th =>
      val th.2.1 * (ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
        (scaledGauge K θ) ^ (-(P.C.n : ℝ)))).sum
  have hFRad_gt : ∀ θ, val P.tr * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) < FRad θ := by
    intro θ
    have hb := Spherical.scaledGauge_bounds hn hiso θ
    have hu1 : 1 ≤ scaledGauge K θ / aConst P.C.n := (one_le_div ha_pos).mpr hb.1
    have huD : scaledGauge K θ / aConst P.C.n ≤ HConst P.C.n / Real.sqrt 3 := (div_le_iff₀ ha_pos).mpr (by linarith [hb.2])
    have hXpos : 0 < scaledGauge K θ := lt_of_lt_of_le ha_pos hb.1
    have hcov := checkRadCover_sound hP hrChain hrAll (scaledGauge K θ / aConst P.C.n) hu1 huD
    have hax : aConst P.C.n * (scaledGauge K θ / aConst P.C.n) = scaledGauge K θ := mul_div_cancel₀ _ ha_pos.ne'
    dsimp only at hcov
    rw [hax] at hcov
    have hXn_pos : 0 < (scaledGauge K θ) ^ (-(P.C.n : ℝ)) := Real.rpow_pos_of_pos hXpos _
    have hmul := mul_lt_mul_of_pos_right hcov hXn_pos
    have hprod1 : (scaledGauge K θ) ^ P.C.n * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hXpos, add_neg_cancel, Real.rpow_zero]
    have hprod2 : (scaledGauge K θ) ^ (-2 : ℤ) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) =
        (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hXpos]
      congr 1; push_cast; ring
    have hlist_mul : ∀ l : List (Nat × Int × Int × Int),
        (l.map fun th => val th.2.1 * ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n)).sum *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) =
        (l.map fun th => val th.2.1 * (ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, add_mul, ih, mul_assoc]
    have heq : ((scaledGauge K θ) ^ P.C.n * (scaledGauge K θ - AConst P.C.n) +
        val P.vol * ((TConst P.C.n)⁻¹ - (scaledGauge K θ) ^ P.C.n) +
        val P.iso * (1 - (scaledGauge K θ) ^ (-2 : ℤ)) -
        val P.coeff * (ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n)) -
        val P.var * (EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) +
          (val P.etaInt) ^ 2) +
        (P.thresholds.map fun th => val th.2.1 * ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n)).sum) *
        (scaledGauge K θ) ^ (-(P.C.n : ℝ)) = FRad θ := by
      dsimp only [FRad]
      rw [add_mul, hlist_mul]
      congr 1
      calc _ = ((scaledGauge K θ) ^ P.C.n * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) * (scaledGauge K θ - AConst P.C.n) +
          val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) -
            (scaledGauge K θ) ^ P.C.n * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) +
          val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) -
            (scaledGauge K θ) ^ (-2 : ℤ) * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) -
          val P.coeff * (ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) -
          val P.var * (EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) *
            (scaledGauge K θ) ^ (-(P.C.n : ℝ)) + (val P.etaInt) ^ 2 * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) := by ring
        _ = _ := by rw [hprod1, hprod2, one_mul]
    linarith
  have hiU : Integrable (fun θ => ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) *
      (scaledGauge K θ) ^ (-(P.C.n : ℝ))) (sphereProb P.C.n) :=
    integrable_comp_scaledGauge hn hiso (f := fun u => ParallelSections.cConst P.C.n * u)
      (continuous_const.mul continuous_id).continuousOn
  have hiR : Integrable (fun θ => EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt)
      (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) (sphereProb P.C.n) := by
    refine integrable_comp_scaledGauge hn hiso (f := EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt)) ?_
    unfold EquatorialVar.RFn
    have hax_ne : ∀ u ∈ Set.Ici (1 : ℝ), aConst P.C.n * u ≠ 0 := fun u hu =>
      (mul_pos ha_pos (lt_of_lt_of_le zero_lt_one hu)).ne'
    have hx_c : ContinuousOn (fun u : ℝ => aConst P.C.n * u) (Set.Ici 1) := (continuous_const.mul continuous_id).continuousOn
    have hxn_c : ContinuousOn (fun u : ℝ => (aConst P.C.n * u) ^ (-(P.C.n : ℝ))) (Set.Ici 1) :=
      hx_c.rpow_const fun u hu => Or.inl (hax_ne u hu)
    have hj_c : ContinuousOn (fun u : ℝ => (aConst P.C.n * u) ^ (-((P.C.n : ℝ) + 2))) (Set.Ici 1) :=
      hx_c.rpow_const fun u hu => Or.inl (hax_ne u hu)
    have hw_c : ContinuousOn (fun u : ℝ => ParallelSections.cConst P.C.n * u * (aConst P.C.n * u) ^ (-(P.C.n : ℝ))) (Set.Ici 1) :=
      ((continuous_const.mul continuous_id).continuousOn).mul hxn_c
    exact ((continuousOn_const.mul (hx_c.pow P.C.n)).mul
      ((continuousOn_const.mul ((hw_c.sub continuousOn_const).pow 2)).add
        (continuousOn_const.mul (((hw_c.sub continuousOn_const).sub
          (continuousOn_const.mul (hj_c.sub continuousOn_const))).pow 2))))
  have hiDt_each : ∀ th ∈ P.thresholds, Integrable (fun θ =>
      val th.2.1 * (ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
        (scaledGauge K θ) ^ (-(P.C.n : ℝ)))) (sphereProb P.C.n) := by
    intro th _
    refine (integrable_comp_scaledGauge hn hiso (f := ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100)) ?_).const_mul _
    unfold ParallelSections.DtFn
    have hcont : Continuous (fun u : ℝ => ParallelSections.cConst P.C.n * u *
        (max 0 (1 - ((th.1 : ℝ) / 100) ^ 2 * u ^ 2)) ^ (((P.C.n : ℝ) - 1) / 2)) := by
      refine (continuous_const.mul continuous_id).mul ?_
      refine Continuous.rpow_const (continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_pow 2)))) ?_
      intro x; right
      have : (3 : ℝ) ≤ (P.C.n : ℝ) := by exact_mod_cast hn
      linarith
    exact hcont.continuousOn
  have hI1 : Integrable (fun θ => scaledGauge K θ - AConst P.C.n) (sphereProb P.C.n) := hi1.sub (integrable_const _)
  have hI2 : Integrable (fun θ => val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1)) (sphereProb P.C.n) :=
    ((hi2.const_mul _).sub (integrable_const _)).const_mul _
  have hI3 : Integrable (fun θ => val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) - (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2)))) (sphereProb P.C.n) :=
    (hi2.sub hi3).const_mul _
  have hI4 : Integrable (fun θ => val P.coeff * (ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)))) (sphereProb P.C.n) :=
    hiU.const_mul _
  have hI5 : Integrable (fun θ => val P.var * (EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) *
      (scaledGauge K θ) ^ (-(P.C.n : ℝ)) + (val P.etaInt) ^ 2 * (scaledGauge K θ) ^ (-(P.C.n : ℝ)))) (sphereProb P.C.n) :=
    (hiR.add (hi2.const_mul _)).const_mul _
  have hI6 : Integrable (fun θ => (P.thresholds.map fun th =>
      val th.2.1 * (ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
        (scaledGauge K θ) ^ (-(P.C.n : ℝ)))).sum) (sphereProb P.C.n) :=
    integrable_list_sum P.thresholds _ hiDt_each
  have hI12 : Integrable (fun θ => (scaledGauge K θ - AConst P.C.n) +
      val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1)) (sphereProb P.C.n) := hI1.add hI2
  have hI123 : Integrable (fun θ => (scaledGauge K θ - AConst P.C.n) +
      val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1) +
      val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) - (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2)))) (sphereProb P.C.n) := hI12.add hI3
  have hI1234 : Integrable (fun θ => (scaledGauge K θ - AConst P.C.n) +
      val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1) +
      val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) - (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2))) -
      val P.coeff * (ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)))) (sphereProb P.C.n) := hI123.sub hI4
  have hI12345 : Integrable (fun θ => (scaledGauge K θ - AConst P.C.n) +
      val P.vol * ((TConst P.C.n)⁻¹ * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) - 1) +
      val P.iso * ((scaledGauge K θ) ^ (-(P.C.n : ℝ)) - (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2))) -
      val P.coeff * (ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ))) -
      val P.var * (EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) *
        (scaledGauge K θ) ^ (-(P.C.n : ℝ)) + (val P.etaInt) ^ 2 * (scaledGauge K θ) ^ (-(P.C.n : ℝ)))) (sphereProb P.C.n) := hI1234.sub hI5
  have hIRad : Integrable FRad (sphereProb P.C.n) := hI12345.add hI6
  have hrad_int := integral_lt_integral_of_lt (hi2.const_mul (val P.tr)) hIRad hFRad_gt
  rw [integral_const_mul] at hrad_int
  change val P.tr * QVal K < ∫ θ, FRad θ ∂sphereProb P.C.n at hrad_int
  have hrad_div : val P.tr < (QVal K)⁻¹ * ∫ θ, FRad θ ∂sphereProb P.C.n := by
    have hm := mul_lt_mul_of_pos_left hrad_int (inv_pos.mpr hQ_pos)
    have hL : (QVal K)⁻¹ * (val P.tr * QVal K) = val P.tr := by
      rw [mul_left_comm, inv_mul_cancel₀ hQ_pos.ne', mul_one]
    linarith
  have hFRad_eq : (∫ θ, FRad θ ∂sphereProb P.C.n) =
      (meanGauge K - AConst P.C.n) +
      val P.vol * ((TConst P.C.n)⁻¹ * QVal K - 1) +
      val P.iso * (QVal K - ∫ θ, (scaledGauge K θ) ^ (-((P.C.n : ℝ) + 2)) ∂sphereProb P.C.n) -
      val P.coeff * (∫ θ, ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) -
      val P.var * ((∫ θ, EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) + (val P.etaInt) ^ 2 * QVal K) +
      (P.thresholds.map fun th =>
        val th.2.1 * ∫ θ, ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n).sum := by
    dsimp only [FRad]
    rw [integral_add hI12345 hI6, integral_sub hI1234 hI5, integral_sub hI123 hI4,
      integral_add hI12 hI3, integral_add hI1 hI2,
      integral_sub hi1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub (hi2.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hi2 hi3,
      integral_const_mul,
      integral_const_mul, integral_add hiR (hi2.const_mul _), integral_const_mul,
      integral_list_sum P.thresholds _ hiDt_each]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun th _ => ?_)
    rw [integral_const_mul]
  open Classical in
  let isIntTh : (Nat × Int × Int × Int) → Prop := fun th =>
    Integrable (fun v => ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100)) (sphereProb P.C.n)
  open Classical in
  let FCen : Metric.sphere (0 : EuclideanSpace ℝ (Fin P.C.n)) 1 → ℝ := fun v =>
    val P.coeff * ParallelSections.centralVal K v +
    val P.var * (ParallelSections.centralVal K v - val P.mInt) ^ 2 -
    (P.thresholds.map fun th =>
      if isIntTh th then val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100) else 0).sum
  have hFCen_gt : ∀ v, val P.tc < FCen v := by
    classical
    intro v
    have hcov := checkCenCover_sound hP hcChain hcAll hiso v
    have hsum_le : (P.thresholds.map fun th =>
        if isIntTh th then val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100) else 0).sum ≤
        (P.thresholds.map fun th => val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100)).sum := by
      have hgen : ∀ l : List (Nat × Int × Int × Int), (∀ th ∈ l, 0 < th.2.1) →
          (l.map fun th => if isIntTh th then val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100) else 0).sum ≤
          (l.map fun th => val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100)).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := hl a (List.mem_cons_self ..)
          have ht := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
          have h1 : (if isIntTh a then val a.2.1 * ParallelSections.sectionDensity K v ((a.1 : ℝ) / 100) else 0) ≤
              val a.2.1 * ParallelSections.sectionDensity K v ((a.1 : ℝ) / 100) := by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (val_pos ha).le (ParallelSections.sectionDensity_nonneg hn hiso v _)
          linarith
      exact hgen P.thresholds fun th hth => (hP.hthresh th hth).2.1
    dsimp only [FCen]
    linarith
  obtain ⟨hiC, hiC2⟩ := EquatorialVar.centralVal_integrable hn hiso
  have hiCsub : Integrable (fun v => (ParallelSections.centralVal K v - val P.mInt) ^ 2) (sphereProb P.C.n) := by
    have heq : (fun v => (ParallelSections.centralVal K v - val P.mInt) ^ 2) =
        fun v => (ParallelSections.centralVal K v) ^ 2 - (2 * val P.mInt) * ParallelSections.centralVal K v + (val P.mInt) ^ 2 := by
      ext v; ring
    rw [heq]
    exact (hiC2.sub (hiC.const_mul _)).add (integrable_const _)
  have hiSec_each : ∀ th ∈ P.thresholds, Integrable (fun v =>
      @ite ℝ (isIntTh th) (Classical.propDecidable _)
        (val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100)) 0) (sphereProb P.C.n) := by
    classical
    intro th _
    by_cases h : isIntTh th
    · simp only [ite_eq_left_iff.mpr fun hc => absurd h hc]; exact h.const_mul _
    · simp only [ite_eq_right_iff.mpr fun hc => absurd hc h]; exact integrable_const 0
  have hISec : Integrable (fun v => (P.thresholds.map fun th =>
      @ite ℝ (isIntTh th) (Classical.propDecidable _)
        (val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100)) 0).sum) (sphereProb P.C.n) :=
    integrable_list_sum P.thresholds _ hiSec_each
  have hIC12 : Integrable (fun v => val P.coeff * ParallelSections.centralVal K v +
      val P.var * (ParallelSections.centralVal K v - val P.mInt) ^ 2) (sphereProb P.C.n) :=
    (hiC.const_mul _).add (hiCsub.const_mul _)
  have hICen : Integrable FCen (sphereProb P.C.n) := hIC12.sub hISec
  have hcen_int := integral_lt_integral_of_lt (integrable_const (val P.tc)) hICen hFCen_gt
  rw [integral_const, probReal_univ, one_smul] at hcen_int
  have hFCen_eq : (∫ v, FCen v ∂sphereProb P.C.n) =
      val P.coeff * (∫ v, ParallelSections.centralVal K v ∂sphereProb P.C.n) +
      val P.var * (∫ v, (ParallelSections.centralVal K v - val P.mInt) ^ 2 ∂sphereProb P.C.n) -
      (P.thresholds.map fun th =>
        val th.2.1 * ∫ v, ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100) ∂sphereProb P.C.n).sum := by
    classical
    dsimp only [FCen]
    rw [integral_sub hIC12 hISec,
      integral_add (hiC.const_mul _) (hiCsub.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_list_sum P.thresholds _ hiSec_each]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun th _ => ?_)
    by_cases h : isIntTh th
    · simp only [ite_eq_left_iff.mpr fun hc => absurd h hc, integral_const_mul]
    · simp only [ite_eq_right_iff.mpr fun hc => absurd hc h, integral_zero, integral_undef h, mul_zero]
  have hsum_dt : (QVal K)⁻¹ * (P.thresholds.map fun th =>
        val th.2.1 * ∫ θ, ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n).sum =
      (P.thresholds.map fun th =>
        val th.2.1 * ∫ v, ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100) ∂sphereProb P.C.n).sum := by
    have hgen : ∀ l : List (Nat × Int × Int × Int),
        (∀ th ∈ l, 0 < th.1 ∧ checkUnivWitness P.C.n th.1 th.2.2.1 th.2.2.2 = true) →
        (QVal K)⁻¹ * (l.map fun th =>
          val th.2.1 * ∫ θ, ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
            (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n).sum =
        (l.map fun th =>
          val th.2.1 * ∫ v, ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100) ∂sphereProb P.C.n).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have ha := hl a (List.mem_cons_self ..)
        have ht := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
        rw [ht]
        congr 1
        have huw := ha.2
        simp only [checkUnivWitness, Bool.and_eq_true, decide_eq_true_eq] at huw
        have ha_lt100 : a.1 < 100 := huw.1.1.1.1.1.1.1.2
        have havg := ParallelSections.sectionDensity_sphere_avg hn hiso (t := (a.1 : ℝ) / 100)
          (by have := ha.1; positivity)
          (by have hlt : (a.1 : ℝ) < 100 := by exact_mod_cast ha_lt100
              linarith)
        rw [havg]; ring
    exact hgen P.thresholds fun th hth => ⟨(hP.hthresh th hth).1, (hP.hthresh th hth).2.2⟩
  have hfunk := (EquatorialVar.eq_funk_mean hn hiso hle).1
  have hvar := EquatorialVar.eq_variance hn hiso hle (b := val P.bInt) (s := val P.sInt)
    (r := val P.rInt) (val_nonneg hP.heta_nn) hP.hm_lo hP.hm_hi
  have htr := Spherical.eq_iso_trace (by omega) hiso
  have h1 : meanGauge K - AConst P.C.n ≤ 0 := by linarith
  have h2 : val P.vol * ((TConst P.C.n)⁻¹ * QVal K - 1) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (val_pos hP.hvol).le ?_
    have hTpos : 0 < TConst P.C.n := Cert.TConst_pos P.C.n
    have : (TConst P.C.n)⁻¹ * QVal K ≤ (TConst P.C.n)⁻¹ * TConst P.C.n := mul_le_mul_of_nonneg_left hQ (inv_pos.mpr hTpos).le
    rw [inv_mul_cancel₀ hTpos.ne'] at this
    linarith
  have htot_le : (QVal K)⁻¹ * (∫ θ, FRad θ ∂sphereProb P.C.n) + (∫ v, FCen v ∂sphereProb P.C.n) ≤ 0 := by
    rw [hFRad_eq, hFCen_eq, htr, sub_self, mul_zero, add_zero]
    have hrew : (QVal K)⁻¹ * ((meanGauge K - AConst P.C.n) + val P.vol * ((TConst P.C.n)⁻¹ * QVal K - 1) -
        val P.coeff * (∫ θ, ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) -
        val P.var * ((∫ θ, EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) + (val P.etaInt) ^ 2 * QVal K) +
        (P.thresholds.map fun th => val th.2.1 * ∫ θ, ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n).sum) +
      (val P.coeff * (∫ v, ParallelSections.centralVal K v ∂sphereProb P.C.n) +
        val P.var * (∫ v, (ParallelSections.centralVal K v - val P.mInt) ^ 2 ∂sphereProb P.C.n) -
        (P.thresholds.map fun th => val th.2.1 * ∫ v, ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100) ∂sphereProb P.C.n).sum) =
      (QVal K)⁻¹ * ((meanGauge K - AConst P.C.n) + val P.vol * ((TConst P.C.n)⁻¹ * QVal K - 1)) +
      val P.coeff * ((∫ v, ParallelSections.centralVal K v ∂sphereProb P.C.n) -
        (QVal K)⁻¹ * ∫ θ, ParallelSections.cConst P.C.n * (scaledGauge K θ / aConst P.C.n) * (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) +
      val P.var * ((∫ v, (ParallelSections.centralVal K v - val P.mInt) ^ 2 ∂sphereProb P.C.n) -
        ((QVal K)⁻¹ * (∫ θ, EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) + (val P.etaInt) ^ 2)) +
      ((QVal K)⁻¹ * (P.thresholds.map fun th => val th.2.1 * ∫ θ, ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n).sum -
        (P.thresholds.map fun th => val th.2.1 * ∫ v, ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100) ∂sphereProb P.C.n).sum) := by
      have hQ0 : QVal K ≠ 0 := hQ_pos.ne'
      field_simp [hQ0]
      ring
    rw [hrew, hfunk, sub_self, mul_zero, add_zero, hsum_dt, sub_self, add_zero]
    have ha : (QVal K)⁻¹ * ((meanGauge K - AConst P.C.n) + val P.vol * ((TConst P.C.n)⁻¹ * QVal K - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hQ_pos).le (by linarith)
    have hb : val P.var * ((∫ v, (ParallelSections.centralVal K v - val P.mInt) ^ 2 ∂sphereProb P.C.n) -
        ((QVal K)⁻¹ * (∫ θ, EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) (scaledGauge K θ / aConst P.C.n) *
          (scaledGauge K θ) ^ (-(P.C.n : ℝ)) ∂sphereProb P.C.n) + (val P.etaInt) ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (val_pos hP.hvar).le (by linarith)
    linarith
  have hgt_sum : (0 : ℝ) < val P.tr + val P.tc := by
    rw [← val_add]; exact val_pos htgt
  linarith

/-! ## Instantiating All 8 Dimensions `n = 3, 4, 5, 6, 7, 8, 9, 10` -/

private theorem dimValid_single7 : DimConstsValid singleParams7.C :=
  dimConstsValid_of_rat singleParams7.C (by decide) (by decide)
    (by norm_num [singleParams7, S]) (by norm_num [singleParams7, S])
    (by norm_num [singleParams7, S]) (by norm_num [singleParams7, S])
    (by norm_num [singleParams7, S]) (by norm_num [singleParams7, S])
    (by norm_num [singleParams7, S]) (by norm_num [singleParams7, S])
    (by decide) (by norm_num [singleParams7, S, Cert.THi, Cert.twelvePowHi, Cert.twelveSqrtHi, Cert.kappaRat, Cert.piLo])
    (by decide) (by norm_num [singleParams7, S])
    (by decide) (by norm_num [singleParams7, S, Cert.betaRat, Cert.piHi])
    (by norm_num [singleParams7, S, Cert.betaRat, Cert.piLo])
    (by decide) (by norm_num [singleParams7, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
    (by norm_num [singleParams7, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
    (by decide) (by norm_num [singleParams7, S]) (by norm_num [singleParams7, S])
    (by decide) (by norm_num [singleParams7, S]) (by norm_num [singleParams7, S])

private theorem dimValid_single8 : DimConstsValid singleParams8.C :=
  dimConstsValid_of_rat singleParams8.C (by decide) (by decide)
    (by norm_num [singleParams8, S]) (by norm_num [singleParams8, S])
    (by norm_num [singleParams8, S]) (by norm_num [singleParams8, S])
    (by norm_num [singleParams8, S]) (by norm_num [singleParams8, S])
    (by norm_num [singleParams8, S]) (by norm_num [singleParams8, S])
    (by decide) (by norm_num [singleParams8, S, Cert.THi, Cert.twelvePowHi, Cert.twelveSqrtHi, Cert.kappaRat, Cert.piLo])
    (by decide) (by norm_num [singleParams8, S])
    (by decide) (by norm_num [singleParams8, S, Cert.betaRat, Cert.piHi])
    (by norm_num [singleParams8, S, Cert.betaRat, Cert.piLo])
    (by decide) (by norm_num [singleParams8, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
    (by norm_num [singleParams8, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
    (by decide) (by norm_num [singleParams8, S]) (by norm_num [singleParams8, S])
    (by decide) (by norm_num [singleParams8, S]) (by norm_num [singleParams8, S])

private theorem dimValid_single9 : DimConstsValid singleParams9.C :=
  dimConstsValid_of_rat singleParams9.C (by decide) (by decide)
    (by norm_num [singleParams9, S]) (by norm_num [singleParams9, S])
    (by norm_num [singleParams9, S]) (by norm_num [singleParams9, S])
    (by norm_num [singleParams9, S]) (by norm_num [singleParams9, S])
    (by norm_num [singleParams9, S]) (by norm_num [singleParams9, S])
    (by decide) (by norm_num [singleParams9, S, Cert.THi, Cert.twelvePowHi, Cert.twelveSqrtHi, Cert.kappaRat, Cert.piLo])
    (by decide) (by norm_num [singleParams9, S])
    (by decide) (by norm_num [singleParams9, S, Cert.betaRat, Cert.piHi])
    (by norm_num [singleParams9, S, Cert.betaRat, Cert.piLo])
    (by decide) (by norm_num [singleParams9, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
    (by norm_num [singleParams9, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
    (by decide) (by norm_num [singleParams9, S]) (by norm_num [singleParams9, S])
    (by decide) (by norm_num [singleParams9, S]) (by norm_num [singleParams9, S])

private theorem dimValid_single10 : DimConstsValid singleParams10.C :=
  dimConstsValid_of_rat singleParams10.C (by decide) (by decide)
    (by norm_num [singleParams10, S]) (by norm_num [singleParams10, S])
    (by norm_num [singleParams10, S]) (by norm_num [singleParams10, S])
    (by norm_num [singleParams10, S]) (by norm_num [singleParams10, S])
    (by norm_num [singleParams10, S]) (by norm_num [singleParams10, S])
    (by decide) (by norm_num [singleParams10, S, Cert.THi, Cert.twelvePowHi, Cert.twelveSqrtHi, Cert.kappaRat, Cert.piLo])
    (by decide) (by norm_num [singleParams10, S])
    (by decide) (by norm_num [singleParams10, S, Cert.betaRat, Cert.piHi])
    (by norm_num [singleParams10, S, Cert.betaRat, Cert.piLo])
    (by decide) (by norm_num [singleParams10, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
    (by norm_num [singleParams10, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
    (by decide) (by norm_num [singleParams10, S]) (by norm_num [singleParams10, S])
    (by decide) (by norm_num [singleParams10, S]) (by norm_num [singleParams10, S])

private theorem multiValid_3 : MultiParamsValid multiParams3 :=
  multiParamsValid_of_rat multiParams3
    (dimConstsValid_of_rat multiParams3.C (by decide) (by decide)
      (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S])
      (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S])
      (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S])
      (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S])
      (by decide) (by norm_num [multiParams3, S, Cert.THi, Cert.twelvePowHi, Cert.twelveSqrtHi, Cert.kappaRat, Cert.piLo])
      (by decide) (by norm_num [multiParams3, S])
      (by decide) (by norm_num [multiParams3, S, Cert.betaRat, Cert.piHi])
      (by norm_num [multiParams3, S, Cert.betaRat, Cert.piLo])
      (by decide) (by norm_num [multiParams3, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
      (by norm_num [multiParams3, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
      (by decide) (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S])
      (by decide) (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S]))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S, Cert.betaRat, Cert.piLo])
    (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S])
    (by norm_num [multiParams3, S]) (by norm_num [multiParams3, S])
    threshAll_3

private theorem multiValid_4 : MultiParamsValid multiParams4 :=
  multiParamsValid_of_rat multiParams4
    (dimConstsValid_of_rat multiParams4.C (by decide) (by decide)
      (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S])
      (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S])
      (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S])
      (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S])
      (by decide) (by norm_num [multiParams4, S, Cert.THi, Cert.twelvePowHi, Cert.twelveSqrtHi, Cert.kappaRat, Cert.piLo])
      (by decide) (by norm_num [multiParams4, S])
      (by decide) (by norm_num [multiParams4, S, Cert.betaRat, Cert.piHi])
      (by norm_num [multiParams4, S, Cert.betaRat, Cert.piLo])
      (by decide) (by norm_num [multiParams4, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
      (by norm_num [multiParams4, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
      (by decide) (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S])
      (by decide) (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S]))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S, Cert.betaRat, Cert.piLo])
    (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S])
    (by norm_num [multiParams4, S]) (by norm_num [multiParams4, S])
    threshAll_4

private theorem multiValid_5 : MultiParamsValid multiParams5 :=
  multiParamsValid_of_rat multiParams5
    (dimConstsValid_of_rat multiParams5.C (by decide) (by decide)
      (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S])
      (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S])
      (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S])
      (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S])
      (by decide) (by norm_num [multiParams5, S, Cert.THi, Cert.twelvePowHi, Cert.twelveSqrtHi, Cert.kappaRat, Cert.piLo])
      (by decide) (by norm_num [multiParams5, S])
      (by decide) (by norm_num [multiParams5, S, Cert.betaRat, Cert.piHi])
      (by norm_num [multiParams5, S, Cert.betaRat, Cert.piLo])
      (by decide) (by norm_num [multiParams5, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
      (by norm_num [multiParams5, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
      (by decide) (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S])
      (by decide) (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S]))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S, Cert.betaRat, Cert.piLo])
    (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S])
    (by norm_num [multiParams5, S]) (by norm_num [multiParams5, S])
    threshAll_5

private theorem multiValid_6 : MultiParamsValid multiParams6 :=
  multiParamsValid_of_rat multiParams6
    (dimConstsValid_of_rat multiParams6.C (by decide) (by decide)
      (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S])
      (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S])
      (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S])
      (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S])
      (by decide) (by norm_num [multiParams6, S, Cert.THi, Cert.twelvePowHi, Cert.twelveSqrtHi, Cert.kappaRat, Cert.piLo])
      (by decide) (by norm_num [multiParams6, S])
      (by decide) (by norm_num [multiParams6, S, Cert.betaRat, Cert.piHi])
      (by norm_num [multiParams6, S, Cert.betaRat, Cert.piLo])
      (by decide) (by norm_num [multiParams6, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
      (by norm_num [multiParams6, S, Cert.kappaRat, Cert.piLo, Cert.piHi])
      (by decide) (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S])
      (by decide) (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S]))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S, Cert.betaRat, Cert.piLo])
    (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S])
    (by norm_num [multiParams6, S]) (by norm_num [multiParams6, S])
    threshAll_6

/-- **Proposition 4.1 (`prop:lower`)** for all small dimensions `3 ≤ n ≤ 12`. -/
theorem prop_4_1_lower_proof {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n ≤ 12)
    {K : Set (Vec n)} (hiso : IsIsotropicBody K)
    (hQ : QVal K ≤ TConst n) :
    AConst n < meanGauge K := by
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prop_4_1_lower_multi multiValid_3 (by decide) radChain_3 radAll_3 cenChain_3 cenAll_3 hiso hQ
  · exact prop_4_1_lower_multi multiValid_4 (by decide) radChain_4 radAll_4 cenChain_4 cenAll_4 hiso hQ
  · exact prop_4_1_lower_multi multiValid_5 (by decide) radChain_5 radAll_5 cenChain_5 cenAll_5 hiso hQ
  · exact prop_4_1_lower_multi multiValid_6 (by decide) radChain_6 radAll_6 cenChain_6 cenAll_6 hiso hQ
  · exact prop_4_1_lower_single dimValid_single7 (by decide) (by decide) (by decide) (by decide) (by decide)
      singleUniv_7 singleChain_7 singleAll_7 hiso hQ
  · exact prop_4_1_lower_single dimValid_single8 (by decide) (by decide) (by decide) (by decide) (by decide)
      singleUniv_8 singleChain_8 singleAll_8 hiso hQ
  · exact prop_4_1_lower_single dimValid_single9 (by decide) (by decide) (by decide) (by decide) (by decide)
      singleUniv_9 singleChain_9 singleAll_9 hiso hQ
  · exact prop_4_1_lower_single dimValid_single10 (by decide) (by decide) (by decide) (by decide) (by decide)
      singleUniv_10 singleChain_10 singleAll_10 hiso hQ
  · exact SmallDim11_12.prop_4_1_lower_11_12 (Or.inl rfl) hiso hQ
  · exact SmallDim11_12.prop_4_1_lower_11_12 (Or.inr rfl) hiso hQ

end PowersSlicing.Proofs.SmallDim3_10