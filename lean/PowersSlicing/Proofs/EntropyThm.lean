-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
public import PowersSlicing.Proofs.Potential
public import PowersSlicing.Proofs.Moments
public import PowersSlicing.Proofs.Scalar
public import PowersSlicing.Entropy.Gibbs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PowersSlicing.Proofs.EntropyThm

/-! # Proof of Theorem 1.2 (`th:law`)

Proves `thm_1_2_law_proof` completely from:
- `Potential.whitening_exp` (whitening to isotropic `expDensity (potential ρ')`)
- `Moments.densRef_A`, `Moments.densRef_B4`, `Moments.densRef_quarter_cond`
- `Scalar.lem_2_1_scalar_density_proof` (at `d = M = B = (5/3)^{1/4}`)
- `Entropy.entropy_le_cross_entropy` (in `PowersSlicing/Entropy/Gibbs.lean`, bounding the entropy of the scaled Gaussian `N(0, B^{-2} I_n)` by its cross-entropy against the whitened exponential density `g'`)
- Explicit numeric check `(1/2) log(2πe) - (1/4) log(5/3) > 1.2912`.
-/

/-- 1D scaled Gaussian formula `x ↦ B / √(2π) * exp(-B² x² / 2)` (a probability density when `0 < B`). -/
def scaledGauss1D (B : ℝ) (x : ℝ) : ℝ :=
  B / Real.sqrt (2 * Real.pi) * Real.exp (-(B * x) ^ 2 / 2)

/-- `n`-dimensional product scaled Gaussian formula `x ↦ ∏ i, scaledGauss1D B (x i)` (a probability density when `0 < B`). -/
def scaledGauss (n : ℕ) (B : ℝ) (x : Vec n) : ℝ :=
  ∏ i : Fin n, scaledGauss1D B (x i)

private lemma scaledGauss1D_pos {B : ℝ} (hB : 0 < B) (x : ℝ) : 0 < scaledGauss1D B x := by
  unfold scaledGauss1D
  positivity

private lemma scaledGauss_pos {n : ℕ} {B : ℝ} (hB : 0 < B) (x : Vec n) : 0 < scaledGauss n B x :=
  Finset.prod_pos fun i _ => scaledGauss1D_pos hB (x i)

private lemma scaledGauss1D_integrable {B : ℝ} (hB : 0 < B) :
    Integrable (scaledGauss1D B) volume := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(B ^ 2 / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have heq : scaledGauss1D B = fun x => B / Real.sqrt (2 * Real.pi) * Real.exp (-(B ^ 2 / 2) * x ^ 2) := by
    ext x; unfold scaledGauss1D; congr 2; ring
  rw [heq]
  exact h1.const_mul _

private lemma integral_scaledGauss1D {B : ℝ} (hB : 0 < B) :
    (∫ x : ℝ, scaledGauss1D B x) = 1 := by
  have heq : scaledGauss1D B = fun x => B / Real.sqrt (2 * Real.pi) * Real.exp (-(B ^ 2 / 2) * x ^ 2) := by
    ext x; unfold scaledGauss1D; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian (B ^ 2 / 2)]
  have h1 : Real.pi / (B ^ 2 / 2) = 2 * Real.pi / B ^ 2 := by ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hB.le]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hB.ne', hsq]

private lemma integrable_pow_mul_scaledGauss1D {B : ℝ} (hB : 0 < B) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * scaledGauss1D B x) volume := by
  -- Use |x|^k * exp(-B^2 x^2 / 2) ≤ C * exp(-B^2 x^2 / 4)
  have hbase : Integrable (fun x : ℝ => Real.exp (-(B ^ 2 / 4) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hbound : ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * Real.exp (-(B ^ 2 / 4) * x ^ 2) ≤ C := by
    refine ⟨max 1 ((k.factorial : ℝ) / (B ^ 2 / 4) ^ k), fun x => ?_⟩
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h2 : Real.exp (-(B ^ 2 / 4) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have h3 : (1 : ℝ) ≤ max 1 ((k.factorial : ℝ) / (B ^ 2 / 4) ^ k) := le_max_left _ _
      nlinarith [pow_nonneg (abs_nonneg x) k, Real.exp_pos (-(B ^ 2 / 4) * x ^ 2)]
    · push Not at hx
      have hy : 0 ≤ (B ^ 2 / 4) * x ^ 2 := by positivity
      have hexp := Real.pow_div_factorial_le_exp ((B ^ 2 / 4) * x ^ 2) hy k
      have hx2 : |x| ≤ x ^ 2 := by nlinarith [sq_abs x]
      have hpow_le : |x| ^ k ≤ ((B ^ 2 / 4) * x ^ 2) ^ k / (B ^ 2 / 4) ^ k := by
        rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero k (by positivity))]
        exact pow_le_pow_left₀ (abs_nonneg x) hx2 k
      have hinv : Real.exp (-(B ^ 2 / 4) * x ^ 2) = (Real.exp ((B ^ 2 / 4) * x ^ 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hinv]
      have hdenom : 0 < Real.exp ((B ^ 2 / 4) * x ^ 2) := Real.exp_pos _
      rw [← div_eq_mul_inv, div_le_iff₀ hdenom]
      have hstep : |x| ^ k ≤ (k.factorial : ℝ) / (B ^ 2 / 4) ^ k * Real.exp ((B ^ 2 / 4) * x ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ (k.factorial : ℝ) / (B ^ 2 / 4) ^ k by positivity)
        have hsimpl : (k.factorial : ℝ) / (B ^ 2 / 4) ^ k * (((B ^ 2 / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) =
            ((B ^ 2 / 4) * x ^ 2) ^ k / (B ^ 2 / 4) ^ k := by
          have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          field_simp [hk0]
        linarith
      exact le_trans hstep (mul_le_mul_of_nonneg_right (le_max_right _ _) hdenom.le)
  obtain ⟨C, hC⟩ := hbound
  refine Integrable.mono' (hbase.const_mul (max C 1 * (B / Real.sqrt (2 * Real.pi)))) ?_ ?_
  · exact (continuous_abs.pow k |>.mul
      (continuous_const.mul (Real.continuous_exp.comp (by fun_prop)))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (scaledGauss1D_pos hB x).le)]
    unfold scaledGauss1D
    have hsplit : Real.exp (-(B * x) ^ 2 / 2) =
        Real.exp (-(B ^ 2 / 4) * x ^ 2) * Real.exp (-(B ^ 2 / 4) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h1 : |x| ^ k * Real.exp (-(B ^ 2 / 4) * x ^ 2) ≤ max C 1 := le_trans (hC x) (le_max_left _ _)
    have h2 : 0 ≤ B / Real.sqrt (2 * Real.pi) := by positivity
    have h3 : 0 ≤ Real.exp (-(B ^ 2 / 4) * x ^ 2) := (Real.exp_pos _).le
    calc |x| ^ k * (B / Real.sqrt (2 * Real.pi) *
            (Real.exp (-(B ^ 2 / 4) * x ^ 2) * Real.exp (-(B ^ 2 / 4) * x ^ 2)))
        = (|x| ^ k * Real.exp (-(B ^ 2 / 4) * x ^ 2)) *
            (B / Real.sqrt (2 * Real.pi) * Real.exp (-(B ^ 2 / 4) * x ^ 2)) := by ring
      _ ≤ max C 1 * (B / Real.sqrt (2 * Real.pi) * Real.exp (-(B ^ 2 / 4) * x ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg h2 h3)
      _ = max C 1 * (B / Real.sqrt (2 * Real.pi)) * Real.exp (-(B ^ 2 / 4) * x ^ 2) := by ring

private lemma integral_sq_mul_scaledGauss1D {B : ℝ} (hB : 0 < B) :
    (∫ x : ℝ, x ^ 2 * scaledGauss1D B x) = B⁻¹ ^ 2 := by
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * scaledGauss1D B x) volume := by
    have h := integrable_pow_mul_scaledGauss1D hB 2
    simpa [sq_abs] using h
  have hint1 : Integrable (scaledGauss1D B) volume := scaledGauss1D_integrable hB
  let F : ℝ → ℝ := fun x => -x * scaledGauss1D B x
  have hderiv : ∀ x : ℝ, HasDerivAt F (((B * x) ^ 2 - 1) * scaledGauss1D B x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => -(B * t) ^ 2 / 2) (-(B ^ 2 * x)) x := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hb := ha.const_mul (-(B ^ 2 / 2))
      convert hb using 1
      · ext t; ring
      · ring
    have h3 : HasDerivAt (scaledGauss1D B) (-(B ^ 2 * x) * scaledGauss1D B x) x := by
      unfold scaledGauss1D
      have hc := (h2.exp).const_mul (B / Real.sqrt (2 * Real.pi))
      convert hc using 1
      ring
    have hm := h1.mul h3
    convert hm using 1
    ring
  have htend_top : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-(B ^ 2 / 2) * x ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x => 2 / B ^ 2 * x⁻¹) ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
        have hy : 0 ≤ (B ^ 2 / 2) * x ^ 2 := by positivity
        have hexp := Real.add_one_le_exp ((B ^ 2 / 2) * x ^ 2)
        have hpos : 0 < Real.exp ((B ^ 2 / 2) * x ^ 2) := Real.exp_pos _
        rw [show -(B ^ 2 / 2) * x ^ 2 = -((B ^ 2 / 2) * x ^ 2) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ hpos]
        have hcalc : x ≤ 2 / B ^ 2 * x⁻¹ * ((B ^ 2 / 2) * x ^ 2) := by
          have hx0 : x ≠ 0 := by linarith
          field_simp [hx0, hB.ne']
          ring_nf; rfl
        have hpos2 : 0 ≤ 2 / B ^ 2 * x⁻¹ := by positivity
        nlinarith
      · have h := tendsto_inv_atTop_zero.const_mul (2 / B ^ 2)
        rwa [mul_zero] at h
    have h2 : F = fun x => -(B / Real.sqrt (2 * Real.pi)) * (x * Real.exp (-(B ^ 2 / 2) * x ^ 2)) := by
      ext x; dsimp [F]; unfold scaledGauss1D; ring_nf
    rw [h2]
    simpa using h1.const_mul (-(B / Real.sqrt (2 * Real.pi)))
  have htend_bot : Tendsto F atBot (𝓝 0) := by
    have hcomp : F ∘ Neg.neg = fun x => -F x := by
      ext x; dsimp [F]; unfold scaledGauss1D; ring_nf
    have h := (htend_top.neg).comp tendsto_neg_atBot_atTop
    have heq : (fun x => -F (-x)) = F := by
      ext x; dsimp [F]; unfold scaledGauss1D; ring_nf
    simpa [Function.comp_def, heq] using h
  have hintF' : Integrable (fun x : ℝ => ((B * x) ^ 2 - 1) * scaledGauss1D B x) volume := by
    have heq : (fun x : ℝ => ((B * x) ^ 2 - 1) * scaledGauss1D B x) =
        fun x => B ^ 2 * (x ^ 2 * scaledGauss1D B x) - scaledGauss1D B x := by
      ext x; ring
    rw [heq]
    exact (hint2.const_mul (B ^ 2)).sub hint1
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hintF' htend_bot htend_top
  rw [sub_self] at hzero
  have hsplit : (∫ x : ℝ, ((B * x) ^ 2 - 1) * scaledGauss1D B x) =
      B ^ 2 * (∫ x : ℝ, x ^ 2 * scaledGauss1D B x) - ∫ x : ℝ, scaledGauss1D B x := by
    have heq : (fun x : ℝ => ((B * x) ^ 2 - 1) * scaledGauss1D B x) =
        fun x => B ^ 2 * (x ^ 2 * scaledGauss1D B x) - scaledGauss1D B x := by
      ext x; ring
    rw [heq, integral_sub (hint2.const_mul (B ^ 2)) hint1, integral_const_mul]
  rw [hsplit, integral_scaledGauss1D hB] at hzero
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB.ne'
  rw [inv_pow]
  field_simp [hB2]
  linarith

private lemma scaledGauss_eq_exp {n : ℕ} {B : ℝ} (x : Vec n) :
    scaledGauss n B x =
      (B / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(B ^ 2 / 2) * sqNormVec x) := by
  unfold scaledGauss scaledGauss1D sqNormVec innerVec
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma integrable_sum_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_sum_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_sum_fin s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma scaledGauss_law {n : ℕ} {B : ℝ} (hB : 0 < B) :
    Entropy.Law volume (scaledGauss n B) := by
  have hint_prod : Integrable (scaledGauss n B) volume :=
    Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ : Fin n => scaledGauss1D B) (fun _ => scaledGauss1D_integrable hB)
  have hmass : (∫ x : Vec n, scaledGauss n B x) = 1 := by
    have h := MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun _ : Fin n => scaledGauss1D B)
    simp only [integral_scaledGauss1D hB, Finset.prod_const_one] at h
    exact h
  have hlogInt : Integrable (fun x : Vec n => scaledGauss n B x * Real.log (scaledGauss n B x)) volume := by
    have hlog_eq : ∀ x : Vec n, scaledGauss n B x * Real.log (scaledGauss n B x) =
        ((n : ℝ) * Real.log (B / Real.sqrt (2 * Real.pi))) * scaledGauss n B x -
          (B ^ 2 / 2) * ∑ i : Fin n, (x i) ^ 2 * scaledGauss n B x := by
      intro x
      set c := scaledGauss n B x
      have hc : Real.log c = (n : ℝ) * Real.log (B / Real.sqrt (2 * Real.pi)) -
          (B ^ 2 / 2) * ∑ i : Fin n, (x i) ^ 2 := by
        dsimp [c]
        rw [scaledGauss_eq_exp, Real.log_mul (pow_ne_zero n (by positivity)) (Real.exp_pos _).ne',
          Real.log_pow, Real.log_exp]
        unfold sqNormVec innerVec
        have hsq : ∑ i : Fin n, x i * x i = ∑ i : Fin n, (x i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => (sq (x i)).symm
        rw [hsq]; ring
      rw [hc, mul_sub, mul_comm c _, mul_left_comm c _ _, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp_rw [hlog_eq]
    refine (hint_prod.const_mul _).sub ((integrable_sum_fin _ _ fun i _ => ?_).const_mul _)
    have hprod : Integrable (fun x : Vec n => ∏ j : Fin n,
        (if j = i then (x j) ^ 2 * scaledGauss1D B (x j) else scaledGauss1D B (x j))) volume :=
      Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
        (f := fun j : Fin n => fun t : ℝ =>
          if j = i then t ^ 2 * scaledGauss1D B t else scaledGauss1D B t) (fun j => by
            by_cases hji : j = i
            · subst hji; simpa [sq_abs] using integrable_pow_mul_scaledGauss1D hB 2
            · simpa [hji] using scaledGauss1D_integrable hB)
    refine hprod.congr (.of_forall fun x => ?_)
    dsimp only
    unfold scaledGauss
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => scaledGauss1D B (x j)) (Finset.mem_univ i)]
    simp only [ite_true]
    rw [mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  exact ⟨fun x => (scaledGauss_pos hB x).le, hint_prod, hmass, hlogInt⟩

private lemma entropy_scaledGauss {n : ℕ} {B : ℝ} (hB : 0 < B) :
    Entropy.entropy volume (scaledGauss n B) =
      (n : ℝ) * ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - Real.log B) := by
  have hlaw := scaledGauss_law (n := n) hB
  have hint_prod : Integrable (scaledGauss n B) volume := hlaw.integrable
  have hterm_int : ∀ i : Fin n, Integrable (fun x : Vec n => (x i) ^ 2 * scaledGauss n B x) volume ∧
      (∫ x : Vec n, (x i) ^ 2 * scaledGauss n B x) = B⁻¹ ^ 2 := by
    intro i
    let f : Fin n → ℝ → ℝ := fun j t => if j = i then t ^ 2 * scaledGauss1D B t else scaledGauss1D B t
    have heq : (fun x : Vec n => (x i) ^ 2 * scaledGauss n B x) = fun x => ∏ j : Fin n, f j (x j) := by
      ext x
      unfold scaledGauss
      rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (x j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => scaledGauss1D B (x j)) (Finset.mem_univ i)]
      simp only [f, ite_true, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
    rw [heq]
    constructor
    · exact Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
        (f := f) (fun j => by
          by_cases hji : j = i
          · subst hji; simpa [f, sq_abs] using integrable_pow_mul_scaledGauss1D hB 2
          · simpa [f, hji] using scaledGauss1D_integrable hB)
    · have h := MeasureTheory.integral_fintype_prod_volume_eq_prod (f := f)
      rw [h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h1 : (∫ t : ℝ, f i t) = B⁻¹ ^ 2 := by
        simp only [f, ite_true]
        exact integral_sq_mul_scaledGauss1D hB
      have h2 : ∏ j ∈ Finset.univ.erase i, (∫ t : ℝ, f j t) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        simp only [f, Finset.ne_of_mem_erase hj, ite_false]
        exact integral_scaledGauss1D hB
      rw [h1, h2, mul_one]
  unfold Entropy.entropy
  have hlog_eq : ∀ x : Vec n, scaledGauss n B x * Real.log (scaledGauss n B x) =
      ((n : ℝ) * Real.log (B / Real.sqrt (2 * Real.pi))) * scaledGauss n B x -
        (B ^ 2 / 2) * ∑ i : Fin n, (x i) ^ 2 * scaledGauss n B x := by
    intro x
    set c := scaledGauss n B x
    have hc : Real.log c = (n : ℝ) * Real.log (B / Real.sqrt (2 * Real.pi)) -
        (B ^ 2 / 2) * ∑ i : Fin n, (x i) ^ 2 := by
      dsimp [c]
      rw [scaledGauss_eq_exp, Real.log_mul (pow_ne_zero n (by positivity)) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
      unfold sqNormVec innerVec
      have hsq : ∑ i : Fin n, x i * x i = ∑ i : Fin n, (x i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => (sq (x i)).symm
      rw [hsq]; ring
    rw [hc, mul_sub, mul_comm c _, mul_left_comm c _ _, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hlog_eq]
  have hpart1 : Integrable (fun x : Vec n =>
      ((n : ℝ) * Real.log (B / Real.sqrt (2 * Real.pi))) * scaledGauss n B x) volume :=
    hint_prod.const_mul _
  have hpart2 : Integrable (fun x : Vec n =>
      (B ^ 2 / 2) * ∑ i : Fin n, (x i) ^ 2 * scaledGauss n B x) volume :=
    (integrable_sum_fin _ _ fun i _ => (hterm_int i).1).const_mul _
  rw [integral_sub hpart1 hpart2, integral_const_mul, hlaw.mass, mul_one, integral_const_mul,
    integral_sum_fin _ _ fun i _ => (hterm_int i).1]
  simp_rw [(hterm_int _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.log_div hB.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, inv_pow]
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB.ne'
  field_simp [hB2]
  ring

private lemma lintegral_scaledGauss_proj {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B)
    (u : UnitSphere n) {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    (∫⁻ x : Vec n, ENNReal.ofReal (φ |innerVec u.1 x| * scaledGauss n B x)) =
      ENNReal.ofReal (densRefYExp B φ) := by
  -- Construct an orthogonal transformation sending e_0 to u
  let i0 : Fin n := ⟨0, by omega⟩
  let v0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u.1
  have hv0_norm : ‖v0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin n, ‖v0 i‖ ^ 2 = 1 := by
      have hu := u.2
      unfold innerVec at hu
      simp only [Real.norm_eq_abs, sq_abs]
      simpa [v0, sq] using hu
    rw [hsq, Real.sqrt_one]
  have horth : Orthonormal ℝ ((↑) : ({v0} : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subtype.ext (by
      have ha := a.2; have hb := b.2; simp only [Set.mem_singleton_iff] at ha hb; exact ha.trans hb.symm)
    subst hab
    have ha : (a : EuclideanSpace ℝ (Fin n)) = v0 := a.2
    simp [ha, inner_self_eq_norm_sq_to_K, hv0_norm]
  obtain ⟨w, b0, hv0w, hb0⟩ := horth.exists_orthonormalBasis_extension
  have hcard : Fintype.card w = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis b0.toBasis, finrank_euclideanSpace_fin, Fintype.card_fin]
  have hmem_v0 : v0 ∈ w := hv0w (Set.mem_singleton v0)
  let e_idx_raw : w ≃ Fin n := Fintype.equivOfCardEq hcard
  let j0 : Fin n := e_idx_raw ⟨v0, hmem_v0⟩
  let e_idx : w ≃ Fin n := e_idx_raw.trans (Equiv.swap j0 i0)
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b0.reindex e_idx
  have hb0_val : b i0 = v0 := by
    have heinv : e_idx.symm i0 = ⟨v0, hmem_v0⟩ := by
      dsimp [e_idx, j0]
      rw [Equiv.swap_apply_right, Equiv.symm_apply_apply]
    simp only [b, OrthonormalBasis.reindex_apply, heinv]
    exact congrFun hb0 ⟨v0, hmem_v0⟩
  -- Measure-preserving bijection on Vec n via PiLp.volume_preserving_toLp / ofLp
  let rot : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr.symm
  have hrot_mp : MeasurePreserving rot volume volume := rot.measurePreserving
  let e : Vec n ≃ᵐ Vec n :=
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans rot.toHomeomorph.toMeasurableEquiv).trans
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have htoLp_mp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have hofLp_mp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have he_mp : MeasurePreserving e volume volume :=
    hofLp_mp.comp (hrot_mp.comp htoLp_mp)
  -- Evaluate innerVec u.1 (e y) = y i0 and sqNormVec (e y) = sqNormVec y
  have hinner : ∀ y : Vec n, innerVec u.1 (e y) = y i0 := by
    intro y
    have h1 : innerVec u.1 (e y) = @inner ℝ _ _ v0 (rot (WithLp.toLp 2 y)) := by
      change innerVec u.1 (WithLp.ofLp (rot (WithLp.toLp 2 y))) = _
      unfold innerVec
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, v0, mul_comm]
    rw [h1, ← hb0_val]
    have h2 : @inner ℝ _ _ (b i0) (b.repr.symm (WithLp.toLp 2 y)) = (WithLp.toLp 2 y) i0 := by
      have := b.repr.inner_map_map (b i0) (b.repr.symm (WithLp.toLp 2 y))
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      rw [← this, b.repr_self, EuclideanSpace.inner_single_left]
      simp
    exact h2
  have hsqnorm : ∀ y : Vec n, sqNormVec (e y) = sqNormVec y := by
    intro y
    have hnorm : ∀ z : Vec n, sqNormVec z = ‖WithLp.toLp 2 z‖ ^ 2 := by
      intro z
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      unfold sqNormVec innerVec
      simp [sq, Real.norm_eq_abs]
    rw [hnorm, hnorm]
    have heval : WithLp.toLp 2 (e y) = rot (WithLp.toLp 2 y) := by
      simp [e]
    rw [heval, rot.norm_map]
  have hgauss_inv : ∀ y : Vec n, scaledGauss n B (e y) = scaledGauss n B y := by
    intro y
    rw [scaledGauss_eq_exp, scaledGauss_eq_exp, hsqnorm y]
  -- Change of variables by e
  have hchg : (∫⁻ x : Vec n, ENNReal.ofReal (φ |innerVec u.1 x| * scaledGauss n B x)) =
      ∫⁻ y : Vec n, ENNReal.ofReal (φ |y i0| * scaledGauss n B y) := by
    have h := he_mp.lintegral_comp_emb e.measurableEmbedding
      (fun x => ENNReal.ofReal (φ |innerVec u.1 x| * scaledGauss n B x))
    rw [← h]
    congr 1; ext y; rw [hinner y, hgauss_inv y]
  rw [hchg]
  -- Now factor using Bochner integral_fintype_prod_volume_eq_prod!
  have hint_1d : Integrable (fun t : ℝ => φ |t| * scaledGauss1D B t) volume := by
    have hdom : Integrable (fun t : ℝ => (|t| + |t| ^ 4) * scaledGauss1D B t) volume := by
      have h1 := integrable_pow_mul_scaledGauss1D hB 1
      have h4 := integrable_pow_mul_scaledGauss1D hB 4
      have heq : (fun t : ℝ => (|t| + |t| ^ 4) * scaledGauss1D B t) =
          fun t => |t| ^ 1 * scaledGauss1D B t + |t| ^ 4 * scaledGauss1D B t := by
        ext t; ring
      rw [heq]; exact h1.add h4
    refine hdom.mono' ?_ (.of_forall fun t => ?_)
    · have hcont : Continuous (fun t : ℝ => φ |t|) :=
        (continuousOn_iff_continuous_restrict.mp hφ.1).comp (continuous_abs.subtype_mk fun t => abs_nonneg t)
      exact (hcont.mul (continuous_const.mul (Real.continuous_exp.comp (by fun_prop)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hφ.2.1 _ (abs_nonneg _)) (scaledGauss1D_pos hB _).le)]
      have hle := Potential.admissibleFn_le_max hφ (abs_nonneg t)
      have hmax : max |t| (|t| ^ 4) ≤ |t| + |t| ^ 4 :=
        max_le (by linarith [pow_nonneg (abs_nonneg t) 4]) (by linarith [abs_nonneg t])
      exact mul_le_mul_of_nonneg_right (le_trans hle hmax) (scaledGauss1D_pos hB _).le
  let G : Fin n → ℝ → ℝ := fun j t =>
    if j = i0 then φ |t| * scaledGauss1D B t else scaledGauss1D B t
  have hfactor : ∀ y : Vec n, φ |y i0| * scaledGauss n B y = ∏ j : Fin n, G j (y j) := by
    intro y
    unfold scaledGauss
    rw [← Finset.mul_prod_erase Finset.univ (fun j => scaledGauss1D B (y j)) (Finset.mem_univ i0),
      ← Finset.mul_prod_erase Finset.univ (fun j => G j (y j)) (Finset.mem_univ i0),
      ← mul_assoc]
    simp only [G, ite_true]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hj)]
  have hint_prod : Integrable (fun y : Vec n => φ |y i0| * scaledGauss n B y) volume := by
    have h := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ)) (f := G) (fun j => by
      by_cases hji : j = i0
      · subst hji; simpa [G] using hint_1d
      · simpa [G, hji] using scaledGauss1D_integrable hB)
    exact h.congr (.of_forall fun y => (hfactor y).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
    (.of_forall fun y => mul_nonneg (hφ.2.1 _ (abs_nonneg _)) (scaledGauss_pos hB y).le)]
  congr 1
  have hprod_eq : (∫ y : Vec n, φ |y i0| * scaledGauss n B y) = ∫ t : ℝ, φ |t| * scaledGauss1D B t := by
    rw [integral_congr_ae (.of_forall hfactor)]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (f := G),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∏ j ∈ Finset.univ.erase i0, (∫ t : ℝ, G j t) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp only [G, Finset.ne_of_mem_erase hj, ite_false]
      exact integral_scaledGauss1D hB
    rw [hrest, mul_one]
    simp only [G, ite_true]
  rw [hprod_eq]
  -- Substitute s = B * t:
  unfold densRefYExp scaledGauss1D
  have hsub := Measure.integral_comp_mul_left (g := fun s : ℝ =>
    φ (|s| / B) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2))) B
  rw [abs_inv, abs_of_pos hB, smul_eq_mul] at hsub
  have hrew : (fun t : ℝ => φ |t| * (B / Real.sqrt (2 * Real.pi) * Real.exp (-(B * t) ^ 2 / 2))) =
      fun t => B * (φ (|B * t| / B) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((B * t) ^ 2) / 2))) := by
    ext t
    rw [abs_mul, abs_of_pos hB, mul_div_cancel_left₀ _ hB.ne']
    ring
  rw [hrew, integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]

theorem numeric_entropy_bound :
    (12912 / 10000 : ℝ) <
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) := by
  have hpi : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlog_5_3 : Real.log (5 / 3 : ℝ) < 51083 / 100000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (51083 / 100000 : ℝ)) (by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hlog_2pi : (183787 / 100000 : ℝ) < Real.log (2 * Real.pi) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h4 : Real.exp (418935 / 1000000 : ℝ) < 1520342 / 1000000 := by
      have hb := Real.exp_bound (x := (418935 / 1000000 : ℝ)) (by norm_num) (n := 8) (by norm_num)
      rw [abs_le] at hb
      have hsum := hb.2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have h2 : Real.exp (83787 / 100000 : ℝ) < (1520342 / 1000000 : ℝ) ^ 2 := by
      have heq : (83787 / 100000 : ℝ) = (418935 / 1000000 : ℝ) + (418935 / 1000000 : ℝ) := by norm_num
      rw [heq, Real.exp_add, sq]
      exact mul_lt_mul'' h4 h4 (Real.exp_pos _).le (Real.exp_pos _).le
    have he2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have heq2 : (183787 / 100000 : ℝ) = 1 + (83787 / 100000 : ℝ) := by norm_num
    rw [heq2, Real.exp_add]
    have hmul := mul_lt_mul'' he2 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    linarith
  rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  linarith

theorem thm_1_2_law_proof {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ) :
    let g := expDensity (potential ρ)
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) ≤
      (Entropy.entropy volume g - (1 / 2 : ℝ) * Real.log (Entropy.Affine.cov g).det) / (n : ℝ) ∧
    (12912 / 10000 : ℝ) <
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) := by
  refine ⟨?_, numeric_entropy_bound⟩
  -- Step 1: Whiten to isotropic ρ' via invertible linear map A
  obtain ⟨ρ', A, hρ', htrans, hiso⟩ := Potential.whitening_exp hn hρ
  obtain ⟨hlaw, hfin2, hposdef, hintV⟩ := Potential.expDensity_law hn hρ
  obtain ⟨hlaw', hfin2', hposdef', hintV'⟩ := Potential.expDensity_law hn hρ'
  have hinv : Entropy.entropy volume (expDensity (potential ρ')) -
      (1 / 2 : ℝ) * Real.log (Entropy.Affine.cov (expDensity (potential ρ'))).det =
      Entropy.entropy volume (expDensity (potential ρ)) -
      (1 / 2 : ℝ) * Real.log (Entropy.Affine.cov (expDensity (potential ρ))).det := by
    rw [htrans, Entropy.Affine.entropy_transform A 0 hlaw,
      Entropy.Affine.det_cov_transform A 0 hlaw hfin2,
      Real.log_mul (pow_ne_zero 2 (Entropy.Affine.det_ne_zero A)) hposdef.det_pos.ne',
      Real.log_pow, Real.log_abs]
    ring
  rw [← hinv, hiso.cov_one, Matrix.det_one, Real.log_one, mul_zero, sub_zero]
  set g' := expDensity (potential ρ')
  set B : ℝ := (5 / 3 : ℝ) ^ ((1 : ℝ) / 4)
  have hBpos : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have hB4 : B ^ 4 = 5 / 3 := by
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hB_log : Real.log B = (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) := by
    dsimp [B]
    rw [Real.log_rpow (by norm_num)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ hn_pos, mul_comm]
  rw [← hB_log, ← entropy_scaledGauss (n := n) hBpos]
  -- Step 2: Prove E_{N(0, B^{-2} I)}[V'] ≤ E_{g'}[V'] via Scalar.lem_2_1_scalar_density_proof + Tonelli
  have hAB : 2 / Real.sqrt Real.pi < B := Moments.densRef_quarter_cond.1
  have hq_cond := Moments.densRef_quarter_cond.2
  have hscalar : ∀ᵐ p ∂ρ', densRefYExp B (evalNonneg p.2) ≤
      ∫ x : Vec n, evalNonneg p.2 |innerVec p.1.1 x| * g' x := by
    filter_upwards [hρ'.ae_admissible] with p hp
    have hlem := Scalar.lem_2_1_scalar_density_proof hn hiso p.1 hBpos le_rfl
      (by rw [Moments.densRef_A]; exact hAB.le)
      (by rw [Moments.densRef_B4]; linarith [show B * B ^ 3 = B ^ 4 by ring])
      (by rw [Moments.densRef_A]; exact hq_cond) hp
    exact le_of_mul_le_mul_left hlem hBpos
  have hcont_eval : Continuous (fun q : PairSpace n × Vec n => evalNonneg q.1.2 |innerVec q.1.1.1 q.2|) := by
    have _ : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
    unfold evalNonneg
    have hinner_cont : Continuous (fun q : PairSpace n × Vec n => innerVec q.1.1.1 q.2) := by
      unfold innerVec
      have hterm : ∀ i : Fin n, Continuous (fun q : PairSpace n × Vec n => q.1.1.1 i * q.2 i) := fun i =>
        ((continuous_apply i).comp (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))).mul
          ((continuous_apply i).comp continuous_snd)
      have hsum : ∀ s : Finset (Fin n), Continuous (fun q : PairSpace n × Vec n => ∑ i ∈ s, q.1.1.1 i * q.2 i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm a).add ih
      exact hsum Finset.univ
    have harg : Continuous (fun q : PairSpace n × Vec n =>
        (⟨max |innerVec q.1.1.1 q.2| 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
      Continuous.subtype_mk (Continuous.max hinner_cont.abs continuous_const) _
    exact (continuous_eval (F := C(Set.Ici (0 : ℝ), ℝ))).comp ((continuous_snd.comp continuous_fst).prodMk harg)
  have _ : SFinite ρ' := by have := hρ'.isFinite; infer_instance
  -- Integrability of potential ρ' * scaledGauss n B
  have hint_V_gauss : Integrable (fun x : Vec n => potential ρ' x * scaledGauss n B x) volume := by
    obtain ⟨C, hC0, hC⟩ := Potential.potential_upper_growth hρ'
    have hdom : Integrable (fun x : Vec n =>
        C * (n : ℝ) * (1 + ∑ i : Fin n, (|x i| + (x i) ^ 4)) * scaledGauss n B x) volume := by
      have h1 : Integrable (scaledGauss n B) volume := (scaledGauss_law hBpos).integrable
      have hterm : ∀ i : Fin n, ∀ k : ℕ, Integrable (fun x : Vec n => |x i| ^ k * scaledGauss n B x) volume := by
        intro i k
        have h := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
          (f := fun j t => if j = i then |t| ^ k * scaledGauss1D B t else scaledGauss1D B t) (fun j => by
            by_cases hji : j = i
            · subst hji; simpa using integrable_pow_mul_scaledGauss1D hBpos k
            · simpa [hji] using scaledGauss1D_integrable hBpos)
        refine h.congr (.of_forall fun x => ?_)
        dsimp only
        unfold scaledGauss
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => scaledGauss1D B (x j)) (Finset.mem_univ i)]
        simp only [ite_true, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [Finset.ne_of_mem_erase hj]
      have hsum : Integrable (fun x : Vec n =>
          (∑ i : Fin n, (|x i| * scaledGauss n B x + |x i| ^ 4 * scaledGauss n B x))) volume :=
        integrable_sum_fin _ _ fun i _ => by
          have ht1 : Integrable (fun x : Vec n => |x i| * scaledGauss n B x) volume := by
            simpa using hterm i 1
          exact ht1.add (hterm i 4)
      have hcomb := (h1.add hsum).const_mul (C * (n : ℝ))
      refine hcomb.congr (.of_forall fun x => ?_)
      simp only [Pi.add_apply]
      have hrew : (∑ i : Fin n, (|x i| + (x i) ^ 4)) * scaledGauss n B x =
          ∑ i : Fin n, (|x i| * scaledGauss n B x + |x i| ^ 4 * scaledGauss n B x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h4 : |x i| ^ 4 = (x i) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rw [add_mul, h4]
      rw [← hrew]
      ring
    have hcont_g : Continuous (scaledGauss n B) := by
      unfold scaledGauss scaledGauss1D
      fun_prop
    refine hdom.mono' ((Potential.potential_continuous hρ').mul hcont_g).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Potential.potential_nonneg hρ' x) (scaledGauss_pos hBpos x).le)]
    refine mul_le_mul_of_nonneg_right (le_trans (hC x) ?_) (scaledGauss_pos hBpos x).le
    have hnorm1 : normVec x ≤ ∑ i : Fin n, |x i| := by
      unfold normVec sqNormVec innerVec
      rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
      have hsum_sq : ∑ i : Fin n, x i * x i ≤ (∑ i : Fin n, |x i|) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : |x i| ≤ ∑ j : Fin n, |x j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
        calc x i * x i = |x i| * |x i| := (abs_mul_abs_self (x i)).symm
          _ ≤ |x i| * ∑ j : Fin n, |x j| := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
      exact hsum_sq
    have hnorm4 : (normVec x) ^ 4 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 4 := by
      have hsq_nn : 0 ≤ sqNormVec x := by
        unfold sqNormVec innerVec; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have h4 : (normVec x) ^ 4 = (sqNormVec x) ^ 2 := by
        unfold normVec
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hsq_nn]
      rw [h4]
      unfold sqNormVec innerVec
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => x i ^ 2)
      simp only [Finset.card_univ, Fintype.card_fin] at hcs
      have heq1 : ∑ i : Fin n, x i * x i = ∑ i : Fin n, x i ^ 2 :=
        Finset.sum_congr rfl fun i _ => (sq (x i)).symm
      have heq2 : ∑ i : Fin n, (x i ^ 2) ^ 2 = ∑ i : Fin n, x i ^ 4 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [heq1, ← heq2]
      exact hcs
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsum1_nn : 0 ≤ ∑ i : Fin n, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hsum_split : ∑ i : Fin n, (|x i| + (x i) ^ 4) =
        (∑ i : Fin n, |x i|) + ∑ i : Fin n, (x i) ^ 4 := Finset.sum_add_distrib
    have hbound_vec : normVec x + (normVec x) ^ 4 ≤
        (n : ℝ) * (1 + ∑ i : Fin n, (|x i| + (x i) ^ 4)) := by
      rw [hsum_split]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hbound_vec hC0
    linarith
  -- Now compare lintegrals via Tonelli!
  have hZpos : 0 < ∫ x : Vec n, Real.exp (-potential ρ' x) := by
    by_contra hle
    push Not at hle
    have h0 : ∀ x, g' x ≤ 0 := fun x => div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
    have h1 : (∫ x, g' x) ≤ 0 := integral_nonpos h0
    linarith [hlaw'.mass]
  have hg'_pos : ∀ x : Vec n, 0 < g' x := fun x => div_pos (Real.exp_pos _) hZpos
  have hEV_le : (∫ x : Vec n, potential ρ' x * scaledGauss n B x) ≤
      ∫ x : Vec n, potential ρ' x * g' x := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x =>
      mul_nonneg (Potential.potential_nonneg hρ' x) (hg'_pos x).le)]
    rw [ofReal_integral_eq_lintegral_ofReal hint_V_gauss
      (.of_forall fun x => mul_nonneg (Potential.potential_nonneg hρ' x) (scaledGauss_pos hBpos x).le),
      ofReal_integral_eq_lintegral_ofReal hintV'
      (.of_forall fun x => mul_nonneg (Potential.potential_nonneg hρ' x) (hg'_pos x).le)]
    have hV_lin : ∀ x : Vec n, ENNReal.ofReal (potential ρ' x) =
        ∫⁻ p : PairSpace n, ENNReal.ofReal (evalNonneg p.2 |innerVec p.1.1 x|) ∂ρ' := by
      intro x
      -- potential ρ' x = ∫ p, evalNonneg p.2 |innerVec p.1.1 x| ∂ρ'
      have hint_p : Integrable (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 x|) ρ' := by
        have hbd : ∀ᵐ p ∂ρ', ‖evalNonneg p.2 |innerVec p.1.1 x|‖ ≤
            max (normVec x) ((normVec x) ^ 4) := by
          filter_upwards [hρ'.ae_admissible] with p hp
          rw [Real.norm_of_nonneg (hp.2.1 _ (abs_nonneg _))]
          have hcs : |innerVec p.1.1 x| ≤ normVec x := by
            have h1 := abs_real_inner_le_norm (WithLp.toLp 2 p.1.1) (WithLp.toLp 2 x)
            have hnorm_u : ‖WithLp.toLp 2 p.1.1‖ = 1 := by
              rw [EuclideanSpace.norm_eq]
              have hu := p.1.2; unfold innerVec at hu
              simp only [Real.norm_eq_abs, sq_abs]
              rw [show (∑ i, p.1.1 i ^ 2) = 1 by simpa [sq] using hu, Real.sqrt_one]
            have hnorm_x : ‖WithLp.toLp 2 x‖ = normVec x := by
              rw [EuclideanSpace.norm_eq]; unfold normVec sqNormVec innerVec; simp [sq, Real.norm_eq_abs]
            have hin : @inner ℝ _ _ (WithLp.toLp 2 p.1.1) (WithLp.toLp 2 x) = innerVec p.1.1 x := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]; unfold innerVec; simp [dotProduct, mul_comm]
            rw [hnorm_u, one_mul, hnorm_x, hin] at h1
            exact h1
          have hmono := Potential.admissibleFn_mono hp (abs_nonneg _)
            (le_trans (abs_nonneg _) hcs) hcs
          exact le_trans hmono (Potential.admissibleFn_le_max hp (le_trans (abs_nonneg _) hcs))
        have _ := hρ'.isFinite
        exact (integrable_const _).mono'
          ((hcont_eval.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) hbd
      rw [potential, ofReal_integral_eq_lintegral_ofReal hint_p]
      filter_upwards [hρ'.ae_admissible] with p hp
      exact hp.2.1 _ (abs_nonneg _)
    have hmeas_eval_x : ∀ x : Vec n, Measurable (fun p : PairSpace n =>
        ENNReal.ofReal (evalNonneg p.2 |innerVec p.1.1 x|)) := fun x =>
      (hcont_eval.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
    have hcont_g : Continuous (scaledGauss n B) := by
      unfold scaledGauss scaledGauss1D; fun_prop
    have hLHS : (∫⁻ x : Vec n, ENNReal.ofReal (potential ρ' x * scaledGauss n B x)) =
        ∫⁻ p : PairSpace n, ∫⁻ x : Vec n,
          ENNReal.ofReal (evalNonneg p.2 |innerVec p.1.1 x| * scaledGauss n B x) ∂volume ∂ρ' := by
      calc (∫⁻ x : Vec n, ENNReal.ofReal (potential ρ' x * scaledGauss n B x))
          = ∫⁻ x : Vec n, (∫⁻ p : PairSpace n,
              ENNReal.ofReal (evalNonneg p.2 |innerVec p.1.1 x| * scaledGauss n B x) ∂ρ') := by
            refine lintegral_congr fun x => ?_
            rw [ENNReal.ofReal_mul (Potential.potential_nonneg hρ' x), hV_lin x,
              ← lintegral_mul_const _ (hmeas_eval_x x)]
            refine lintegral_congr_ae ?_
            filter_upwards [hρ'.ae_admissible] with p hp
            rw [ENNReal.ofReal_mul (hp.2.1 _ (abs_nonneg _))]
        _ = ∫⁻ p : PairSpace n, ∫⁻ x : Vec n,
              ENNReal.ofReal (evalNonneg p.2 |innerVec p.1.1 x| * scaledGauss n B x) ∂volume ∂ρ' := by
            symm
            exact lintegral_lintegral_swap
              ((hcont_eval.mul (hcont_g.comp continuous_snd)).measurable.ennreal_ofReal).aemeasurable
    have hRHS : (∫⁻ x : Vec n, ENNReal.ofReal (potential ρ' x * g' x)) =
        ∫⁻ p : PairSpace n, ∫⁻ x : Vec n,
          ENNReal.ofReal (evalNonneg p.2 |innerVec p.1.1 x| * g' x) ∂volume ∂ρ' := by
      calc (∫⁻ x : Vec n, ENNReal.ofReal (potential ρ' x * g' x))
          = ∫⁻ x : Vec n, (∫⁻ p : PairSpace n,
              ENNReal.ofReal (evalNonneg p.2 |innerVec p.1.1 x| * g' x) ∂ρ') := by
            refine lintegral_congr fun x => ?_
            rw [ENNReal.ofReal_mul (Potential.potential_nonneg hρ' x), hV_lin x,
              ← lintegral_mul_const _ (hmeas_eval_x x)]
            refine lintegral_congr_ae ?_
            filter_upwards [hρ'.ae_admissible] with p hp
            rw [ENNReal.ofReal_mul (hp.2.1 _ (abs_nonneg _))]
        _ = ∫⁻ p : PairSpace n, ∫⁻ x : Vec n,
              ENNReal.ofReal (evalNonneg p.2 |innerVec p.1.1 x| * g' x) ∂volume ∂ρ' := by
            symm
            exact lintegral_lintegral_swap
              ((hcont_eval.measurable.mul (hiso.density.measurable.comp measurable_snd)).ennreal_ofReal).aemeasurable
    rw [hLHS, hRHS]
    refine lintegral_mono_ae ?_
    filter_upwards [hρ'.ae_admissible, hscalar] with p hp hsc
    rw [lintegral_scaledGauss_proj hn hBpos p.1 hp]
    have hle1 : ENNReal.ofReal (densRefYExp B (evalNonneg p.2)) ≤
        ENNReal.ofReal (∫ x : Vec n, evalNonneg p.2 |innerVec p.1.1 x| * g' x) :=
      ENNReal.ofReal_le_ofReal hsc
    refine le_trans hle1 ?_
    by_cases hint_px : Integrable (fun x : Vec n => evalNonneg p.2 |innerVec p.1.1 x| * g' x) volume
    · rw [ofReal_integral_eq_lintegral_ofReal hint_px
        (.of_forall fun x => mul_nonneg (hp.2.1 _ (abs_nonneg _)) (hg'_pos x).le)]
    · rw [integral_undef hint_px, ENNReal.ofReal_zero]
      exact bot_le
  -- Step 3: Gibbs inequality entropy_le_cross_entropy
  set Z : ℝ := ∫ x : Vec n, Real.exp (-potential ρ' x)
  have hlog_g' : ∀ x : Vec n, Real.log (g' x) = -potential ρ' x - Real.log Z := by
    intro x
    unfold g' expDensity
    rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hint_neg_V_gauss : Integrable (fun x : Vec n => -(potential ρ' x * scaledGauss n B x)) volume :=
    hint_V_gauss.neg
  have hint_logZ_gauss : Integrable (fun x : Vec n => Real.log Z * scaledGauss n B x) volume :=
    (scaledGauss_law hBpos).integrable.const_mul _
  have hcross_int : Integrable (fun x : Vec n => scaledGauss n B x * Real.log (g' x)) volume := by
    have heq : (fun x : Vec n => scaledGauss n B x * Real.log (g' x)) =
        fun x => -(potential ρ' x * scaledGauss n B x) - Real.log Z * scaledGauss n B x := by
      ext x; rw [hlog_g' x]; ring
    rw [heq]
    exact hint_neg_V_gauss.sub hint_logZ_gauss
  have hgibbs := Entropy.entropy_le_cross_entropy (scaledGauss_law (n := n) hBpos)
    hlaw'.integrable hlaw'.mass (.of_forall fun x => (hg'_pos x).le)
    (.of_forall fun x _ => hg'_pos x) hcross_int
  have hcross_val : -(∫ x : Vec n, scaledGauss n B x * Real.log (g' x)) =
      (∫ x : Vec n, potential ρ' x * scaledGauss n B x) + Real.log Z := by
    have heq : (fun x : Vec n => scaledGauss n B x * Real.log (g' x)) =
        fun x => -(potential ρ' x * scaledGauss n B x) - Real.log Z * scaledGauss n B x := by
      ext x; rw [hlog_g' x]; ring
    rw [heq, integral_sub hint_neg_V_gauss hint_logZ_gauss,
      integral_neg, integral_const_mul, (scaledGauss_law hBpos).mass, mul_one]
    ring
  have hint_neg_V' : Integrable (fun x : Vec n => -(potential ρ' x * g' x)) volume := hintV'.neg
  have hint_logZ_g' : Integrable (fun x : Vec n => Real.log Z * g' x) volume :=
    hlaw'.integrable.const_mul _
  have hent_g' : Entropy.entropy volume g' = (∫ x : Vec n, potential ρ' x * g' x) + Real.log Z := by
    unfold Entropy.entropy
    have heq : (fun x : Vec n => g' x * Real.log (g' x)) =
        fun x => -(potential ρ' x * g' x) - Real.log Z * g' x := by
      ext x; rw [hlog_g' x]; ring
    rw [heq, integral_sub hint_neg_V' hint_logZ_g',
      integral_neg, integral_const_mul, hlaw'.mass, mul_one]
    ring
  linarith

end PowersSlicing.Proofs.EntropyThm