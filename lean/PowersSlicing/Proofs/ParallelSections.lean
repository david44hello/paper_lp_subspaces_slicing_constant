-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
public import PowersSlicing.Brunn.PDEFoundation.FunctionalInequalities.BrunnMinkowski.Core
public import PowersSlicing.Proofs.Spherical

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Pointwise

namespace PowersSlicing.Proofs.ParallelSections

/-! # Parallel Section Densities, Universal Bound, and Plateau Bound (§4)

Proves for any origin-symmetric isotropic convex body `K ⊂ ℝ^n` (`3 ≤ n ≤ 12`):
- `sectionDensity K v t`: the closed-slice representative `f_v(t)` of the density of `|v · Z| / H`
  for `Z ~ U_K` (proved left-continuous on `(0, ∞)` and right-continuous at `0`), with `C_K(v) = f_v(0)`.
- Density bounds and spherical average (equation (4.2)):
  `H / √3 ≤ C(v) ≤ n` and `∫ v, f_v(t) ∂σ = E_ν[D_t(U)]` for `0 < t < 1`.
- Universal witness bound (equation (4.3)):
  For any `0 < t < 1` and `0 < z < 1` with `t² m_2(z) > m_0(z) / H²`,
  `f_v(t) ≤ z^{n-1} / (t m_0(z))`.
- `eq_plateau` (equation (4.4)):
  If `C(v) ≤ h`, `h * t > 1`, `0 ≤ z < 1`, `s = (1/h - t m_0(z))/(1 - m_0(z))`, `0 ≤ s < t`,
  and `h * (s³/3 + (t-s)*(s² m_0(z) + 2 s (t-s) m_1(z) + (t-s)² m_2(z))) ≥ H⁻²`,
  then `f_v(t) ≤ h * z^{n-1}`.
-/

/-- Constant `c_n = 2 κ_{n-1} / κ_n`. -/
def cConst (n : ℕ) : ℝ := 2 * kappa (n - 1) / kappa n

/-- Density factor `D_t(u) = c_n u (1 - t² u²)_+^{(n-1)/2}`. -/
def DtFn (n : ℕ) (t u : ℝ) : ℝ :=
  cConst n * u * (max 0 (1 - t ^ 2 * u ^ 2)) ^ (((n : ℝ) - 1) / 2)

/-- Polynomial moments `m_i(z) = (n-1)! / (n+i)! * ∑_{j=0}^{n-1} ((j+i)!/j!) z^j` for `i = 0, 1, 2`. -/
def polyM (n i : ℕ) (z : ℝ) : ℝ :=
  ((Nat.factorial (n - 1) : ℝ) / (Nat.factorial (n + i) : ℝ)) *
    ∑ j ∈ Finset.range n, ((Nat.factorial (j + i) : ℝ) / (Nat.factorial j : ℝ)) * z ^ j

/-- Closed-slice representative `f_v(t)` of the density of `|v · Z| / H_n` on `[0, ∞)`
for `Z ~ U_K`: `(2 H_n / |K|) * vol_{n-1}(K ∩ {x | v · x = H_n t})`, computed in an orthonormal
basis of the orthogonal complement `(ℝ ∙ v)ᗮ` (proved left-continuous on `(0, ∞)` and
right-continuous at `0`). -/
def sectionDensity {n : ℕ} (K : Set (Vec n))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ) : ℝ :=
  if h : 0 ≤ t then
    let W := (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
    let b := stdOrthonormalBasis ℝ W
    (2 * HConst n / volume.real K) *
      volume.real {y : Fin (Module.finrank ℝ W) → ℝ |
        (HConst n * t) • v.1.ofLp + (∑ j, y j • (b j : EuclideanSpace ℝ (Fin n)).ofLp) ∈ K}
  else 0

/-- Central section value `C(v) = f_v(0)`. -/
def centralVal {n : ℕ} (K : Set (Vec n))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  sectionDensity K v 0

/-! ### Private helper lemmas: constants, body geometry, Brunn–Minkowski, and slice Fubini -/

private lemma HConst_pos (n : ℕ) : 0 < HConst n := by
  unfold HConst
  positivity

private lemma HConst_sq (n : ℕ) : (HConst n) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
  unfold HConst
  exact Real.sq_sqrt (by positivity)

private lemma aConst_pos (n : ℕ) : 0 < aConst n := by
  unfold aConst
  positivity

private lemma aConst_mul_HConst (n : ℕ) : aConst n * HConst n = Real.sqrt ((n : ℝ) + 2) := by
  unfold aConst HConst
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma symConvexBody_zero_mem_interior {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    (0 : Vec n) ∈ interior K := by
  obtain ⟨x, hx⟩ := hK.interiorNonempty
  have hneg_eq : (fun y : Vec n => -y) ⁻¹' K = K := by
    ext y
    constructor
    · intro hy
      simpa using hK.symm (-y) hy
    · intro hy
      exact hK.symm y hy
  have hnegx : -x ∈ interior K := by
    have h := (Homeomorph.neg (Vec n)).preimage_interior K
    change (fun y : Vec n => -y) ⁻¹' interior K = interior ((fun y : Vec n => -y) ⁻¹' K) at h
    rw [hneg_eq] at h
    have hx' : x ∈ (fun y : Vec n => -y) ⁻¹' interior K := by rwa [h]
    simpa using hx'
  have hconv : Convex ℝ (interior K) := hK.convex.interior
  have hmid := hconv hx hnegx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  convert hmid using 1
  ext i
  simp [Pi.add_apply, Pi.smul_apply]

private lemma symConvexBody_volume_pos {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    0 < volume K :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.interiorNonempty)
    (measure_mono interior_subset)

private lemma symConvexBody_volume_ne_top {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    volume K ≠ ∞ :=
  hK.compact.measure_lt_top.ne

private lemma symConvexBody_volume_real_pos {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    0 < volume.real K :=
  ENNReal.toReal_pos (symConvexBody_volume_pos hK).ne' (symConvexBody_volume_ne_top hK)

private lemma symConvexBody_closed {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    IsClosed K :=
  hK.compact.isClosed

private lemma symConvexBody_measurableSet {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    MeasurableSet K :=
  hK.compact.measurableSet

/-- Scaled real-valued Brunn–Minkowski inequality in `Vec d = Fin d → ℝ`. -/
private lemma brunn_minkowski_scaled {d : ℕ} (hd : 0 < d) {A B C : Set (Vec d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hA0 : volume A ≠ 0) (hB0 : volume B ≠ 0)
    (hAt : volume A ≠ ∞) (hBt : volume B ≠ ∞) (hCt : volume C ≠ ∞)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsub : (1 - lam) • A + lam • B ⊆ C) :
    (1 - lam) * (volume.real A) ^ ((1 : ℝ) / d) + lam * (volume.real B) ^ ((1 : ℝ) / d) ≤
      (volume.real C) ^ ((1 : ℝ) / d) := by
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hA' : MeasurableSet ((1 - lam) • A) := hA.const_smul₀ (1 - lam)
  have hB' : MeasurableSet (lam • B) := hB.const_smul₀ lam
  have hvolA' : volume ((1 - lam) • A) = ENNReal.ofReal ((1 - lam) ^ d) * volume A := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos h1lam d)]
  have hvolB' : volume (lam • B) = ENNReal.ofReal (lam ^ d) * volume B := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hlam0 d)]
  have hA'0 : volume ((1 - lam) • A) ≠ 0 := by
    rw [hvolA']
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos h1lam d)).ne' hA0
  have hB'0 : volume (lam • B) ≠ 0 := by
    rw [hvolB']
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hlam0 d)).ne' hB0
  have hA't : volume ((1 - lam) • A) ≠ ∞ := by
    rw [hvolA']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt
  have hB't : volume (lam • B) ≠ ∞ := by
    rw [hvolB']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt
  have hbm := PDE.BrunnMinkowskiProof.brunn_minkowski_subset hd hA' hB' hA'0 hB'0 hA't hB't hC hsub
  have hVA : volume A = ENNReal.ofReal (volume.real A) := (ENNReal.ofReal_toReal hAt).symm
  have hVB : volume B = ENNReal.ofReal (volume.real B) := (ENNReal.ofReal_toReal hBt).symm
  have hVC : volume C = ENNReal.ofReal (volume.real C) := (ENNReal.ofReal_toReal hCt).symm
  have hrA : volume ((1 - lam) • A) ^ ((1 : ℝ) / d) =
      ENNReal.ofReal ((1 - lam) * (volume.real A) ^ ((1 : ℝ) / d)) := by
    rw [hvolA', hVA, ← ENNReal.ofReal_mul (pow_nonneg h1lam.le d),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg h1lam.le d) measureReal_nonneg)
        (by positivity),
      Real.mul_rpow (pow_nonneg h1lam.le d) measureReal_nonneg,
      ← Real.rpow_natCast (1 - lam) d, ← Real.rpow_mul h1lam.le,
      mul_one_div_cancel hdr.ne', Real.rpow_one]
  have hrB : volume (lam • B) ^ ((1 : ℝ) / d) =
      ENNReal.ofReal (lam * (volume.real B) ^ ((1 : ℝ) / d)) := by
    rw [hvolB', hVB, ← ENNReal.ofReal_mul (pow_nonneg hlam0.le d),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg hlam0.le d) measureReal_nonneg)
        (by positivity),
      Real.mul_rpow (pow_nonneg hlam0.le d) measureReal_nonneg,
      ← Real.rpow_natCast lam d, ← Real.rpow_mul hlam0.le,
      mul_one_div_cancel hdr.ne', Real.rpow_one]
  have hrC : volume C ^ ((1 : ℝ) / d) = ENNReal.ofReal ((volume.real C) ^ ((1 : ℝ) / d)) := by
    rw [hVC, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity)]
  rw [hrA, hrB, hrC, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hbm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbm

/-! ### Orthonormal slice coordinates for a unit vector `v ∈ S^{n-1}` -/

private abbrev orthSub {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ

private lemma finrank_orthSub {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Module.finrank ℝ (orthSub v) = n - 1 := by
  have hv_norm : ‖v.1‖ = 1 := by simp
  have hv_ne : v.1 ≠ 0 := by intro h; simp [h] at hv_norm
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n)))) = 1 :=
    finrank_span_singleton hv_ne
  have h2 := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))
  rw [h1, finrank_euclideanSpace_fin] at h2
  change Module.finrank ℝ (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ = n - 1
  omega

private def sliceLinIso {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ (orthSub v)))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) := by
  let W := orthSub v
  let b := stdOrthonormalBasis ℝ W
  let f : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p => p.ofLp.1 • v.1 + (b.repr.symm p.ofLp.2 : EuclideanSpace ℝ (Fin n))
      map_add' := fun p q => by
        simp [add_smul, map_add]
        abel
      map_smul' := fun c p => by
        simp [smul_smul, map_smul, smul_add] }
  have hv_norm : ‖v.1‖ = 1 := by simp
  have horth : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))),
      inner ℝ (s • v.1) (b.repr.symm y : EuclideanSpace ℝ (Fin n)) = 0 := by
    intro s y
    rw [inner_smul_left]
    have hmem : (b.repr.symm y : EuclideanSpace ℝ (Fin n)) ∈ W := (b.repr.symm y).2
    have h0 : inner ℝ v.1 (b.repr.symm y : EuclideanSpace ℝ (Fin n)) = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
    simp [h0]
  have hli : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := f
      norm_map' := fun p => by
        have hsq : ‖f p‖ ^ 2 = ‖p‖ ^ 2 := by
          change ‖p.ofLp.1 • v.1 + (b.repr.symm p.ofLp.2 : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖p‖ ^ 2
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hv_norm, mul_one,
            WithLp.prod_norm_sq_eq_of_L2]
          have hnb : ‖(b.repr.symm p.snd : EuclideanSpace ℝ (Fin n))‖ = ‖p.snd‖ :=
            LinearIsometryEquiv.norm_map b.repr.symm p.snd
          simp [Real.norm_eq_abs, hnb]
        nlinarith [norm_nonneg (f p), norm_nonneg p] }
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ W)))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hv_ne : v.1 ≠ 0 := by intro h; simp [h] at hv_norm
    have hW : Module.finrank ℝ W = n - 1 := finrank_orthSub v
    have hn1 : 1 ≤ n := by
      by_contra h
      push Not at h
      have hn0 : n = 0 := by omega
      subst hn0
      exact hv_ne (Subsingleton.elim _ _)
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ W)))).finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, hW]
    omega
  exact LinearIsometryEquiv.ofSurjective hli
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hli.injective)

private lemma sliceLinIso_apply {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s : ℝ) (y : Fin (Module.finrank ℝ (orthSub v)) → ℝ) :
    (sliceLinIso v (WithLp.toLp 2 (s, WithLp.toLp 2 y))).ofLp =
      s • v.1.ofLp + ∑ j, y j • ((stdOrthonormalBasis ℝ (orthSub v)) j : EuclideanSpace ℝ (Fin n)).ofLp := by
  let W := orthSub v
  let b := stdOrthonormalBasis ℝ W
  change (s • v.1 + (b.repr.symm (WithLp.toLp 2 y) : EuclideanSpace ℝ (Fin n))).ofLp = _
  have hsum : (b.repr.symm (WithLp.toLp 2 y) : EuclideanSpace ℝ (Fin n)) =
      ∑ j, y j • (b j : EuclideanSpace ℝ (Fin n)) := by
    rw [← b.sum_repr_symm (WithLp.toLp 2 y)]
    simp
    rfl
  rw [hsum]
  ext i
  change s * v.1.ofLp i + (∑ j, y j • (b j : EuclideanSpace ℝ (Fin n))).ofLp i = _
  simp [b, W, Finset.sum_apply]

private def sliceMeasEquiv {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (ℝ × (Fin (Module.finrank ℝ (orthSub v)) → ℝ)) ≃ᵐ Vec n :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ (orthSub v)) → ℝ))).trans
    (MeasurableEquiv.toLp 2 _)).trans
    ((sliceLinIso v).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)

private lemma sliceMeasEquiv_apply {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s : ℝ) (y : Fin (Module.finrank ℝ (orthSub v)) → ℝ) :
    sliceMeasEquiv v (s, y) =
      s • v.1.ofLp + ∑ j, y j • ((stdOrthonormalBasis ℝ (orthSub v)) j : EuclideanSpace ℝ (Fin n)).ofLp := by
  exact sliceLinIso_apply v s y

private lemma sliceMeasEquiv_measurePreserving {n : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    MeasurePreserving (sliceMeasEquiv v) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ (orthSub v)) → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp _)
  have h2 : MeasurePreserving
      (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ (orthSub v)))))
      volume volume :=
    WithLp.volume_preserving_toLp _ _
  have h3 : MeasurePreserving (sliceLinIso v).toMeasurableEquiv volume volume :=
    (sliceLinIso v).measurePreserving
  have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  exact (h4.comp h3).comp (h2.comp h1)

private lemma innerVec_eq_inner {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    innerVec x.ofLp y.ofLp = inner ℝ x y := by
  simp [innerVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma innerVec_sliceMeasEquiv {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s : ℝ) (y : Fin (Module.finrank ℝ (orthSub v)) → ℝ) :
    innerVec v.1.ofLp (sliceMeasEquiv v (s, y)) = s := by
  let W := orthSub v
  let b := stdOrthonormalBasis ℝ W
  have hv_norm : ‖v.1‖ = 1 := by simp
  rw [sliceMeasEquiv_apply]
  have h1 : innerVec v.1.ofLp (s • v.1.ofLp + ∑ j, y j • (b j : EuclideanSpace ℝ (Fin n)).ofLp) =
      inner ℝ v.1 (s • v.1 + ∑ j, y j • (b j : EuclideanSpace ℝ (Fin n))) := by
    rw [← innerVec_eq_inner]
    congr 1
    ext i
    change _ = s * v.1.ofLp i + (∑ j, y j • (b j : EuclideanSpace ℝ (Fin n))).ofLp i
    simp [Finset.sum_apply]
  rw [h1, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
    inner_sum]
  have hzero : ∀ j, inner ℝ v.1 (y j • (b j : EuclideanSpace ℝ (Fin n))) = 0 := by
    intro j
    rw [inner_smul_right]
    have hmem : (b j : EuclideanSpace ℝ (Fin n)) ∈ W := (b j).2
    have h0 : inner ℝ v.1 (b j : EuclideanSpace ℝ (Fin n)) = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
    simp [h0]
  simp [hzero]

private lemma sliceMeasEquiv_neg {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s : ℝ) (y : Fin (Module.finrank ℝ (orthSub v)) → ℝ) :
    sliceMeasEquiv v (-s, -y) = -sliceMeasEquiv v (s, y) := by
  simp only [sliceMeasEquiv_apply, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  abel

private lemma sliceMeasEquiv_convex_comb {n : ℕ} (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (a b : ℝ) (s₁ s₂ : ℝ) (y₁ y₂ : Fin (Module.finrank ℝ (orthSub v)) → ℝ) :
    sliceMeasEquiv v (a * s₁ + b * s₂, a • y₁ + b • y₂) =
      a • sliceMeasEquiv v (s₁, y₁) + b • sliceMeasEquiv v (s₂, y₂) := by
  simp only [sliceMeasEquiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
  abel

/-- Slice of `K` at signed height `s` along `v`. -/
private def rawSlice {n : ℕ} (K : Set (Vec n))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ) :
    Set (Fin (Module.finrank ℝ (orthSub v)) → ℝ) :=
  {y | sliceMeasEquiv v (s, y) ∈ K}

private lemma rawSlice_closed {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ) :
    IsClosed (rawSlice K v s) := by
  have hcont : Continuous (fun y => sliceMeasEquiv v (s, y)) := by
    simp only [sliceMeasEquiv_apply]
    fun_prop
  exact (symConvexBody_closed hK).preimage hcont

private lemma rawSlice_measurableSet {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ) :
    MeasurableSet (rawSlice K v s) :=
  (rawSlice_closed hK v s).measurableSet

private lemma rawSlice_bounded {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℝ, rawSlice K v s ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.subset_closedBall (0 : Vec n)
  let R' := max R 1 * Real.sqrt (n : ℝ) + 1
  refine ⟨R', by positivity, fun s y hy => ?_⟩
  have hKmem : sliceMeasEquiv v (s, y) ∈ Metric.closedBall (0 : Vec n) R := hR hy
  rw [Metric.mem_closedBall, dist_zero_right] at hKmem ⊢
  have hnorm_iso : ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ = ‖WithLp.toLp 2 (sliceMeasEquiv v (s, y))‖ :=
    ((sliceLinIso v).norm_map (WithLp.toLp 2 (s, WithLp.toLp 2 y))).symm
  have hy_le : ‖y‖ ≤ ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ := by
    have h1 : ‖y‖ ≤ ‖WithLp.toLp 2 y‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      exact PiLp.norm_apply_le (WithLp.toLp 2 y) j
    have h2 : ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ := by
      have hsq : ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ ^ 2 = ‖s‖ ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (s, WithLp.toLp 2 y))
      nlinarith [norm_nonneg (WithLp.toLp 2 y), norm_nonneg (WithLp.toLp 2 (s, WithLp.toLp 2 y)),
        sq_nonneg ‖s‖]
    exact h1.trans h2
  have hL2_le : ‖WithLp.toLp 2 (sliceMeasEquiv v (s, y))‖ ≤ Real.sqrt (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ := by
    have hsq : ‖WithLp.toLp 2 (sliceMeasEquiv v (s, y))‖ ^ 2 ≤
        (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖sliceMeasEquiv v (s, y) i‖ ^ 2
          ≤ ∑ _i : Fin n, ‖sliceMeasEquiv v (s, y)‖ ^ 2 := by
            gcongr with i
            exact norm_le_pi_norm _ i
        _ = (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ ^ 2 := by simp
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  calc ‖y‖ ≤ Real.sqrt (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ := by
        calc ‖y‖ ≤ ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ := hy_le
          _ = ‖WithLp.toLp 2 (sliceMeasEquiv v (s, y))‖ := hnorm_iso
          _ ≤ Real.sqrt (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ := hL2_le
    _ ≤ Real.sqrt (n : ℝ) * max R 1 := by
        gcongr
        exact hKmem.trans (le_max_left R 1)
    _ ≤ R' := by dsimp [R']; linarith

private lemma rawSlice_volume_ne_top {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ) :
    volume (rawSlice K v s) ≠ ∞ := by
  obtain ⟨R, _, hR⟩ := rawSlice_bounded hK v
  exact (lt_of_le_of_lt (measure_mono (hR s)) measure_closedBall_lt_top).ne

private lemma rawSlice_neg {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ) :
    rawSlice K v (-s) = -(rawSlice K v s) := by
  ext y
  simp only [rawSlice, Set.mem_ofPred_eq, Set.mem_neg]
  have h := sliceMeasEquiv_neg v s (-y)
  rw [neg_neg] at h
  rw [h]
  exact ⟨fun h1 => by simpa using hK.symm _ h1, fun h1 => hK.symm _ h1⟩

private lemma volume_rawSlice_even {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s : ℝ) :
    volume (rawSlice K v (-s)) = volume (rawSlice K v s) := by
  rw [rawSlice_neg hK v s]
  have hneg : -(rawSlice K v s) = (-1 : ℝ) • rawSlice K v s := by
    ext y; simp
  rw [hneg, Measure.addHaar_smul]
  simp

private lemma rawSlice_empty_of_large {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, M < |s| → rawSlice K v s = ∅ := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.subset_closedBall (0 : Vec n)
  refine ⟨max R 1 * Real.sqrt (n : ℝ) + 1, by positivity, fun s hs => ?_⟩
  ext y
  simp only [rawSlice, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hy
  have hKmem : ‖sliceMeasEquiv v (s, y)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
  have hnorm_iso : ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ = ‖WithLp.toLp 2 (sliceMeasEquiv v (s, y))‖ :=
    ((sliceLinIso v).norm_map (WithLp.toLp 2 (s, WithLp.toLp 2 y))).symm
  have hs_le : |s| ≤ ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ := by
    have hsq : ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ ^ 2 = |s| ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (s, WithLp.toLp 2 y))
    nlinarith [abs_nonneg s, norm_nonneg (WithLp.toLp 2 (s, WithLp.toLp 2 y)),
      sq_nonneg ‖WithLp.toLp 2 y‖]
  have hL2_le : ‖WithLp.toLp 2 (sliceMeasEquiv v (s, y))‖ ≤ Real.sqrt (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ := by
    have hsq : ‖WithLp.toLp 2 (sliceMeasEquiv v (s, y))‖ ^ 2 ≤
        (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖sliceMeasEquiv v (s, y) i‖ ^ 2
          ≤ ∑ _i : Fin n, ‖sliceMeasEquiv v (s, y)‖ ^ 2 := by
            gcongr with i
            exact norm_le_pi_norm _ i
        _ = (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ ^ 2 := by simp
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  have hle : |s| ≤ max R 1 * Real.sqrt (n : ℝ) := by
    calc |s| ≤ Real.sqrt (n : ℝ) * ‖sliceMeasEquiv v (s, y)‖ := hs_le.trans (hnorm_iso ▸ hL2_le)
      _ ≤ Real.sqrt (n : ℝ) * max R 1 := by
          gcongr
          exact hKmem.trans (le_max_left R 1)
      _ = max R 1 * Real.sqrt (n : ℝ) := mul_comm _ _
  linarith

private lemma sectionDensity_eq_of_nonneg {n : ℕ} (K : Set (Vec n))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : 0 ≤ t) :
    sectionDensity K v t = (2 * HConst n / volume.real K) * volume.real (rawSlice K v (HConst n * t)) := by
  simp [sectionDensity, ht, rawSlice, sliceMeasEquiv_apply, orthSub]

private lemma sectionDensity_zero_of_large {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, M < t → sectionDensity K v t = 0 := by
  obtain ⟨M, hM, hEmpty⟩ := rawSlice_empty_of_large hK v
  refine ⟨M / HConst n, div_pos hM (HConst_pos n), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (div_pos hM (HConst_pos n)).le.trans ht.le
  rw [sectionDensity_eq_of_nonneg K v ht0]
  have hlt : M < |HConst n * t| := by
    rw [abs_of_nonneg (mul_nonneg (HConst_pos n).le ht0)]
    exact (div_lt_iff₀' (HConst_pos n)).mp ht
  rw [hEmpty (HConst n * t) hlt]
  simp

private lemma centralVal_pos {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < centralVal K v := by
  unfold centralVal
  rw [sectionDensity_eq_of_nonneg K v le_rfl, mul_zero]
  have hcoeff : 0 < 2 * HConst n / volume.real K :=
    div_pos (mul_pos two_pos (HConst_pos n)) (symConvexBody_volume_real_pos hK)
  have h0int : (0 : Vec n) ∈ interior K := symConvexBody_zero_mem_interior hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0int
  have hsub : Metric.ball (0 : Fin (Module.finrank ℝ (orthSub v)) → ℝ)
      (r / (Real.sqrt (Module.finrank ℝ (orthSub v)) + 1)) ⊆ rawSlice K v 0 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hnorm : ‖sliceMeasEquiv v (0, y)‖ < r := by
      have h1 : ‖sliceMeasEquiv v (0, y)‖ ≤ ‖WithLp.toLp 2 (sliceMeasEquiv v (0, y))‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        exact PiLp.norm_apply_le (WithLp.toLp 2 (sliceMeasEquiv v (0, y))) i
      have h2 : ‖WithLp.toLp 2 (sliceMeasEquiv v (0, y))‖ = ‖WithLp.toLp 2 y‖ := by
        have h := (sliceLinIso v).norm_map (WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 y))
        have hsq : ‖WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 y)‖ ^ 2 = 0 + ‖WithLp.toLp 2 y‖ ^ 2 := by
          simp
        have heq : ‖WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 y)‖ = ‖WithLp.toLp 2 y‖ := by
          nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 y)),
            norm_nonneg (WithLp.toLp 2 y), hsq]
        exact h.trans heq
      have h3 : ‖WithLp.toLp 2 y‖ ≤ Real.sqrt (Module.finrank ℝ (orthSub v)) * ‖y‖ := by
        have hsq : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (Module.finrank ℝ (orthSub v) : ℝ) * ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j, ‖y j‖ ^ 2 ≤ ∑ _j : Fin (Module.finrank ℝ (orthSub v)), ‖y‖ ^ 2 := by
                gcongr with j; exact norm_le_pi_norm y j
            _ = (Module.finrank ℝ (orthSub v) : ℝ) * ‖y‖ ^ 2 := by simp
        have hsqrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (norm_nonneg _)] at hsqrt
        exact hsqrt
      have hdpos : 0 < Real.sqrt (Module.finrank ℝ (orthSub v)) + 1 := by positivity
      calc ‖sliceMeasEquiv v (0, y)‖ ≤ Real.sqrt (Module.finrank ℝ (orthSub v)) * ‖y‖ :=
            h1.trans (h2 ▸ h3)
        _ ≤ (Real.sqrt (Module.finrank ℝ (orthSub v)) + 1) * ‖y‖ := by
            nlinarith [norm_nonneg y]
        _ < (Real.sqrt (Module.finrank ℝ (orthSub v)) + 1) *
              (r / (Real.sqrt (Module.finrank ℝ (orthSub v)) + 1)) := by
            exact mul_lt_mul_of_pos_left hy hdpos
        _ = r := mul_div_cancel₀ r hdpos.ne'
    show sliceMeasEquiv v (0, y) ∈ K
    exact interior_subset (hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm))
  have hvol_pos : 0 < volume (rawSlice K v 0) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by positivity)) (measure_mono hsub)
  exact mul_pos hcoeff (ENNReal.toReal_pos hvol_pos.ne' (rawSlice_volume_ne_top hK v 0))

/-- Fubini slice identity: for any bounded measurable `ψ : ℝ → ℝ` on `ℝ`, integrating
`ψ (|v · x| / H_n)` over `x ∈ K` equals `(volume.real K) * ∫ t in Ioi 0, ψ t * f_v(t)`. -/
private lemma integral_indicator_K_abs_innerVec {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bdd : ∀ M : ℝ, 0 < M → ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) M, |ψ t| ≤ C) :
    (volume.real K)⁻¹ * ∫ x in K, ψ (|innerVec v.1.ofLp x| / HConst n) =
      ∫ t in Ioi (0 : ℝ), ψ t * sectionDensity K v t := by
  have hK_meas : MeasurableSet K := symConvexBody_measurableSet hK
  have hHpos : 0 < HConst n := HConst_pos n
  obtain ⟨M, hMpos, hEmpty⟩ := rawSlice_empty_of_large hK v
  obtain ⟨C, hC⟩ := hψ_bdd (M / HConst n) (div_pos hMpos hHpos)
  -- Pull back `∫ x in K, ...` via `sliceMeasEquiv v`
  let F : ℝ × (Fin (Module.finrank ℝ (orthSub v)) → ℝ) → ℝ :=
    fun p => (sliceMeasEquiv v ⁻¹' K).indicator (fun q => ψ (|q.1| / HConst n)) p
  have hpre_meas : MeasurableSet (sliceMeasEquiv v ⁻¹' K) :=
    (sliceMeasEquiv v).measurable hK_meas
  have hF_int : Integrable F volume := by
    have hK_pre_fin : volume (sliceMeasEquiv v ⁻¹' K) < ∞ := by
      rw [(sliceMeasEquiv_measurePreserving v).measure_preimage hK_meas.nullMeasurableSet]
      exact hK.compact.measure_lt_top
    refine Integrable.mono' (integrable_indicator_iff hpre_meas |>.mpr
      (integrableOn_const (C := |C| + 1) hK_pre_fin.ne)) ?_ ?_
    · exact ((hψ_meas.comp ((measurable_fst.abs).div_const (HConst n))).indicator hpre_meas).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ sliceMeasEquiv v ⁻¹' K
      · simp only [F, indicator_of_mem hp, Real.norm_eq_abs]
        have hp_le : |p.1| ≤ M := by
          by_contra hgt
          push Not at hgt
          have hmem : p.2 ∈ rawSlice K v p.1 := hp
          rw [hEmpty p.1 hgt] at hmem
          exact hmem
        have hmem_Icc : |p.1| / HConst n ∈ Icc (0 : ℝ) (M / HConst n) :=
          ⟨div_nonneg (abs_nonneg _) hHpos.le, div_le_div_of_nonneg_right hp_le hHpos.le⟩
        exact (hC _ hmem_Icc).trans (le_trans (le_abs_self C) (by linarith))
      · simp [F, indicator_of_notMem hp]
  have hstep1 : ∫ x in K, ψ (|innerVec v.1.ofLp x| / HConst n) = ∫ p, F p := by
    rw [← integral_indicator hK_meas]
    have hmp := (sliceMeasEquiv_measurePreserving v).integral_comp'
      (g := K.indicator (fun x => ψ (|innerVec v.1.ofLp x| / HConst n)))
    rw [← hmp]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    rcases p with ⟨s, y⟩
    by_cases hp : (s, y) ∈ sliceMeasEquiv v ⁻¹' K
    · have hpK : sliceMeasEquiv v (s, y) ∈ K := hp
      simp only [F, indicator_of_mem hp, indicator_of_mem hpK, innerVec_sliceMeasEquiv]
    · have hpK : sliceMeasEquiv v (s, y) ∉ K := hp
      simp [F, indicator_of_notMem hp, indicator_of_notMem hpK]
  -- Apply Fubini on `ℝ × Vec d`
  have hF_int_prod : Integrable F (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hF_slice : ∀ s : ℝ, (∫ y, F (s, y)) = ψ (|s| / HConst n) * volume.real (rawSlice K v s) := by
    intro s
    have hslice : (fun y => F (s, y)) = (rawSlice K v s).indicator (fun _ => ψ (|s| / HConst n)) := by
      ext y
      by_cases hy : y ∈ rawSlice K v s
      · have hy' : (s, y) ∈ sliceMeasEquiv v ⁻¹' K := hy
        simp [F, indicator_of_mem hy, indicator_of_mem hy']
      · have hy' : (s, y) ∉ sliceMeasEquiv v ⁻¹' K := hy
        simp [F, indicator_of_notMem hy, indicator_of_notMem hy']
    rw [hslice, integral_indicator_const _ (rawSlice_measurableSet hK v s), smul_eq_mul, mul_comm]
  have hstep2 : ∫ p, F p = ∫ s : ℝ, ψ (|s| / HConst n) * volume.real (rawSlice K v s) := by
    rw [Measure.volume_eq_prod, integral_prod _ hF_int_prod]
    exact integral_congr_ae (Eventually.of_forall hF_slice)
  -- Split `ℝ` into `Iio 0` and `Ioi 0` and use evenness
  let g : ℝ → ℝ := fun s => ψ (|s| / HConst n) * volume.real (rawSlice K v s)
  have hg_int : Integrable g volume :=
    hF_int_prod.integral_prod_left.congr (Eventually.of_forall hF_slice)
  have hg_even : ∀ s : ℝ, g (-s) = g s := by
    intro s
    simp only [g, abs_neg, measureReal_def, volume_rawSlice_even hK v s]
  have hstep3 : ∫ s : ℝ, g s = 2 * ∫ s in Ioi (0 : ℝ), g s := by
    have hsplit : (∫ s : ℝ, g s) = (∫ s in Iic (0 : ℝ), g s) + ∫ s in Ioi (0 : ℝ), g s := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hIic : (∫ s in Iic (0 : ℝ), g s) = ∫ s in Ioi (0 : ℝ), g s := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
      have hneg_mp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
        ext x; simp
      rw [← hpre]
      have h1 : (∫ s in Neg.neg ⁻¹' Ioi (0 : ℝ), g s) =
          ∫ s in Neg.neg ⁻¹' Ioi (0 : ℝ), g (-s) :=
        setIntegral_congr_fun (measurableSet_Ioi.preimage measurable_neg) fun s _ => (hg_even s).symm
      rw [h1]
      exact hneg_mp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioi 0)
    rw [hsplit, hIic, two_mul]
  -- Change variable `s = H_n * t` on `Ioi 0`
  have hstep4 : ∫ s in Ioi (0 : ℝ), g s =
      HConst n * ∫ t in Ioi (0 : ℝ), ψ t * volume.real (rawSlice K v (HConst n * t)) := by
    have hsub := integral_comp_mul_left_Ioi g (0 : ℝ) hHpos
    simp only [mul_zero, smul_eq_mul] at hsub
    have h1 : ∫ t in Ioi (0 : ℝ), g (HConst n * t) =
        ∫ t in Ioi (0 : ℝ), ψ t * volume.real (rawSlice K v (HConst n * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [g, abs_of_pos (mul_pos hHpos ht), mul_div_cancel_left₀ t hHpos.ne']
    rw [h1] at hsub
    have h2 := congrArg (fun z => HConst n * z) hsub
    simp only [← mul_assoc, mul_inv_cancel₀ hHpos.ne', one_mul] at h2
    exact h2.symm
  rw [hstep1, hstep2]
  change (volume.real K)⁻¹ * ∫ s : ℝ, g s = _
  rw [hstep3, hstep4, ← mul_assoc, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [sectionDensity_eq_of_nonneg K v (le_of_lt ht)]
  ring

private lemma sectionDensity_integrable_real {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Integrable (sectionDensity K v) volume := by
  have hHpos : 0 < HConst n := HConst_pos n
  have hK_meas : MeasurableSet K := symConvexBody_measurableSet hK
  have hpre_meas : MeasurableSet (sliceMeasEquiv v ⁻¹' K) :=
    (sliceMeasEquiv v).measurable hK_meas
  have hK_pre_fin : volume (sliceMeasEquiv v ⁻¹' K) < ∞ := by
    rw [(sliceMeasEquiv_measurePreserving v).measure_preimage hK_meas.nullMeasurableSet]
    exact hK.compact.measure_lt_top
  have hF_int : Integrable ((sliceMeasEquiv v ⁻¹' K).indicator (fun _ => (1 : ℝ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hpre_meas).mpr (integrableOn_const hK_pre_fin.ne)
  have hvol_int : Integrable (fun s : ℝ => volume.real (rawSlice K v s)) volume := by
    refine hF_int.integral_prod_left.congr (Eventually.of_forall fun s => ?_)
    dsimp only
    have hslice : (fun y => (sliceMeasEquiv v ⁻¹' K).indicator (fun _ => (1 : ℝ)) (s, y)) =
        (rawSlice K v s).indicator (fun _ => (1 : ℝ)) := by
      ext y
      by_cases hy : y ∈ rawSlice K v s
      · have hy' : (s, y) ∈ sliceMeasEquiv v ⁻¹' K := hy
        simp [indicator_of_mem hy, indicator_of_mem hy']
      · have hy' : (s, y) ∉ sliceMeasEquiv v ⁻¹' K := hy
        simp [indicator_of_notMem hy, indicator_of_notMem hy']
    rw [hslice, integral_indicator_const _ (rawSlice_measurableSet hK v s), smul_eq_mul, mul_one]
  have hscaled : Integrable (fun t : ℝ => (2 * HConst n / volume.real K) *
      volume.real (rawSlice K v (HConst n * t))) volume :=
    (hvol_int.comp_mul_left' hHpos.ne').const_mul (2 * HConst n / volume.real K)
  have heq : sectionDensity K v = (Ici (0 : ℝ)).indicator (fun t =>
      (2 * HConst n / volume.real K) * volume.real (rawSlice K v (HConst n * t))) := by
    ext t
    by_cases ht : 0 ≤ t
    · rw [sectionDensity_eq_of_nonneg K v ht, indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht)]
    · simp [sectionDensity, ht]
  rw [heq]
  exact hscaled.indicator measurableSet_Ici

private lemma sectionDensity_integrableOn_Ioi {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IntegrableOn (sectionDensity K v) (Ioi (0 : ℝ)) volume :=
  (sectionDensity_integrable_real hK v).integrableOn

private lemma sectionDensity_pow_integrableOn_Ioi {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (k : ℕ) :
    IntegrableOn (fun t => t ^ k * sectionDensity K v t) (Ioi (0 : ℝ)) volume := by
  obtain ⟨M, hM, hzero⟩ := sectionDensity_zero_of_large hK v
  have hint := sectionDensity_integrableOn_Ioi hK v
  refine (hint.const_mul (M ^ k)).mono'
    (((continuous_pow k).aestronglyMeasurable).mul hint.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnn : 0 ≤ sectionDensity K v t := by
    rw [sectionDensity_eq_of_nonneg K v (le_of_lt ht)]
    exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (HConst_pos n).le)
      (symConvexBody_volume_real_pos hK).le) measureReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt ht) k) hnn)]
  by_cases hle : t ≤ M
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt ht) hle k) hnn
  · push Not at hle
    rw [hzero t hle, mul_zero, mul_zero]

private lemma integral_sectionDensity_Ioi {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∫ t in Ioi (0 : ℝ), sectionDensity K v t) = 1 := by
  have h := integral_indicator_K_abs_innerVec hK v (ψ := fun _ => (1 : ℝ))
    measurable_const (fun _ _ => ⟨1, fun _ _ => by norm_num⟩)
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [← h, inv_mul_cancel₀ (symConvexBody_volume_real_pos hK).ne']

private lemma integral_sq_mul_sectionDensity_Ioi {n : ℕ} {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∫ t in Ioi (0 : ℝ), t ^ 2 * sectionDensity K v t) = (HConst n) ^ (-2 : ℤ) := by
  have h := integral_indicator_K_abs_innerVec hK.body v (ψ := fun t => t ^ 2)
    (continuous_pow 2).measurable (fun M hM => ⟨M ^ 2, fun t ht => by
      rw [abs_of_nonneg (sq_nonneg t)]
      exact pow_le_pow_left₀ ht.1 ht.2 2⟩)
  rw [← h]
  have hK_meas : MeasurableSet K := symConvexBody_measurableSet hK.body
  have hHpos : 0 < HConst n := HConst_pos n
  -- Rewrite LHS as `(H_n)^(-2) * ∫ x, (v · x)^2 * unifDensity K x`
  have hstep1 : (volume.real K)⁻¹ * ∫ x in K, (|innerVec v.1.ofLp x| / HConst n) ^ 2 =
      (HConst n) ^ (-2 : ℤ) * ∫ x, (innerVec v.1.ofLp x) ^ 2 * unifDensity K x := by
    rw [← integral_const_mul, ← integral_indicator hK_meas, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, unifDensity, div_pow, sq_abs, zpow_neg, zpow_two]
      ring
    · simp [indicator_of_notMem hx, unifDensity]
  rw [hstep1]
  -- Compute `∫ x, (v · x)^2 * unifDensity K x = 1` from `hK.cov_one` and `hK.mean_zero`
  have hint_ij : ∀ i j : Fin n, Integrable (fun x : Vec n => x i * x j * unifDensity K x) volume := by
    intro i j
    have hcont : Continuous (fun x : Vec n => x i * x j * (volume.real K)⁻¹) := by fun_prop
    have heq : (fun x : Vec n => x i * x j * unifDensity K x) =
        K.indicator (fun x => x i * x j * (volume.real K)⁻¹) := by
      ext x; by_cases hx : x ∈ K <;> simp [unifDensity, hx]
    rw [heq]
    exact (integrable_indicator_iff hK_meas).mpr (hcont.continuousOn.integrableOn_compact hK.body.compact)
  have hcov_ij : ∀ i j : Fin n,
      (∫ x : Vec n, x i * x j * unifDensity K x) = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hK.cov_one i) j
    simp only [Entropy.Affine.cov, Matrix.of_apply, hK.mean_zero, sub_zero, Matrix.one_apply] at h
    exact h
  have hsq_exp : (fun x : Vec n => (innerVec v.1.ofLp x) ^ 2 * unifDensity K x) =
      fun x => ∑ i : Fin n, ∑ j : Fin n, (v.1.ofLp i * v.1.ofLp j) * (x i * x j * unifDensity K x) := by
    ext x
    simp only [innerVec, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsq_exp, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint_ij i j).const_mul _))]
  have hinner : ∀ i : Fin n,
      (∫ x, ∑ j : Fin n, (v.1.ofLp i * v.1.ofLp j) * (x i * x j * unifDensity K x)) =
        (v.1.ofLp i) ^ 2 := by
    intro i
    rw [integral_finsetSum _ (fun j _ => (hint_ij i j).const_mul _)]
    simp_rw [integral_const_mul, hcov_ij]
    simp [sq]
  simp_rw [hinner]
  have hnorm : ∑ i : Fin n, (v.1.ofLp i) ^ 2 = 1 := by
    have hv : ‖v.1‖ = 1 := by simp
    have hsq := EuclideanSpace.norm_sq_eq v.1
    rw [hv, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  rw [hnorm, mul_one]

/-! ### Concavity, monotonicity, and continuity of `sectionDensity` -/

theorem sectionDensity_nonneg {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ) :
    0 ≤ sectionDensity K v t := by
  unfold sectionDensity
  split_ifs with ht
  · exact mul_nonneg
      (div_nonneg (mul_nonneg zero_le_two (HConst_pos n).le)
        (symConvexBody_volume_real_pos hK.body).le)
      measureReal_nonneg
  · exact le_rfl

private lemma sectionDensity_rpow_concave_step {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : SymConvexBody K) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {s₁ s₂ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (h1 : 0 < volume.real (rawSlice K v s₁)) (h2 : 0 < volume.real (rawSlice K v s₂)) :
    (1 - lam) * (volume.real (rawSlice K v s₁)) ^ ((1 : ℝ) / ((n : ℝ) - 1)) +
      lam * (volume.real (rawSlice K v s₂)) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤
      (volume.real (rawSlice K v ((1 - lam) * s₁ + lam * s₂))) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
  have hd_eq : Module.finrank ℝ (orthSub v) = n - 1 := finrank_orthSub v
  have hd_pos : 0 < Module.finrank ℝ (orthSub v) := by omega
  have hA0 : volume (rawSlice K v s₁) ≠ 0 := by
    intro h0; simp [measureReal_def, h0] at h1
  have hB0 : volume (rawSlice K v s₂) ≠ 0 := by
    intro h0; simp [measureReal_def, h0] at h2
  have hsub : (1 - lam) • rawSlice K v s₁ + lam • rawSlice K v s₂ ⊆
      rawSlice K v ((1 - lam) * s₁ + lam * s₂) := by
    rintro z ⟨a, ⟨y₁, hy₁, rfl⟩, b, ⟨y₂, hy₂, rfl⟩, rfl⟩
    show sliceMeasEquiv v ((1 - lam) * s₁ + lam * s₂, (1 - lam) • y₁ + lam • y₂) ∈ K
    rw [sliceMeasEquiv_convex_comb]
    exact hK.convex hy₁ hy₂ (sub_pos.mpr hlam1).le hlam0.le (sub_add_cancel 1 lam)
  have hbm := brunn_minkowski_scaled hd_pos
    (rawSlice_measurableSet hK v s₁) (rawSlice_measurableSet hK v s₂)
    (rawSlice_measurableSet hK v _) hA0 hB0
    (rawSlice_volume_ne_top hK v s₁) (rawSlice_volume_ne_top hK v s₂)
    (rawSlice_volume_ne_top hK v _) hlam0 hlam1 hsub
  have hcast : (Module.finrank ℝ (orthSub v) : ℝ) = (n : ℝ) - 1 := by
    rw [hd_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rwa [hcast] at hbm

private lemma sectionDensity_antitoneOn {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : SymConvexBody K) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    AntitoneOn (sectionDensity K v) (Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [sectionDensity_eq_of_nonneg K v ht₁, sectionDensity_eq_of_nonneg K v ht₂]
  have hcoeff : 0 ≤ 2 * HConst n / volume.real K :=
    div_nonneg (mul_nonneg zero_le_two (HConst_pos n).le) (symConvexBody_volume_real_pos hK).le
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  by_cases hlt : t₁ = t₂
  · rw [hlt]
  have ht12 : t₁ < t₂ := lt_of_le_of_ne hle hlt
  have ht2_pos : 0 < t₂ := lt_of_le_of_lt ht₁ ht12
  by_cases hv2 : volume.real (rawSlice K v (HConst n * t₂)) = 0
  · rw [hv2]; exact measureReal_nonneg
  have hv2_pos : 0 < volume.real (rawSlice K v (HConst n * t₂)) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hv2)
  have hvneg_pos : 0 < volume.real (rawSlice K v (-(HConst n * t₂))) := by
    rwa [measureReal_def, volume_rawSlice_even hK v, ← measureReal_def]
  let lam := (t₁ + t₂) / (2 * t₂)
  have ht₁0 : 0 ≤ t₁ := ht₁
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hcomb : (1 - lam) * (-(HConst n * t₂)) + lam * (HConst n * t₂) = HConst n * t₁ := by
    dsimp [lam]
    field_simp
    ring
  have hbm := sectionDensity_rpow_concave_step hn hK v hlam0 hlam1 hvneg_pos hv2_pos
  rw [hcomb] at hbm
  have heven : volume.real (rawSlice K v (-(HConst n * t₂))) =
      volume.real (rawSlice K v (HConst n * t₂)) := by
    simp only [measureReal_def, volume_rawSlice_even hK v]
  rw [heven] at hbm
  have hbm' : (volume.real (rawSlice K v (HConst n * t₂))) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤
      (volume.real (rawSlice K v (HConst n * t₁))) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
    linarith
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) - 1) := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    positivity
  exact (Real.rpow_le_rpow_iff measureReal_nonneg measureReal_nonneg hexp_pos).mp hbm'

theorem sectionDensity_le_central {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : 0 ≤ t) :
    sectionDensity K v t ≤ centralVal K v :=
  sectionDensity_antitoneOn hn hK.body v le_rfl ht ht

private lemma sectionDensity_rpow_concaveOn {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : SymConvexBody K) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {t : ℝ} (ht0 : 0 ≤ t) (hft : 0 < sectionDensity K v t) :
    ConcaveOn ℝ (Icc (0 : ℝ) t)
      (fun x => (sectionDensity K v x) ^ ((1 : ℝ) / ((n : ℝ) - 1))) := by
  refine ⟨convex_Icc 0 t, fun x hx y hy a b ha hb hab => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp at hab; subst hab; simp
  by_cases hb0 : b = 0
  · subst hb0; simp at hab; subst hab; simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hb_lt : b < 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hfx_pos : 0 < sectionDensity K v x :=
    lt_of_lt_of_le hft (sectionDensity_antitoneOn hn hK v hx.1 ht0 hx.2)
  have hfy_pos : 0 < sectionDensity K v y :=
    lt_of_lt_of_le hft (sectionDensity_antitoneOn hn hK v hy.1 ht0 hy.2)
  have hcoeff_pos : 0 < 2 * HConst n / volume.real K :=
    div_pos (mul_pos two_pos (HConst_pos n)) (symConvexBody_volume_real_pos hK)
  have hvx_pos : 0 < volume.real (rawSlice K v (HConst n * x)) := by
    rw [sectionDensity_eq_of_nonneg K v hx.1] at hfx_pos
    exact pos_of_mul_pos_right hfx_pos hcoeff_pos.le
  have hvy_pos : 0 < volume.real (rawSlice K v (HConst n * y)) := by
    rw [sectionDensity_eq_of_nonneg K v hy.1] at hfy_pos
    exact pos_of_mul_pos_right hfy_pos hcoeff_pos.le
  have hbm := sectionDensity_rpow_concave_step hn hK v hb_pos hb_lt hvx_pos hvy_pos
  have hcomb : (1 - b) * (HConst n * x) + b * (HConst n * y) = HConst n * ((1 - b) * x + b * y) := by
    ring
  rw [hcomb] at hbm
  have hxy_nonneg : 0 ≤ (1 - b) * x + b * y := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  simp only [smul_eq_mul]
  rw [sectionDensity_eq_of_nonneg K v hx.1, sectionDensity_eq_of_nonneg K v hy.1,
    sectionDensity_eq_of_nonneg K v hxy_nonneg,
    Real.mul_rpow hcoeff_pos.le measureReal_nonneg,
    Real.mul_rpow hcoeff_pos.le measureReal_nonneg,
    Real.mul_rpow hcoeff_pos.le measureReal_nonneg]
  have hc_rpow : 0 ≤ (2 * HConst n / volume.real K) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by positivity
  calc (1 - b) * ((2 * HConst n / volume.real K) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
          (volume.real (rawSlice K v (HConst n * x))) ^ ((1 : ℝ) / ((n : ℝ) - 1))) +
        b * ((2 * HConst n / volume.real K) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
          (volume.real (rawSlice K v (HConst n * y))) ^ ((1 : ℝ) / ((n : ℝ) - 1)))
      = (2 * HConst n / volume.real K) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
          ((1 - b) * (volume.real (rawSlice K v (HConst n * x))) ^ ((1 : ℝ) / ((n : ℝ) - 1)) +
            b * (volume.real (rawSlice K v (HConst n * y))) ^ ((1 : ℝ) / ((n : ℝ) - 1))) := by ring
    _ ≤ (2 * HConst n / volume.real K) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
          (volume.real (rawSlice K v (HConst n * ((1 - b) * x + b * y)))) ^
            ((1 : ℝ) / ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left hbm hc_rpow

/-- Left-continuity of `sectionDensity K v` at every `t > 0`. -/
private lemma sectionDensity_tendsto_nhdsWithin_Iio {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : SymConvexBody K) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (sectionDensity K v) (𝓝[<] t) (𝓝 (sectionDensity K v t)) := by
  -- Use decreasing tail unions `A_k = ⋃ m ≥ k, rawSlice K v (H_n * s_m)` for `s_m ↑ t`
  let s : ℕ → ℝ := fun k => t * (1 - 1 / ((k : ℝ) + 2))
  have hs_pos : ∀ k, 0 < s k := fun k => by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk]; linarith
    exact mul_pos ht (sub_pos.mpr h1)
  have hs_lt : ∀ k, s k < t := fun k => by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [div_pos one_pos hk]
    nlinarith
  have hs_tendsto : Tendsto s atTop (𝓝 t) := by
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [s] using (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  let A : ℕ → Set (Fin (Module.finrank ℝ (orthSub v)) → ℝ) :=
    fun k => ⋃ m ≥ k, rawSlice K v (HConst n * s m)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => rawSlice_measurableSet hK v _
  have hA_anti : Antitone A := fun k₁ k₂ hle => by
    intro y hy
    simp only [A, mem_iUnion] at hy ⊢
    obtain ⟨m, hm, hmy⟩ := hy
    exact ⟨m, le_trans hle hm, hmy⟩
  obtain ⟨R, _, hR⟩ := rawSlice_bounded hK v
  have hA_fin : volume (A 0) ≠ ∞ := by
    have hsub : A 0 ⊆ Metric.closedBall 0 R := by
      intro y hy
      simp only [A, mem_iUnion] at hy
      obtain ⟨m, _, hmy⟩ := hy
      exact hR _ hmy
    exact (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne
  have hInter_sub : (⋂ k, A k) ⊆ rawSlice K v (HConst n * t) := by
    intro y hy
    simp only [mem_iInter, A, mem_iUnion] at hy
    choose m hm_ge hm_mem using hy
    have hm_atTop : Tendsto m atTop atTop :=
      tendsto_atTop_mono hm_ge tendsto_id
    have hsm : Tendsto (fun k => s (m k)) atTop (𝓝 t) := hs_tendsto.comp hm_atTop
    have hmap : Tendsto (fun k => sliceMeasEquiv v (HConst n * s (m k), y)) atTop
        (𝓝 (sliceMeasEquiv v (HConst n * t, y))) := by
      have hcont : Continuous (fun r : ℝ => sliceMeasEquiv v (HConst n * r, y)) := by
        simp only [sliceMeasEquiv_apply]; fun_prop
      exact hcont.continuousAt.tendsto.comp hsm
    exact (symConvexBody_closed hK).mem_of_tendsto hmap (Eventually.of_forall hm_mem)
  have htend_meas : Tendsto (fun k => volume (A k)) atTop (𝓝 (volume (⋂ k, A k))) :=
    tendsto_measure_iInter_atTop (fun k => (hA_meas k).nullMeasurableSet) hA_anti ⟨0, hA_fin⟩
  have hInter_ne_top : volume (⋂ k, A k) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (iInter_subset A 0)) hA_fin.lt_top).ne
  have htend_real : Tendsto (fun k => volume.real (A k)) atTop (𝓝 (volume.real (⋂ k, A k))) :=
    (ENNReal.continuousAt_toReal hInter_ne_top).tendsto.comp htend_meas
  have hle_inter : volume.real (⋂ k, A k) ≤ volume.real (rawSlice K v (HConst n * t)) :=
    measureReal_mono hInter_sub (rawSlice_volume_ne_top hK v _)
  -- Now prove `Tendsto (sectionDensity K v) (𝓝[<] t) (𝓝 (sectionDensity K v t))` via `ε-δ`
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcoeff_pos : 0 < 2 * HConst n / volume.real K :=
    div_pos (mul_pos two_pos (HConst_pos n)) (symConvexBody_volume_real_pos hK)
  have hε' : 0 < ε / (2 * HConst n / volume.real K) := div_pos hε hcoeff_pos
  have hev : ∀ᶠ k in atTop, volume.real (A k) < volume.real (⋂ j, A j) + ε / (2 * HConst n / volume.real K) :=
    htend_real.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨t - s k, sub_pos.mpr (hs_lt k), fun x hx_lt hx_dist => ?_⟩
  have hsk_lt_x : s k < x := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)] at hx_dist
    linarith
  have hx_pos : 0 ≤ x := (hs_pos k).le.trans hsk_lt_x.le
  have hge : sectionDensity K v t ≤ sectionDensity K v x :=
    sectionDensity_antitoneOn hn hK v hx_pos ht.le hx_lt.le
  have hle_sk : sectionDensity K v x ≤ sectionDensity K v (s k) :=
    sectionDensity_antitoneOn hn hK v (hs_pos k).le hx_pos hsk_lt_x.le
  have hsk_lt_eps : sectionDensity K v (s k) < sectionDensity K v t + ε := by
    rw [sectionDensity_eq_of_nonneg K v (hs_pos k).le, sectionDensity_eq_of_nonneg K v ht.le]
    have hsub_Ak : rawSlice K v (HConst n * s k) ⊆ A k :=
      subset_iUnion_of_subset k (subset_iUnion_of_subset le_rfl Subset.rfl)
    have hvol_le : volume.real (rawSlice K v (HConst n * s k)) ≤ volume.real (A k) :=
      measureReal_mono hsub_Ak ((lt_of_le_of_lt (measure_mono (hA_anti (Nat.zero_le k)))
        hA_fin.lt_top).ne)
    have hvol_lt : volume.real (rawSlice K v (HConst n * s k)) <
        volume.real (rawSlice K v (HConst n * t)) + ε / (2 * HConst n / volume.real K) :=
      lt_of_le_of_lt hvol_le (lt_of_lt_of_le hk (by linarith))
    have hmul := mul_lt_mul_of_pos_left hvol_lt hcoeff_pos
    rw [mul_add, mul_div_cancel₀ ε hcoeff_pos.ne'] at hmul
    exact hmul
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- Right-continuity of `sectionDensity K v` at `0`. -/
private lemma sectionDensity_tendsto_nhdsWithin_Ici_zero {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : SymConvexBody K) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (sectionDensity K v) (𝓝[≥] (0 : ℝ)) (𝓝 (centralVal K v)) := by
  have h0int : (0 : Vec n) ∈ interior K := symConvexBody_zero_mem_interior hK
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0int
  have hv_norm_pi : ‖v.1.ofLp‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    calc ‖v.1.ofLp i‖ ≤ ‖v.1‖ := PiLp.norm_apply_le v.1 i
      _ = 1 := by simp
  have hscale_sub : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℝ, 0 ≤ t → t < ε * r / HConst n →
      (1 - ε) • rawSlice K v 0 ⊆ rawSlice K v (HConst n * t) := by
    intro ε hε0 hε1 t ht0 htr
    rintro z ⟨y, hy, rfl⟩
    show sliceMeasEquiv v (HConst n * t, (1 - ε) • y) ∈ K
    have hcomb : sliceMeasEquiv v (HConst n * t, (1 - ε) • y) =
        (1 - ε) • sliceMeasEquiv v (0, y) + ε • ((HConst n * t / ε) • v.1.ofLp) := by
      have h1 : (HConst n * t / ε) • v.1.ofLp = sliceMeasEquiv v (HConst n * t / ε, 0) := by
        simp [sliceMeasEquiv_apply]
      rw [h1, ← sliceMeasEquiv_convex_comb]
      congr 1
      ext
      · simp; field_simp
      · simp
    rw [hcomb]
    have hv_mem : (HConst n * t / ε) • v.1.ofLp ∈ K := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg (HConst_pos n).le ht0) hε0.le)]
      have h1 : HConst n * t / ε < r := by
        rw [div_lt_iff₀ hε0]
        have := (lt_div_iff₀ (HConst_pos n)).mp htr
        linarith
      calc (HConst n * t / ε) * ‖v.1.ofLp‖ ≤ (HConst n * t / ε) * 1 :=
            mul_le_mul_of_nonneg_left hv_norm_pi (div_nonneg (mul_nonneg (HConst_pos n).le ht0) hε0.le)
        _ < r := by linarith
    exact hK.convex hy hv_mem (sub_pos.mpr hε1).le hε0.le (sub_add_cancel 1 ε)
  have hCpos : 0 < centralVal K v := centralVal_pos hK v
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hd_eq : Module.finrank ℝ (orthSub v) = n - 1 := finrank_orthSub v
  -- Choose `ε ∈ (0, 1)` so `(1 - (1 - ε)^d) * centralVal K v < δ`
  have hlim : Tendsto (fun ε : ℝ => (1 - (1 - ε) ^ Module.finrank ℝ (orthSub v)) * centralVal K v)
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => (1 - (1 - ε) ^ Module.finrank ℝ (orthSub v)) * centralVal K v) := by
      fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim δ hδ)
  let ε := min (η / 2) (1 / 2 : ℝ)
  have hε0 : 0 < ε := lt_min (half_pos hη_pos) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_bound : (1 - (1 - ε) ^ Module.finrank ℝ (orthSub v)) * centralVal K v < δ := by
    have hdist : dist ε 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
    have h := hη hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (sub_pos.mpr hε1).le (by linarith))) hCpos.le
  refine ⟨ε * r / HConst n, div_pos (mul_pos hε0 hr_pos) (HConst_pos n), fun t ht_mem ht_dist => ?_⟩
  have ht0 : 0 ≤ t := ht_mem
  have ht_lt : t < ε * r / HConst n := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at ht_dist
    exact ht_dist
  have hle : sectionDensity K v t ≤ centralVal K v :=
    sectionDensity_antitoneOn hn hK v le_rfl ht0 ht0
  have hge : (1 - ε) ^ Module.finrank ℝ (orthSub v) * centralVal K v ≤ sectionDensity K v t := by
    unfold centralVal
    rw [sectionDensity_eq_of_nonneg K v ht0, sectionDensity_eq_of_nonneg K v le_rfl, mul_zero]
    have hvol := measureReal_mono (hscale_sub ε hε0 hε1 t ht0 ht_lt)
      (rawSlice_volume_ne_top hK v (HConst n * t))
    have hsmul : volume.real ((1 - ε) • rawSlice K v 0) =
        (1 - ε) ^ Module.finrank ℝ (orthSub v) * volume.real (rawSlice K v 0) := by
      rw [measureReal_def, Measure.addHaar_smul, Module.finrank_fin_fun,
        abs_of_pos (pow_pos (sub_pos.mpr hε1) _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (sub_pos.mpr hε1).le _), ← measureReal_def]
    rw [hsmul] at hvol
    have hcoeff : 0 ≤ 2 * HConst n / volume.real K :=
      div_nonneg (mul_nonneg zero_le_two (HConst_pos n).le) (symConvexBody_volume_real_pos hK).le
    have hmul := mul_le_mul_of_nonneg_left hvol hcoeff
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-! ### Proof of `centralVal_bounds` (equation (4.2), first half) -/

private lemma tail_eq_cap_vol {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioi t, sectionDensity K v s) =
      (2 / volume.real K) * volume.real {x ∈ K | HConst n * t ≤ innerVec v.1.ofLp x} := by
  have hK_meas : MeasurableSet K := symConvexBody_measurableSet hK
  have hHpos : 0 < HConst n := HConst_pos n
  let Cap : Set (Vec n) := {x ∈ K | HConst n * t ≤ innerVec v.1.ofLp x}
  have hinner_meas : Measurable (fun x : Vec n => innerVec v.1.ofLp x) := by
    unfold innerVec; fun_prop
  have hCap_meas : MeasurableSet Cap :=
    hK_meas.inter (measurableSet_le measurable_const hinner_meas)
  have hpre_meas : MeasurableSet (sliceMeasEquiv v ⁻¹' Cap) :=
    (sliceMeasEquiv v).measurable hCap_meas
  have hCap_pre_fin : volume (sliceMeasEquiv v ⁻¹' Cap) < ∞ := by
    rw [(sliceMeasEquiv_measurePreserving v).measure_preimage hCap_meas.nullMeasurableSet]
    exact lt_of_le_of_lt (measure_mono (fun _ hx => hx.1)) hK.compact.measure_lt_top
  have hF_int : Integrable ((sliceMeasEquiv v ⁻¹' Cap).indicator (fun _ => (1 : ℝ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hpre_meas).mpr (integrableOn_const hCap_pre_fin.ne)
  have hvol_eq : volume.real Cap = ∫ s in Ici (HConst n * t), volume.real (rawSlice K v s) := by
    have h1 : volume.real Cap = ∫ x, Cap.indicator (fun _ => (1 : ℝ)) x := by
      rw [integral_indicator_const _ hCap_meas, smul_eq_mul, mul_one]
    rw [h1, ← (sliceMeasEquiv_measurePreserving v).integral_comp']
    have hcomp : (fun p => Cap.indicator (fun _ => (1 : ℝ)) (sliceMeasEquiv v p)) =
        (sliceMeasEquiv v ⁻¹' Cap).indicator (fun _ => (1 : ℝ)) := by
      ext p; by_cases hp : sliceMeasEquiv v p ∈ Cap
      · simp [indicator_of_mem hp, indicator_of_mem (show p ∈ sliceMeasEquiv v ⁻¹' Cap from hp)]
      · simp [indicator_of_notMem hp, indicator_of_notMem (show p ∉ sliceMeasEquiv v ⁻¹' Cap from hp)]
    rw [hcomp, Measure.volume_eq_prod, integral_prod _ hF_int]
    have hinner_int : ∀ s : ℝ,
        (∫ y, (sliceMeasEquiv v ⁻¹' Cap).indicator (fun _ => (1 : ℝ)) (s, y)) =
          (Ici (HConst n * t)).indicator (fun r => volume.real (rawSlice K v r)) s := by
      intro s
      by_cases hs : HConst n * t ≤ s
      · have hslice : (fun y => (sliceMeasEquiv v ⁻¹' Cap).indicator (fun _ => (1 : ℝ)) (s, y)) =
            (rawSlice K v s).indicator (fun _ => (1 : ℝ)) := by
          ext y
          by_cases hy : y ∈ rawSlice K v s
          · have hy' : (s, y) ∈ sliceMeasEquiv v ⁻¹' Cap := ⟨hy, by rw [innerVec_sliceMeasEquiv]; exact hs⟩
            simp [indicator_of_mem hy, indicator_of_mem hy']
          · have hy' : (s, y) ∉ sliceMeasEquiv v ⁻¹' Cap := fun h => hy h.1
            simp [indicator_of_notMem hy, indicator_of_notMem hy']
        rw [hslice, integral_indicator_const _ (rawSlice_measurableSet hK v s), smul_eq_mul, mul_one,
          indicator_of_mem (show s ∈ Ici (HConst n * t) from hs)]
      · have hslice : (fun y => (sliceMeasEquiv v ⁻¹' Cap).indicator (fun _ => (1 : ℝ)) (s, y)) = fun _ => 0 := by
          ext y
          have hy' : (s, y) ∉ sliceMeasEquiv v ⁻¹' Cap := fun h => hs (by simpa [innerVec_sliceMeasEquiv] using h.2)
          simp [indicator_of_notMem hy']
        rw [hslice, integral_zero, indicator_of_notMem (show s ∉ Ici (HConst n * t) from hs)]
    simp_rw [hinner_int]
    rw [integral_indicator measurableSet_Ici]
  rw [hvol_eq, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  -- Change variable `s = H_n * u` on `Ioi t`
  have hsub := integral_comp_mul_left_Ioi (fun s => volume.real (rawSlice K v s)) t hHpos
  simp only [smul_eq_mul] at hsub
  have h2 := congrArg (fun z => HConst n * z) hsub
  simp only [← mul_assoc, mul_inv_cancel₀ hHpos.ne', one_mul] at h2
  rw [← h2, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [sectionDensity_eq_of_nonneg K v (ht.trans (le_of_lt hs))]
  ring

private lemma integral_two_mul_tail {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∫ t in Ioi (0 : ℝ), 2 * t * (∫ s in Ioi t, sectionDensity K v s)) =
      ∫ s in Ioi (0 : ℝ), s ^ 2 * sectionDensity K v s := by
  let f := sectionDensity K v
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume := sectionDensity_integrableOn_Ioi hK v
  have hsq_int : IntegrableOn (fun s => s ^ 2 * f s) (Ioi (0 : ℝ)) volume :=
    sectionDensity_pow_integrableOn_Ioi hK v 2
  have hf_nn : ∀ s, 0 ≤ f s := fun s => by
    unfold f sectionDensity
    split_ifs
    · exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (HConst_pos n).le)
        (symConvexBody_volume_real_pos hK).le) measureReal_nonneg
    · exact le_rfl
  -- Use Fubini on `Ioi 0 × Ioi 0` with `F(t, s) = 1_{t < s} * 2 * t * f s`
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let G : ℝ × ℝ → ℝ := S.indicator (fun p => 2 * p.1 * f p.2)
  have hG_meas : AEStronglyMeasurable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := hf_int.aestronglyMeasurable
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => 2 * p.1 * f p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      ((measurable_const.mul measurable_fst).aestronglyMeasurable).mul (hf_meas.comp_snd)
    exact h1.indicator hS_meas
  have hG_int : Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hG_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hslice : (fun t => G (t, s)) = (Iio s).indicator (fun t => 2 * t * f s) := by
        ext t; by_cases hts : t < s <;> simp [G, S, hts]
      rw [hslice]
      refine (integrable_indicator_iff measurableSet_Iio).mpr ?_
      have hcont : Continuous (fun t : ℝ => 2 * t * f s) := by fun_prop
      have hsub : Iio s ∩ Ioi (0 : ℝ) ⊆ Icc 0 s := fun t ht => ⟨le_of_lt ht.2, le_of_lt ht.1⟩
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio]
      exact (hcont.integrableOn_Icc (a := 0) (b := s)).mono_set hsub
    · refine hsq_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have heq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          ‖G (t, s)‖ = (Iio s).indicator (fun t => 2 * t * f s) t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        by_cases hts : t < s
        · have hmemS : (t, s) ∈ S := hts
          have hmemI : t ∈ Iio s := hts
          simp only [G, indicator_of_mem hmemS, indicator_of_mem hmemI, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.le) (hf_nn s))]
        · have hmemS : (t, s) ∉ S := hts
          have hmemI : t ∉ Iio s := hts
          simp [G, indicator_of_notMem hmemS, indicator_of_notMem hmemI]
      rw [integral_congr_ae heq, integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, show Iio s ∩ Ioi (0 : ℝ) = Ioo 0 s from inter_comm _ _,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs.le,
        intervalIntegral.integral_mul_const]
      have h2t : (∫ t in (0 : ℝ)..s, 2 * t) = s ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      rw [h2t]
  have hswap := integral_integral_swap (f := fun t s => G (t, s)) hG_int
  have hL : (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (t, s)) =
      ∫ t in Ioi (0 : ℝ), 2 * t * ∫ s in Ioi t, f s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hslice : (fun s => G (t, s)) = (Ioi t).indicator (fun s => 2 * t * f s) := by
      ext s; by_cases hts : t < s <;> simp [G, S, hts]
    rw [hslice, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ht.le), integral_const_mul]
  have hR : (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), G (t, s)) =
      ∫ s in Ioi (0 : ℝ), s ^ 2 * f s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    have hslice : (fun t => G (t, s)) = (Iio s).indicator (fun t => 2 * t * f s) := by
      ext t; by_cases hts : t < s <;> simp [G, S, hts]
    rw [hslice, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,
      show Iio s ∩ Ioi (0 : ℝ) = Ioo 0 s from inter_comm _ _,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_mul_const]
    have h2t : (∫ t in (0 : ℝ)..s, 2 * t) = s ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [h2t]
  rw [← hL, ← hR]
  exact hswap

theorem centralVal_bounds {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HConst n / Real.sqrt 3 ≤ centralVal K v ∧ centralVal K v ≤ (n : ℝ) := by
  have hHpos : 0 < HConst n := HConst_pos n
  have hCpos : 0 < centralVal K v := centralVal_pos hK.body v
  have hf_int : IntegrableOn (sectionDensity K v) (Ioi (0 : ℝ)) volume :=
    sectionDensity_integrableOn_Ioi hK.body v
  have hf2_int : IntegrableOn (fun t => t ^ 2 * sectionDensity K v t) (Ioi (0 : ℝ)) volume :=
    sectionDensity_pow_integrableOn_Ioi hK.body v 2
  have hmass : (∫ t in Ioi (0 : ℝ), sectionDensity K v t) = 1 :=
    integral_sectionDensity_Ioi hK.body v
  have hsec : (∫ t in Ioi (0 : ℝ), t ^ 2 * sectionDensity K v t) = (HConst n) ^ (-2 : ℤ) :=
    integral_sq_mul_sectionDensity_Ioi hK v
  constructor
  · -- Lower bound: `H_n / √3 ≤ C(v)` via comparison with `g = C * 1_{[0, 1/C]}`
    let C := centralVal K v
    let g : ℝ → ℝ := (Iic (1 / C)).indicator (fun _ => C)
    have hge_Ioc : (Ioi (0 : ℝ)).indicator g = (Ioc (0 : ℝ) (1 / C)).indicator (fun _ => C) := by
      ext t
      by_cases h1 : 0 < t <;> by_cases h2 : t ≤ 1 / C <;> simp [g, indicator, h1]
    have hge2_Ioc : (Ioi (0 : ℝ)).indicator (fun t => t ^ 2 * g t) =
        (Ioc (0 : ℝ) (1 / C)).indicator (fun t => t ^ 2 * C) := by
      ext t
      by_cases h1 : 0 < t <;> by_cases h2 : t ≤ 1 / C <;> simp [g, indicator, h1]
    have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi, hge_Ioc]
      exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
    have hg2_int : IntegrableOn (fun t => t ^ 2 * g t) (Ioi (0 : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi, hge2_Ioc]
      exact (integrable_indicator_iff measurableSet_Ioc).mpr
        (((continuous_pow 2).mul continuous_const).integrableOn_Ioc)
    have hg_mass : (∫ t in Ioi (0 : ℝ), g t) = 1 := by
      rw [← integral_indicator measurableSet_Ioi, hge_Ioc,
        integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by positivity),
        sub_zero, smul_eq_mul, div_mul_cancel₀ _ hCpos.ne']
    have hg_sec : (∫ t in Ioi (0 : ℝ), t ^ 2 * g t) = 1 / (3 * C ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, hge2_Ioc, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / C),
        intervalIntegral.integral_mul_const (μ := volume) (r := C), integral_pow]
      have hCne : C ≠ 0 := hCpos.ne'
      norm_num
      field_simp
    have hdiff_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), (t ^ 2 - (1 / C) ^ 2) * (sectionDensity K v t - g t) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      by_cases hle : t ≤ 1 / C
      · have h1 : t ^ 2 - (1 / C) ^ 2 ≤ 0 := by nlinarith [le_of_lt ht]
        have h2 : sectionDensity K v t - g t ≤ 0 := by
          simp only [g, indicator_of_mem (show t ∈ Iic (1 / C) from hle)]
          linarith [sectionDensity_le_central hn hK v (le_of_lt ht)]
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · push Not at hle
        have h1 : 0 ≤ t ^ 2 - (1 / C) ^ 2 := by nlinarith [div_pos one_pos hCpos]
        have h2 : 0 ≤ sectionDensity K v t - g t := by
          simp only [g, indicator_of_notMem (show t ∉ Iic (1 / C) from not_le.mpr hle), sub_zero]
          exact sectionDensity_nonneg hn hK v t
        exact mul_nonneg h1 h2
    have hsplit : (∫ t in Ioi (0 : ℝ), (t ^ 2 - (1 / C) ^ 2) * (sectionDensity K v t - g t)) =
        (∫ t in Ioi (0 : ℝ), t ^ 2 * sectionDensity K v t) -
        (∫ t in Ioi (0 : ℝ), t ^ 2 * g t) -
        (1 / C) ^ 2 * ((∫ t in Ioi (0 : ℝ), sectionDensity K v t) - ∫ t in Ioi (0 : ℝ), g t) := by
      have h1 : (fun t => (t ^ 2 - (1 / C) ^ 2) * (sectionDensity K v t - g t)) =
          fun t => (t ^ 2 * sectionDensity K v t - t ^ 2 * g t) -
            (1 / C) ^ 2 * (sectionDensity K v t - g t) := by ext t; ring
      rw [h1]
      have hsub2 : IntegrableOn (fun t => t ^ 2 * sectionDensity K v t - t ^ 2 * g t) (Ioi (0 : ℝ)) volume :=
        hf2_int.sub hg2_int
      have hsub1 : IntegrableOn (fun t => (1 / C) ^ 2 * (sectionDensity K v t - g t)) (Ioi (0 : ℝ)) volume :=
        (hf_int.sub hg_int).const_mul _
      rw [integral_sub hsub2 hsub1, integral_sub hf2_int hg2_int, integral_const_mul,
        integral_sub hf_int hg_int]
    rw [hsplit, hsec, hg_sec, hmass, hg_mass, sub_self, mul_zero, sub_zero] at hdiff_nn
    have hsq_le : (HConst n) ^ 2 / 3 ≤ C ^ 2 := by
      have hz2 : (HConst n) ^ (-2 : ℤ) = (HConst n ^ 2)⁻¹ := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      rw [hz2] at hdiff_nn
      have h1 : 1 / (3 * C ^ 2) ≤ (HConst n ^ 2)⁻¹ := by linarith
      rw [one_div, inv_le_inv₀ (by positivity) (by positivity)] at h1
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hHpos.le, Real.sqrt_sq hCpos.le] at hsqrt
    exact hsqrt
  · -- Upper bound: `C(v) ≤ n` via `n`-dimensional Brunn–Minkowski on caps
    let S : ℝ → ℝ := fun t => ∫ s in Ioi t, sectionDensity K v s
    have hS0 : S 0 = 1 := hmass
    have hS_nn : ∀ t, 0 ≤ S t := fun t =>
      setIntegral_nonneg measurableSet_Ioi fun s _ => sectionDensity_nonneg hn hK v s
    have hS_concave : ∀ t₁ t₂ lam : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → 0 < lam → lam < 1 →
        0 < S t₁ → 0 < S t₂ →
        (1 - lam) * (S t₁) ^ ((1 : ℝ) / n) + lam * (S t₂) ^ ((1 : ℝ) / n) ≤
          (S ((1 - lam) * t₁ + lam * t₂)) ^ ((1 : ℝ) / n) := by
      intro t₁ t₂ lam ht₁ ht₂ hlam0 hlam1 hS1 hS2
      let Cap : ℝ → Set (Vec n) := fun r => {x ∈ K | HConst n * r ≤ innerVec v.1.ofLp x}
      have hinner_meas : Measurable (fun x : Vec n => innerVec v.1.ofLp x) := by
        unfold innerVec; fun_prop
      have hCap_meas : ∀ r, MeasurableSet (Cap r) := fun r =>
        (symConvexBody_measurableSet hK.body).inter (measurableSet_le measurable_const hinner_meas)
      have hCap_fin : ∀ r, volume (Cap r) ≠ ∞ := fun r =>
        (lt_of_le_of_lt (measure_mono (show Cap r ⊆ K from fun _ hx => hx.1))
          hK.body.compact.measure_lt_top).ne
      have hcoeff_pos : 0 < 2 / volume.real K :=
        div_pos two_pos (symConvexBody_volume_real_pos hK.body)
      have hCap1_pos : volume (Cap t₁) ≠ 0 := by
        intro h0
        have h := tail_eq_cap_vol hK.body v ht₁
        change S t₁ = (2 / volume.real K) * volume.real (Cap t₁) at h
        simp only [measureReal_def, h0, ENNReal.toReal_zero, mul_zero] at h
        linarith
      have hCap2_pos : volume (Cap t₂) ≠ 0 := by
        intro h0
        have h := tail_eq_cap_vol hK.body v ht₂
        change S t₂ = (2 / volume.real K) * volume.real (Cap t₂) at h
        simp only [measureReal_def, h0, ENNReal.toReal_zero, mul_zero] at h
        linarith
      have hsub : (1 - lam) • Cap t₁ + lam • Cap t₂ ⊆ Cap ((1 - lam) * t₁ + lam * t₂) := by
        rintro z ⟨a, ⟨x₁, hx₁, rfl⟩, b, ⟨x₂, hx₂, rfl⟩, rfl⟩
        refine ⟨hK.body.convex hx₁.1 hx₂.1 (sub_pos.mpr hlam1).le hlam0.le (sub_add_cancel 1 lam), ?_⟩
        have hlin : innerVec v.1.ofLp ((1 - lam) • x₁ + lam • x₂) =
            (1 - lam) * innerVec v.1.ofLp x₁ + lam * innerVec v.1.ofLp x₂ := by
          simp only [innerVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        rw [hlin]
        have h1 := mul_le_mul_of_nonneg_left hx₁.2 (sub_pos.mpr hlam1).le
        have h2 := mul_le_mul_of_nonneg_left hx₂.2 hlam0.le
        linarith
      have hbm := brunn_minkowski_scaled (by omega : 0 < n) (hCap_meas t₁) (hCap_meas t₂)
        (hCap_meas _) hCap1_pos hCap2_pos (hCap_fin t₁) (hCap_fin t₂) (hCap_fin _) hlam0 hlam1 hsub
      have hcomb_nn : 0 ≤ (1 - lam) * t₁ + lam * t₂ :=
        add_nonneg (mul_nonneg (sub_pos.mpr hlam1).le ht₁) (mul_nonneg hlam0.le ht₂)
      simp only [S]
      rw [tail_eq_cap_vol hK.body v ht₁, tail_eq_cap_vol hK.body v ht₂,
        tail_eq_cap_vol hK.body v hcomb_nn,
        Real.mul_rpow hcoeff_pos.le measureReal_nonneg,
        Real.mul_rpow hcoeff_pos.le measureReal_nonneg,
        Real.mul_rpow hcoeff_pos.le measureReal_nonneg]
      have hc_nn : 0 ≤ (2 / volume.real K) ^ ((1 : ℝ) / n) := by positivity
      calc (1 - lam) * ((2 / volume.real K) ^ ((1 : ℝ) / n) * (volume.real (Cap t₁)) ^ ((1 : ℝ) / n)) +
            lam * ((2 / volume.real K) ^ ((1 : ℝ) / n) * (volume.real (Cap t₂)) ^ ((1 : ℝ) / n))
          = (2 / volume.real K) ^ ((1 : ℝ) / n) *
              ((1 - lam) * (volume.real (Cap t₁)) ^ ((1 : ℝ) / n) +
                lam * (volume.real (Cap t₂)) ^ ((1 : ℝ) / n)) := by ring
        _ ≤ (2 / volume.real K) ^ ((1 : ℝ) / n) *
              (volume.real (Cap ((1 - lam) * t₁ + lam * t₂))) ^ ((1 : ℝ) / n) :=
            mul_le_mul_of_nonneg_left hbm hc_nn
    -- Right derivative of `S(h)` at `h = 0` is `-C(v)`
    have hS_deriv : Tendsto (fun h : ℝ => (1 - S h) / h) (𝓝[>] (0 : ℝ)) (𝓝 (centralVal K v)) := by
      have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 - S h) / h = (∫ s in Ioc (0 : ℝ) h, sectionDensity K v s) / h := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        have hsplit : (∫ s in Ioi (0 : ℝ), sectionDensity K v s) =
            (∫ s in Ioc (0 : ℝ) h, sectionDensity K v s) + ∫ s in Ioi h, sectionDensity K v s := by
          rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
            (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hh.le)),
            Ioc_union_Ioi_eq_Ioi hh.le]
        have h1 : (1 - S h) = ∫ s in Ioc (0 : ℝ) h, sectionDensity K v s := by
          dsimp [S]; linarith [hmass, hsplit]
        rw [h1]
      rw [tendsto_congr' h1]
      have hrc := sectionDensity_tendsto_nhdsWithin_Ici_zero hn hK.body v
      rw [Metric.tendsto_nhdsWithin_nhds] at hrc ⊢
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hrc (ε / 2) (half_pos hε)
      refine ⟨δ, hδ_pos, fun h (hh : 0 < h) hh_dist => ?_⟩
      have hh_lt : h < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh] at hh_dist
        exact hh_dist
      have hbound : ∀ s ∈ Ioc (0 : ℝ) h, |sectionDensity K v s - centralVal K v| < ε / 2 := by
        intro s hs
        have hs_dist : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
          exact lt_of_le_of_lt hs.2 hh_lt
        simpa [Real.dist_eq] using hδ (le_of_lt hs.1) hs_dist
      have hdiff : (∫ s in Ioc (0 : ℝ) h, sectionDensity K v s) / h - centralVal K v =
          (∫ s in Ioc (0 : ℝ) h, (sectionDensity K v s - centralVal K v)) / h := by
        rw [integral_sub (hf_int.mono_set Ioc_subset_Ioi_self) (integrableOn_const (by simp)),
          setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul,
          sub_div, mul_div_cancel_left₀ _ hh.ne']
      rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hh]
      have habs_int : |∫ s in Ioc (0 : ℝ) h, (sectionDensity K v s - centralVal K v)| ≤
          h * (ε / 2) := by
        calc |∫ s in Ioc (0 : ℝ) h, (sectionDensity K v s - centralVal K v)|
            ≤ ∫ s in Ioc (0 : ℝ) h, |sectionDensity K v s - centralVal K v| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _s in Ioc (0 : ℝ) h, (ε / 2) := by
              refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc
                (fun s hs => (hbound s hs).le)
              exact ((hf_int.mono_set Ioc_subset_Ioi_self).sub (integrableOn_const (by simp))).abs
          _ = h * (ε / 2) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul]
      calc |∫ s in Ioc (0 : ℝ) h, (sectionDensity K v s - centralVal K v)| / h
          ≤ (h * (ε / 2)) / h := div_le_div_of_nonneg_right habs_int hh.le
        _ = ε / 2 := mul_div_cancel_left₀ _ hh.ne'
        _ < ε := half_lt_self hε
    -- Right derivative of `1 - S(h)^{1/n}` at `h = 0` is `C(v) / n`
    have hS_rpow_deriv : Tendsto (fun h : ℝ => (1 - (S h) ^ ((1 : ℝ) / n)) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (centralVal K v / n)) := by
      have hS_lim : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h := hS_deriv.mul (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0))
        have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 - S h) / h * h = 1 - S h := by
          filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
          exact div_mul_cancel₀ _ hh.ne'
        have h3 : Tendsto (fun h => 1 - S h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using h.congr' h2
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
      have hrpow_deriv : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / n)) ((1 : ℝ) / n) 1 := by
        simpa using Real.hasDerivAt_rpow_const (p := (1 : ℝ) / n) (x := (1 : ℝ)) (Or.inl one_ne_zero)
      have hslope : Tendsto (fun x : ℝ => (x ^ ((1 : ℝ) / n) - 1) / (x - 1)) (𝓝[≠] 1) (𝓝 ((1 : ℝ) / n)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp hrpow_deriv
        refine h.congr fun x => ?_
        simp [slope_def_field]
      -- Factor `(1 - S(h)^{1/n}) / h = ((S(h)^{1/n} - 1) / (S(h) - 1)) * ((1 - S(h)) / h)`
      have hS_lt_one : ∀ᶠ h in 𝓝[>] (0 : ℝ), S h < 1 := by
        have hpos := hS_deriv.eventually (Ioi_mem_nhds hCpos)
        filter_upwards [hpos, self_mem_nhdsWithin] with h h1 (hh : 0 < h)
        have h2 : 0 < 1 - S h := (div_pos_iff_of_pos_right hh).mp h1
        linarith
      have hS_ne_one : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝[≠] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within S hS_lim
          (hS_lt_one.mono fun _ h => ne_of_lt h)
      have hprod := (hslope.comp hS_ne_one).mul hS_deriv
      have heq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ((S h ^ ((1 : ℝ) / n) - 1) / (S h - 1)) * ((1 - S h) / h) =
            (1 - S h ^ ((1 : ℝ) / n)) / h := by
        filter_upwards [hS_lt_one, self_mem_nhdsWithin] with h hlt (hh : 0 < h)
        have hne : S h - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hlt)
        field_simp
        ring
      simpa [one_div, mul_comm, div_eq_mul_inv] using hprod.congr' heq
    -- Tangent bound: for all `t ≥ 0`, `S t ≤ (max 0 (1 - C(v) * t / n)) ^ n`
    have hS_bound : ∀ t : ℝ, 0 ≤ t → S t ≤ (max 0 (1 - centralVal K v * t / n)) ^ n := by
      intro t ht0
      by_cases hSt : S t = 0
      · rw [hSt]; positivity
      have hSt_pos : 0 < S t := lt_of_le_of_ne (hS_nn t) (Ne.symm hSt)
      by_cases ht_eq : t = 0
      · subst ht_eq; simp [hS0]
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
      have hle_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          (S t) ^ ((1 : ℝ) / n) ≤ 1 - t * ((1 - (S h) ^ ((1 : ℝ) / n)) / h) := by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with h hh
        have hlam0 : 0 < h / t := div_pos hh.1 ht_pos
        have hlam1 : h / t < 1 := (div_lt_one ht_pos).mpr hh.2
        have hcomb : (1 - h / t) * 0 + (h / t) * t = h := by
          have htne : t ≠ 0 := ht_pos.ne'
          field_simp; ring
        have hconc := hS_concave 0 t (h / t) le_rfl ht0 hlam0 hlam1 (by rw [hS0]; norm_num) hSt_pos
        rw [hcomb, hS0, Real.one_rpow, mul_one] at hconc
        have h1 : (h / t) * (S t) ^ ((1 : ℝ) / n) ≤ (S h) ^ ((1 : ℝ) / n) - (1 - h / t) := by linarith
        have h2 : (S t) ^ ((1 : ℝ) / n) ≤ (t / h) * ((S h) ^ ((1 : ℝ) / n) - (1 - h / t)) := by
          have := mul_le_mul_of_nonneg_left h1 (div_pos ht_pos hh.1).le
          have hmul : (t / h) * ((h / t) * (S t) ^ ((1 : ℝ) / n)) = (S t) ^ ((1 : ℝ) / n) := by
            have htne : t ≠ 0 := ht_pos.ne'
            have hhne : h ≠ 0 := hh.1.ne'
            field_simp
          linarith
        have h3 : (t / h) * ((S h) ^ ((1 : ℝ) / n) - (1 - h / t)) =
            1 - t * ((1 - (S h) ^ ((1 : ℝ) / n)) / h) := by
          have htne : t ≠ 0 := ht_pos.ne'
          have hhne : h ≠ 0 := hh.1.ne'
          field_simp; ring
        linarith
      have hlim_rhs : Tendsto (fun h : ℝ => 1 - t * ((1 - (S h) ^ ((1 : ℝ) / n)) / h))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 - t * (centralVal K v / n))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hS_rpow_deriv)
      have htan : (S t) ^ ((1 : ℝ) / n) ≤ 1 - centralVal K v * t / n := by
        have h := ge_of_tendsto hlim_rhs hle_ev
        linarith [show t * (centralVal K v / n) = centralVal K v * t / n by ring]
      have htan' : (S t) ^ ((1 : ℝ) / n) ≤ max 0 (1 - centralVal K v * t / n) :=
        htan.trans (le_max_right _ _)
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (hS_nn t) _) htan' n
      have hlhs : ((S t) ^ ((1 : ℝ) / n)) ^ n = S t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hS_nn t), one_div_mul_cancel (by positivity),
          Real.rpow_one]
      rwa [hlhs] at hpow
    -- Integrate `2 * t * S t` over `Ioi 0`
    have htail_int_eq : (∫ t in Ioi (0 : ℝ), 2 * t * S t) = (HConst n) ^ (-2 : ℤ) := by
      rw [integral_two_mul_tail hK.body v, hsec]
    let C := centralVal K v
    have hRHS_int : (∫ t in Ioi (0 : ℝ), 2 * t * (max 0 (1 - C * t / n)) ^ n) =
        ((n : ℝ) / C) ^ 2 / (HConst n) ^ 2 := by
      have hsplit : (∫ t in Ioi (0 : ℝ), 2 * t * (max 0 (1 - C * t / n)) ^ n) =
          ∫ t in Ioc (0 : ℝ) ((n : ℝ) / C), 2 * t * (1 - C * t / n) ^ n := by
        have hzero : ∀ t ∈ Ioi ((n : ℝ) / C), 2 * t * (max 0 (1 - C * t / n)) ^ n = 0 := by
          intro t ht
          have hle : 1 - C * t / n ≤ 0 := by
            have hn_pos : (0 : ℝ) < n := by positivity
            have h1 : (n : ℝ) < C * t := (div_lt_iff₀' hCpos).mp ht
            have h2 : 1 < C * t / n := (one_lt_div hn_pos).mpr h1
            linarith
          rw [max_eq_left hle, zero_pow (by omega : n ≠ 0), mul_zero]
        have hIoc_eq : ∀ t ∈ Ioc (0 : ℝ) ((n : ℝ) / C),
            2 * t * (max 0 (1 - C * t / n)) ^ n = 2 * t * (1 - C * t / n) ^ n := by
          intro t ht
          have hge : 0 ≤ 1 - C * t / n := by
            have hn_pos : (0 : ℝ) < n := by positivity
            have h1 : C * t ≤ n := (le_div_iff₀' hCpos).mp ht.2
            have h2 : C * t / n ≤ 1 := (div_le_one hn_pos).mpr h1
            linarith
          rw [max_eq_right hge]
        have hint_Ioc : IntegrableOn (fun t => 2 * t * (max 0 (1 - C * t / n)) ^ n)
            (Ioc (0 : ℝ) ((n : ℝ) / C)) volume := by
          refine Continuous.integrableOn_Ioc ?_
          fun_prop
        have hint_Ioi : IntegrableOn (fun t => 2 * t * (max 0 (1 - C * t / n)) ^ n)
            (Ioi ((n : ℝ) / C)) volume :=
          (integrableOn_zero).congr_fun (fun t ht => (hzero t ht).symm) measurableSet_Ioi
        rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ (n : ℝ) / C by positivity),
          setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
          setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero]
        exact setIntegral_congr_fun measurableSet_Ioc hIoc_eq
      rw [hsplit, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ) / C)]
      -- Direct antiderivative of `2 * t * (1 - C * t / n) ^ n`
      let F : ℝ → ℝ := fun t =>
        2 * ((n : ℝ) / C) ^ 2 *
          ((1 - C * t / n) ^ (n + 2) / ((n : ℝ) + 2) - (1 - C * t / n) ^ (n + 1) / ((n : ℝ) + 1))
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) ((n : ℝ) / C),
          HasDerivAt F (2 * t * (1 - C * t / n) ^ n) t := by
        intro t _
        have hlin : HasDerivAt (fun x : ℝ => 1 - C * x / n) (-(C / n)) t := by
          have h1 : HasDerivAt (fun x : ℝ => (C / n) * x) (C / n) t := by
            simpa [mul_one] using (hasDerivAt_id' t).const_mul (C / n)
          have h2 : HasDerivAt (fun x : ℝ => 1 - (C / n) * x) (-(C / n)) t := h1.const_sub 1
          have heq : (fun x : ℝ => 1 - C * x / n) = fun x => 1 - (C / n) * x := by ext x; ring
          rwa [heq]
        have hp2 : HasDerivAt (fun x : ℝ => (1 - C * x / n) ^ (n + 2) / ((n : ℝ) + 2))
            ((1 - C * t / n) ^ (n + 1) * (-(C / n))) t := by
          have h := (hlin.pow (n + 2)).div_const ((n : ℝ) + 2)
          convert h using 1
          have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
          push_cast
          field_simp
        have hp1 : HasDerivAt (fun x : ℝ => (1 - C * x / n) ^ (n + 1) / ((n : ℝ) + 1))
            ((1 - C * t / n) ^ n * (-(C / n))) t := by
          have h := (hlin.pow (n + 1)).div_const ((n : ℝ) + 1)
          convert h using 1
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp
        have hF : HasDerivAt F
            (2 * ((n : ℝ) / C) ^ 2 *
              ((1 - C * t / n) ^ (n + 1) * (-(C / n)) - (1 - C * t / n) ^ n * (-(C / n)))) t :=
          (hp2.sub hp1).const_mul (2 * ((n : ℝ) / C) ^ 2)
        have hval : 2 * t * (1 - C * t / n) ^ n =
            2 * ((n : ℝ) / C) ^ 2 *
              ((1 - C * t / n) ^ (n + 1) * (-(C / n)) - (1 - C * t / n) ^ n * (-(C / n))) := by
          have hCne : C ≠ 0 := hCpos.ne'
          have hnne : (n : ℝ) ≠ 0 := by positivity
          rw [pow_succ (1 - C * t / n) n]
          field_simp
          ring
        rw [hval]
        exact hF
      have hcont_int : Continuous (fun t : ℝ => 2 * t * (1 - C * t / n) ^ n) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_int.intervalIntegrable _ _)]
      dsimp [F]
      have hCne : C ≠ 0 := hCpos.ne'
      have hnne : (n : ℝ) ≠ 0 := by positivity
      have h1 : C * ((n : ℝ) / C) / n = 1 := by field_simp
      rw [h1, HConst_sq]
      simp only [sub_self, zero_pow (by omega : n + 2 ≠ 0), zero_pow (by omega : n + 1 ≠ 0),
        zero_div, sub_zero, mul_zero, zero_sub, one_pow]
      have h1n : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    have hRHS_integrable : IntegrableOn (fun t => 2 * t * (max 0 (1 - C * t / n)) ^ n)
        (Ioi (0 : ℝ)) volume := by
      have hzero : ∀ t ∈ Ioi ((n : ℝ) / C), 2 * t * (max 0 (1 - C * t / n)) ^ n = 0 := by
        intro t ht
        have hle : 1 - C * t / n ≤ 0 := by
          have hn_pos : (0 : ℝ) < n := by positivity
          have h1 : (n : ℝ) < C * t := (div_lt_iff₀' hCpos).mp ht
          have h2 : 1 < C * t / n := (one_lt_div hn_pos).mpr h1
          linarith
        rw [max_eq_left hle, zero_pow (by omega : n ≠ 0), mul_zero]
      rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ (n : ℝ) / C by positivity)]
      exact (Continuous.integrableOn_Ioc (by fun_prop)).union
        (integrableOn_zero.congr_fun (fun t ht => (hzero t ht).symm) measurableSet_Ioi)
    have hLHS_integrable : IntegrableOn (fun t => 2 * t * S t) (Ioi (0 : ℝ)) volume := by
      refine hRHS_integrable.mono' ?_ ?_
      · -- `S` is antitone hence measurable
        have hS_anti : Antitone S := fun a b hab =>
          setIntegral_mono_set (sectionDensity_integrable_real hK.body v).integrableOn
            (Eventually.of_forall fun s => sectionDensity_nonneg hn hK v s)
            (Eventually.of_forall (Ioi_subset_Ioi hab))
        exact ((continuous_const.mul continuous_id).measurable.mul hS_anti.measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt ht)) (hS_nn t))]
        exact mul_le_mul_of_nonneg_left (hS_bound t (le_of_lt ht)) (mul_nonneg zero_le_two (le_of_lt ht))
    have hineq : (HConst n) ^ (-2 : ℤ) ≤ ((n : ℝ) / C) ^ 2 / (HConst n) ^ 2 := by
      rw [← htail_int_eq, ← hRHS_int]
      refine setIntegral_mono_on hLHS_integrable hRHS_integrable measurableSet_Ioi fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (hS_bound t (le_of_lt ht)) (mul_nonneg zero_le_two (le_of_lt ht))
    have hz2 : (HConst n) ^ (-2 : ℤ) = 1 / (HConst n) ^ 2 := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, one_div]
    rw [hz2] at hineq
    have h1 : 1 ≤ ((n : ℝ) / C) ^ 2 := by
      have hH2 : 0 < (HConst n) ^ 2 := sq_pos_of_pos hHpos
      exact (div_le_div_iff_of_pos_right hH2).mp hineq
    have h2 : 1 ≤ (n : ℝ) / C := by nlinarith [div_pos (by positivity : (0 : ℝ) < n) hCpos]
    exact (one_le_div hCpos).mp h2

/-! ### Spherical measure, joint measurability, polar integration, and `sectionDensity_sphere_avg` -/

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, ?_⟩⟩
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩
  simp at h0

private lemma kappa_eq_volume_real_ball {n : ℕ} (hn : 1 ≤ n) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = kappa n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hdiff : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_sphere, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨hle, hne⟩; exact lt_of_le_of_ne hle hne
    · intro hlt; exact ⟨hlt.le, hlt.ne⟩
  have hball_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [← hdiff, measure_sdiff_null (Measure.addHaar_sphere volume 0 1)]
  have hpre : WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      {x : Vec n | sqNormVec x ≤ 1} := by
    ext x
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      sqNormVec, innerVec]
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, x i * x i := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq]
    constructor
    · intro hle
      rw [← hsq]
      nlinarith [norm_nonneg (WithLp.toLp 2 x)]
    · intro hle
      rw [← hsq] at hle
      nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  rw [measureReal_def, hball_eq,
    ← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    hpre, ← measureReal_def, Moments.volume_unitBall_eq_kappa n]

private lemma kappa_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kappa n := by
  rw [← kappa_eq_volume_real_ball hn]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne

private lemma sphereProb_isProbabilityMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (sphereProb n) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hpos : (volume.toSphere : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact mul_ne_zero (by exact_mod_cast (by omega : n ≠ 0))
      (Metric.measure_ball_pos volume 0 one_pos).ne'
  have hfin : (volume.toSphere : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) univ ≠ ∞ :=
    measure_ne_top _ _
  refine ⟨?_⟩
  rw [sphereProb, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]

private lemma toSphere_real_univ {n : ℕ} (hn : 1 ≤ n) :
    (volume.toSphere : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ =
      (n : ℝ) * kappa n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, kappa_eq_volume_real_ball hn]

private lemma integral_toSphere_eq {n : ℕ} (hn : 1 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    (∫ θ, f θ ∂volume.toSphere) = (n : ℝ) * kappa n * ∫ θ, f θ ∂sphereProb n := by
  have hpos : 0 < (n : ℝ) * kappa n := mul_pos (by positivity) (kappa_pos hn)
  have hsp : (∫ θ, f θ ∂sphereProb n) =
      ((volume.toSphere : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ)⁻¹ *
        ∫ θ, f θ ∂volume.toSphere := by
    unfold sphereProb
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
  rw [hsp, toSphere_real_univ hn, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma slab_integral_eq {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (∫ s in Ioc a b, sectionDensity K v s) =
      (2 / volume.real K) * volume.real {x ∈ K | HConst n * a ≤ innerVec v.1.ofLp x ∧
        innerVec v.1.ofLp x < HConst n * b} := by
  have hf_int := sectionDensity_integrableOn_Ioi hK v
  have hsplit : (∫ s in Ioi a, sectionDensity K v s) =
      (∫ s in Ioc a b, sectionDensity K v s) + ∫ s in Ioi b, sectionDensity K v s := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf_int.mono_set (fun x hx => lt_of_le_of_lt ha hx.1))
      (hf_int.mono_set (Ioi_subset_Ioi (ha.trans hab.le))),
      Ioc_union_Ioi_eq_Ioi hab.le]
  have hdiff_int : (∫ s in Ioc a b, sectionDensity K v s) =
      (∫ s in Ioi a, sectionDensity K v s) - ∫ s in Ioi b, sectionDensity K v s := by linarith
  rw [hdiff_int, tail_eq_cap_vol hK v ha, tail_eq_cap_vol hK v (ha.trans hab.le), ← mul_sub]
  congr 1
  let CapA : Set (Vec n) := {x ∈ K | HConst n * a ≤ innerVec v.1.ofLp x}
  let CapB : Set (Vec n) := {x ∈ K | HConst n * b ≤ innerVec v.1.ofLp x}
  have hinner_meas : Measurable (fun x : Vec n => innerVec v.1.ofLp x) := by
    unfold innerVec; fun_prop
  have hCapB_meas : MeasurableSet CapB :=
    (symConvexBody_measurableSet hK).inter (measurableSet_le measurable_const hinner_meas)
  have hCapA_fin : volume CapA ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (show CapA ⊆ K from fun _ hx => hx.1))
      hK.compact.measure_lt_top).ne
  have hsub : CapB ⊆ CapA := fun x hx => ⟨hx.1, le_trans (mul_le_mul_of_nonneg_left hab.le (HConst_pos n).le) hx.2⟩
  have hset : CapA \ CapB = {x ∈ K | HConst n * a ≤ innerVec v.1.ofLp x ∧
      innerVec v.1.ofLp x < HConst n * b} := by
    ext x
    simp only [Set.mem_sdiff, CapA, CapB, Set.mem_ofPred_eq, not_and, not_le]
    constructor
    · rintro ⟨⟨hxK, hxa⟩, hxb⟩; exact ⟨hxK, hxa, hxb hxK⟩
    · rintro ⟨hxK, hxa, hxb⟩; exact ⟨⟨hxK, hxa⟩, fun _ => hxb⟩
  change volume.real CapA - volume.real CapB = _
  rw [← hset]
  exact (measureReal_sdiff (μ := volume) hsub hCapB_meas hCapA_fin).symm

private lemma measurable_slab_vol {n : ℕ} {α : Type*} [MeasurableSpace α]
    {K : Set (Vec n)} (hK : SymConvexBody K)
    {v : α → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hv : Measurable v)
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p : α => volume.real {x ∈ K | HConst n * a p ≤ innerVec (v p).1.ofLp x ∧
      innerVec (v p).1.ofLp x < HConst n * b p}) := by
  let E : Set (α × Vec n) := {q | q.2 ∈ K ∧ HConst n * a q.1 ≤ innerVec (v q.1).1.ofLp q.2 ∧
    innerVec (v q.1).1.ofLp q.2 < HConst n * b q.1}
  have hinner : Measurable (fun q : α × Vec n => innerVec (v q.1).1.ofLp q.2) := by
    unfold innerVec
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hv_i : Measurable (fun q : α × Vec n => (v q.1).1.ofLp i) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtypeVal).measurable.comp
        (hv.comp measurable_fst)
    exact hv_i.mul ((measurable_pi_apply i).comp measurable_snd)
  have hE_meas : MeasurableSet E :=
    ((symConvexBody_measurableSet hK).preimage measurable_snd).inter
      ((measurableSet_le (measurable_const.mul (ha.comp measurable_fst)) hinner).inter
        (measurableSet_lt hinner (measurable_const.mul (hb.comp measurable_fst))))
  have hF_sm : StronglyMeasurable (E.indicator (fun _ : α × Vec n => (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hE_meas
  have hint_sm : StronglyMeasurable (fun p : α => ∫ x : Vec n, E.indicator (fun _ => (1 : ℝ)) (p, x)) :=
    hF_sm.integral_prod_right'
  have heq : (fun p : α => ∫ x : Vec n, E.indicator (fun _ => (1 : ℝ)) (p, x)) =
      fun p : α => volume.real {x ∈ K | HConst n * a p ≤ innerVec (v p).1.ofLp x ∧
        innerVec (v p).1.ofLp x < HConst n * b p} := by
    ext p
    let S_p : Set (Vec n) := {x ∈ K | HConst n * a p ≤ innerVec (v p).1.ofLp x ∧
      innerVec (v p).1.ofLp x < HConst n * b p}
    have hSp_meas : MeasurableSet S_p :=
      hE_meas.preimage (measurable_const.prodMk measurable_id)
    have hslice : (fun x => E.indicator (fun _ => (1 : ℝ)) (p, x)) = S_p.indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ S_p
      · simp [indicator_of_mem hx, indicator_of_mem (show (p, x) ∈ E from hx)]
      · simp [indicator_of_notMem hx, indicator_of_notMem (show (p, x) ∉ E from hx)]
    rw [hslice, integral_indicator_const _ hSp_meas, smul_eq_mul, mul_one]
  rw [← heq]
  exact hint_sm.measurable

private lemma tendsto_avg_Ioc_left {f : ℝ → ℝ} {t L : ℝ}
    (hf_lim : Tendsto f (𝓝[<] t) (𝓝 L))
    (hf_int : ∀ a < t, IntegrableOn f (Ioc a t) volume)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k => (h k)⁻¹ * ∫ s in Ioc (t - h k) t, f s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_lim (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh_lim δ hδ_pos
  refine ⟨N, fun k hk => ?_⟩
  have hhk_pos : 0 < h k := hh_pos k
  have hhk_lt : h k < δ := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos hhk_pos] at this
  have hdiff : (h k)⁻¹ * (∫ s in Ioc (t - h k) t, f s) - L =
      (h k)⁻¹ * ∫ s in Ioc (t - h k) t, (f s - L) := by
    rw [integral_sub (hf_int (t - h k) (by linarith)) (integrableOn_const (by simp)),
      setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
      show t - (t - h k) = h k by ring, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hhk_pos.ne', one_mul]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hhk_pos)]
  have hbound : ∀ s ∈ Ioc (t - h k) t, s < t → |f s - L| ≤ ε / 2 := by
    intro s hs hlt
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
      linarith [hs.1]
    exact (le_of_lt (by simpa [Real.dist_eq] using hδ hlt hdist))
  have habs_int : |∫ s in Ioc (t - h k) t, (f s - L)| ≤ h k * (ε / 2) := by
    calc |∫ s in Ioc (t - h k) t, (f s - L)|
        ≤ ∫ s in Ioc (t - h k) t, |f s - L| := abs_integral_le_integral_abs
      _ = ∫ s in Ioo (t - h k) t, |f s - L| := setIntegral_congr_set Ioo_ae_eq_Ioc.symm
      _ ≤ ∫ _s in Ioo (t - h k) t, (ε / 2) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo
            (fun s hs => hbound s ⟨hs.1, hs.2.le⟩ hs.2)
          exact (((hf_int (t - h k) (by linarith)).sub (integrableOn_const (by simp))).mono_set
            Ioo_subset_Ioc_self).abs
      _ = h k * (ε / 2) := by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_const,
            Real.volume_real_Ioc_of_le (by linarith), show t - (t - h k) = h k by ring, smul_eq_mul]
  calc (h k)⁻¹ * |∫ s in Ioc (t - h k) t, (f s - L)|
      ≤ (h k)⁻¹ * (h k * (ε / 2)) := mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hhk_pos).le
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hhk_pos.ne', one_mul]
    _ < ε := half_lt_self hε

private lemma tendsto_avg_Ioc_right_zero {f : ℝ → ℝ} {L : ℝ}
    (hf_lim : Tendsto f (𝓝[≥] (0 : ℝ)) (𝓝 L))
    (hf_int : ∀ b > 0, IntegrableOn f (Ioc (0 : ℝ) b) volume)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k => (h k)⁻¹ * ∫ s in Ioc (0 : ℝ) (h k), f s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_lim (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh_lim δ hδ_pos
  refine ⟨N, fun k hk => ?_⟩
  have hhk_pos : 0 < h k := hh_pos k
  have hhk_lt : h k < δ := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos hhk_pos] at this
  have hdiff : (h k)⁻¹ * (∫ s in Ioc (0 : ℝ) (h k), f s) - L =
      (h k)⁻¹ * ∫ s in Ioc (0 : ℝ) (h k), (f s - L) := by
    rw [integral_sub (hf_int (h k) hhk_pos) (integrableOn_const (by simp)),
      setIntegral_const, Real.volume_real_Ioc_of_le hhk_pos.le, sub_zero, smul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hhk_pos.ne', one_mul]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hhk_pos)]
  have habs_int : |∫ s in Ioc (0 : ℝ) (h k), (f s - L)| ≤ h k * (ε / 2) := by
    calc |∫ s in Ioc (0 : ℝ) (h k), (f s - L)|
        ≤ ∫ s in Ioc (0 : ℝ) (h k), |f s - L| := abs_integral_le_integral_abs
      _ ≤ ∫ _s in Ioc (0 : ℝ) (h k), (ε / 2) := by
          refine setIntegral_mono_on
            (((hf_int (h k) hhk_pos).sub (integrableOn_const (by simp))).abs)
            (integrableOn_const (by simp)) measurableSet_Ioc fun s hs => ?_
          have hdist : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
            exact lt_of_le_of_lt hs.2 hhk_lt
          exact (le_of_lt (by simpa [Real.dist_eq] using hδ hs.1.le hdist))
      _ = h k * (ε / 2) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hhk_pos.le, sub_zero, smul_eq_mul]
  calc (h k)⁻¹ * |∫ s in Ioc (0 : ℝ) (h k), (f s - L)|
      ≤ (h k)⁻¹ * (h k * (ε / 2)) := mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hhk_pos).le
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hhk_pos.ne', one_mul]
    _ < ε := half_lt_self hε

private lemma sectionDensity_measurable_pair {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : SymConvexBody K) :
    Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioo (0 : ℝ) 1 =>
      sectionDensity K p.1 p.2.1) := by
  let h : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioo (0 : ℝ) 1 → ℝ :=
    fun k p => min (p.2.1 / 2) (1 / ((k : ℝ) + 2))
  let F : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioo (0 : ℝ) 1 → ℝ :=
    fun k p => (h k p)⁻¹ * ((2 / volume.real K) *
      volume.real {x ∈ K | HConst n * (p.2.1 - h k p) ≤ innerVec p.1.1.ofLp x ∧
        innerVec p.1.1.ofLp x < HConst n * p.2.1})
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    have hh_meas : Measurable (h k) :=
      ((measurable_subtypeVal.comp measurable_snd).div_const 2).min measurable_const
    have hvol_meas := measurable_slab_vol hK measurable_fst
      ((measurable_subtypeVal.comp measurable_snd).sub hh_meas)
      (measurable_subtypeVal.comp measurable_snd)
    exact hh_meas.inv.mul (measurable_const.mul hvol_meas)
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun p => ?_)
  have ht_pos : 0 < p.2.1 := p.2.2.1
  have hhk_pos : ∀ k, 0 < h k p := fun k => lt_min (half_pos ht_pos) (by positivity)
  have hhk_lim : Tendsto (fun k => h k p) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmin := (tendsto_const_nhds (x := p.2.1 / 2)).min hinv
    rwa [min_eq_right (half_pos ht_pos).le] at hmin
  have hF_eq : ∀ k, F k p = (h k p)⁻¹ * ∫ s in Ioc (p.2.1 - h k p) p.2.1, sectionDensity K p.1 s := by
    intro k
    have ha_nn : 0 ≤ p.2.1 - h k p := by linarith [min_le_left (p.2.1 / 2) (1 / ((k : ℝ) + 2))]
    have hab : p.2.1 - h k p < p.2.1 := by linarith [hhk_pos k]
    rw [slab_integral_eq hK p.1 ha_nn hab]
  simp_rw [hF_eq]
  exact tendsto_avg_Ioc_left (sectionDensity_tendsto_nhdsWithin_Iio hn hK p.1 ht_pos)
    (fun a _ => (sectionDensity_integrable_real hK p.1).integrableOn) hhk_pos hhk_lim

private lemma sectionDensity_measurable_v {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : SymConvexBody K) {t : ℝ} (ht0 : 0 ≤ t) :
    Measurable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => sectionDensity K v t) := by
  by_cases ht_eq : t = 0
  · subst ht_eq
    let h : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    let F : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun k v => (h k)⁻¹ * ((2 / volume.real K) *
        volume.real {x ∈ K | HConst n * 0 ≤ innerVec v.1.ofLp x ∧
          innerVec v.1.ofLp x < HConst n * h k})
    have hF_meas : ∀ k, Measurable (F k) := fun k =>
      measurable_const.mul (measurable_const.mul
        (measurable_slab_vol hK measurable_id measurable_const measurable_const))
    refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun v => ?_)
    have hhk_pos : ∀ k, 0 < h k := fun k => by positivity
    have hhk_lim : Tendsto h atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hF_eq : ∀ k, F k v = (h k)⁻¹ * ∫ s in Ioc (0 : ℝ) (h k), sectionDensity K v s := fun k => by
      rw [slab_integral_eq hK v le_rfl (hhk_pos k)]
    simp_rw [hF_eq]
    exact tendsto_avg_Ioc_right_zero (sectionDensity_tendsto_nhdsWithin_Ici_zero hn hK v)
      (fun b _ => (sectionDensity_integrable_real hK v).integrableOn) hhk_pos hhk_lim
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
    let h : ℕ → ℝ := fun k => min (t / 2) (1 / ((k : ℝ) + 2))
    let F : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun k v => (h k)⁻¹ * ((2 / volume.real K) *
        volume.real {x ∈ K | HConst n * (t - h k) ≤ innerVec v.1.ofLp x ∧
          innerVec v.1.ofLp x < HConst n * t})
    have hF_meas : ∀ k, Measurable (F k) := fun k =>
      measurable_const.mul (measurable_const.mul
        (measurable_slab_vol hK measurable_id measurable_const measurable_const))
    refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun v => ?_)
    have hhk_pos : ∀ k, 0 < h k := fun k => lt_min (half_pos ht_pos) (by positivity)
    have hhk_lim : Tendsto h atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmin := (tendsto_const_nhds (x := t / 2)).min hinv
      rwa [min_eq_right (half_pos ht_pos).le] at hmin
    have hF_eq : ∀ k, F k v = (h k)⁻¹ * ∫ s in Ioc (t - h k) t, sectionDensity K v s := fun k => by
      have ha_nn : 0 ≤ t - h k := by linarith [min_le_left (t / 2) (1 / ((k : ℝ) + 2))]
      rw [slab_integral_eq hK v ha_nn (by linarith [hhk_pos k])]
    simp_rw [hF_eq]
    exact tendsto_avg_Ioc_left (sectionDensity_tendsto_nhdsWithin_Iio hn hK v ht_pos)
      (fun a _ => (sectionDensity_integrable_real hK v).integrableOn) hhk_pos hhk_lim

theorem sectionDensity_integrable {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    {t : ℝ} (ht0 : 0 ≤ t) :
    Integrable (fun v => sectionDensity K v t) (sphereProb n) := by
  have : IsProbabilityMeasure (sphereProb n) := sphereProb_isProbabilityMeasure (by omega)
  refine Integrable.of_bound (sectionDensity_measurable_v hn hK.body ht0).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sectionDensity_nonneg hn hK v t)]
  exact (sectionDensity_le_central hn hK v ht0).trans (centralVal_bounds hn hK v).2

/-! ### Rotational invariance, polar integration, and unit ball slicing -/

private def sphereIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun v := ⟨U v.1, by simp [U.norm_map]⟩
  invFun v := ⟨U.symm v.1, by simp [U.symm.norm_map]⟩
  left_inv v := by ext; simp
  right_inv v := by ext; simp
  measurable_toFun := (U.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  measurable_invFun := (U.symm.continuous.comp continuous_subtypeVal).measurable.subtype_mk

private lemma sphereProb_measurePreserving_isometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (sphereIsometryEquiv U) (sphereProb n) (sphereProb n) := by
  let f := sphereIsometryEquiv U
  have hf_meas : Measurable f := f.measurable
  have htoSphere : Measure.map f volume.toSphere = volume.toSphere := by
    ext s hs
    rw [Measure.map_apply hf_meas hs,
      Measure.toSphere_apply' _ (hf_meas hs), Measure.toSphere_apply' _ hs]
    congr 1
    have hpre_eq : Ioo (0 : ℝ) 1 • ((↑) '' (f ⁻¹' s)) = U ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
      ext x
      simp only [mem_preimage, Set.mem_smul, Set.mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, hr, y, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨r, hr, U v.1, ⟨f v, hv, rfl⟩, (map_smul U r v.1).symm⟩
      · rintro ⟨r, hr, z, ⟨w, hw, rfl⟩, hUx⟩
        refine ⟨r, hr, U.symm w.1, ⟨f.symm w, ?_, rfl⟩, ?_⟩
        · have hf_eq : f (f.symm w) = w := f.apply_symm_apply w
          rwa [hf_eq]
        · apply U.injective
          rw [map_smul, U.apply_symm_apply, hUx]
    rw [hpre_eq]
    have hmap : Measure.map U.toHomeomorph.toMeasurableEquiv volume = volume :=
      U.measurePreserving.map_eq
    have hemb := U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    change volume (U.toHomeomorph.toMeasurableEquiv ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s))) = _
    rw [← hemb.map_apply, hmap]
  refine ⟨hf_meas, ?_⟩
  unfold sphereProb
  rw [Measure.map_smul, htoSphere]
  exact hf_meas.aemeasurable

private lemma exists_isometry_map_unit {n : ℕ}
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), U u.1 = v.1 := by
  by_cases hsum : u.1 + v.1 = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -u.1 = v.1
    exact (eq_neg_of_add_eq_zero_right hsum).symm
  · let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {u.1 + v.1}
    refine ⟨L.reflection, ?_⟩
    have hu_norm : ‖u.1‖ = 1 := by simp
    have hv_norm : ‖v.1‖ = 1 := by simp
    have hmemL : (1 / 2 : ℝ) • (u.1 + v.1) ∈ L :=
      Submodule.smul_mem L _ (Submodule.subset_span (mem_singleton _))
    have hmemO : (1 / 2 : ℝ) • (u.1 - v.1) ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right,
        inner_sub_right, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm v.1 u.1, hu_norm, hv_norm]
      ring
    have hdecomp : u.1 = (1 / 2 : ℝ) • (u.1 + v.1) + (1 / 2 : ℝ) • (u.1 - v.1) := by
      rw [smul_add, smul_sub]
      module
    have hproj1 : L.starProjection ((1 / 2 : ℝ) • (u.1 + v.1)) = (1 / 2 : ℝ) • (u.1 + v.1) :=
      Submodule.starProjection_eq_self_iff.mpr hmemL
    have hproj2 : L.starProjection ((1 / 2 : ℝ) • (u.1 - v.1)) = 0 := by
      set w := (1 / 2 : ℝ) • (u.1 - v.1)
      have hp_mem : L.starProjection w ∈ L := Submodule.starProjection_apply_mem L w
      have h1 : inner ℝ (w - L.starProjection w) (L.starProjection w) = 0 :=
        Submodule.starProjection_inner_eq_zero w (L.starProjection w) hp_mem
      have h2 : inner ℝ w (L.starProjection w) = 0 := by
        rw [real_inner_comm]
        exact hmemO (L.starProjection w) hp_mem
      rw [inner_sub_left, h2, zero_sub, neg_eq_zero, inner_self_eq_zero] at h1
      exact h1
    have hproj : L.starProjection u.1 = (1 / 2 : ℝ) • (u.1 + v.1) := by
      have h := congrArg L.starProjection hdecomp
      rw [map_add, hproj1, hproj2, add_zero] at h
      exact h
    rw [Submodule.reflection_apply, hproj]
    module

private lemma sphere_integral_inner_eq_coord0 {n : ℕ} (hn : 1 ≤ n)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (g : ℝ → ℝ) :
    (∫ v, g (|inner ℝ v.1 θ.1|) ∂sphereProb n) =
      ∫ v, g (|v.1.ofLp ⟨0, hn⟩|) ∂sphereProb n := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩
  obtain ⟨U, hU⟩ := exists_isometry_map_unit e₀ θ
  have hmp := sphereProb_measurePreserving_isometry U
  rw [← hmp.integral_comp' (g := fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
    g (|inner ℝ v.1 θ.1|))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change g (|inner ℝ (U v.1) θ.1|) = g (|v.1.ofLp ⟨0, hn⟩|)
  rw [← hU, U.inner_map_map]
  congr 2
  rw [← innerVec_eq_inner]
  simp only [innerVec, e₀]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [EuclideanSpace.single]
  · intro i _ hi
    simp [EuclideanSpace.single, hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma integral_polar_eq {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = (n : ℝ) * kappa n *
      ∫ θ, (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f (r • θ.1)) ∂sphereProb n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hstep1 : (∫ x : EuclideanSpace ℝ (Fin n), f x) =
      ∫ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), f x.val ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 = n - 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [hdim] at hmp
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p => f (p.2.val • p.1.val)
  have hcomp_eq : ∀ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _),
      g (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) x) = f x.val := by
    intro x
    simp only [g]
    congr 1
    have h1 := homeomorphUnitSphereProd_symm_apply_coe (E := EuclideanSpace ℝ (Fin n))
      (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) x)
    rw [Homeomorph.symm_apply_apply] at h1
    exact h1.symm
  have hg_int : Integrable g (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h1 : Integrable (f ∘ Subtype.val : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) → ℝ)
        (volume.comap Subtype.val) := by
      rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
      exact hf.integrableOn
    have h2 : Integrable (g ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)))
        (volume.comap Subtype.val) := h1.congr (Eventually.of_forall fun x => (hcomp_eq x).symm)
    exact (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp h2
  have hstep2 : (∫ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), f x.val ∂(volume.comap Subtype.val)) =
      ∫ p, g p ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) g]
    exact integral_congr_ae (Eventually.of_forall fun x => (hcomp_eq x).symm)
  have hstep3 : (∫ p, g p ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1)))) =
      ∫ θ, (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f (r • θ.1)) ∂volume.toSphere := by
    rw [integral_prod g hg_int]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [g, Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul
        ((measurable_subtypeVal.pow_const (n - 1)).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        (fun a : ℝ => Real.toNNReal (a ^ (n - 1)) • f (a • θ.1))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul]
  rw [hstep1, hstep2, hstep3, integral_toSphere_eq hn]

private lemma unitBall_coord0_integral {n : ℕ} (hn : 3 ≤ n) {u a b : ℝ}
    (hu : 0 < u) (ha : 0 < a) (hab : a < b) :
    (kappa n)⁻¹ * ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (Ioc a b).indicator (fun _ => (1 : ℝ)) (|w.ofLp ⟨0, by omega⟩| / u) =
      ∫ t in Ioc a b, DtFn n t u := by
  let ψ : ℝ → ℝ := (Ioc a b).indicator (fun _ => (1 : ℝ))
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
  let B_vec : Set (Vec n) := {x : Vec n | sqNormVec x < 1}
  have hpre_ball : WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 = B_vec := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, B_vec, Set.mem_ofPred_eq,
      sqNormVec, innerVec]
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, x i * x i := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_; simp [Real.norm_eq_abs, sq]
    constructor
    · intro hlt; rw [← hsq]; nlinarith [norm_nonneg (WithLp.toLp 2 x)]
    · intro hlt; rw [← hsq] at hlt; nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  -- Pull back to `Vec n`, then via `sliceMeasEquiv e₀` to `ℝ × Vec d`
  have hB_meas : MeasurableSet B_vec := by
    rw [← hpre_ball]
    exact measurableSet_ball.preimage (PiLp.continuous_toLp 2 _).measurable
  have hstep1 : (∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ψ (|w.ofLp ⟨0, by omega⟩| / u)) =
      ∫ x in B_vec, ψ (|innerVec e₀.1.ofLp x| / u) := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator hB_meas,
      ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hcoord : innerVec e₀.1.ofLp x = x ⟨0, by omega⟩ := by
      simp only [innerVec, e₀]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [EuclideanSpace.single]
      · intro i _ hi; simp [EuclideanSpace.single, hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    by_cases hx : x ∈ B_vec
    · have hx' : WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rwa [← mem_preimage, hpre_ball]
      simp [indicator_of_mem hx, indicator_of_mem hx', hcoord]
    · have hx' : WithLp.toLp 2 x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rwa [← mem_preimage, hpre_ball]
      simp [indicator_of_notMem hx, indicator_of_notMem hx']
  -- Now pull back via `sliceMeasEquiv e₀` and apply Fubini
  let d := Module.finrank ℝ (orthSub e₀)
  have hd_eq : d = n - 1 := finrank_orthSub e₀
  have hd_pos : 1 ≤ d := by omega
  let F : ℝ × (Fin d → ℝ) → ℝ :=
    (sliceMeasEquiv e₀ ⁻¹' B_vec).indicator (fun p => ψ (|p.1| / u))
  have hpre_B_meas : MeasurableSet (sliceMeasEquiv e₀ ⁻¹' B_vec) :=
    (sliceMeasEquiv e₀).measurable hB_meas
  have hB_fin : volume (sliceMeasEquiv e₀ ⁻¹' B_vec) < ∞ := by
    rw [(sliceMeasEquiv_measurePreserving e₀).measure_preimage hB_meas.nullMeasurableSet,
      ← hpre_ball, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
        measurableSet_ball.nullMeasurableSet]
    exact measure_ball_lt_top
  have hF_int : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine Integrable.mono' ((integrable_indicator_iff hpre_B_meas).mpr
      (integrableOn_const (C := (1 : ℝ)) hB_fin.ne)) ?_ ?_
    · have hψ_meas : Measurable ψ := measurable_const.indicator measurableSet_Ioc
      exact ((hψ_meas.comp (measurable_fst.abs.div_const u)).indicator hpre_B_meas).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ sliceMeasEquiv e₀ ⁻¹' B_vec
      · simp only [F, indicator_of_mem hp, Real.norm_eq_abs, ψ]
        by_cases hmem : |p.1| / u ∈ Ioc a b
        · simp [indicator_of_mem hmem]
        · simp [indicator_of_notMem hmem]
      · simp [F, indicator_of_notMem hp]
  have hslice_vol : ∀ s : ℝ,
      volume.real {y : Fin d → ℝ | (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec} =
        (Ioo (-1 : ℝ) 1).indicator (fun r => kappa (n - 1) * (1 - r ^ 2) ^ (((n : ℝ) - 1) / 2)) s := by
    intro s
    have hmem_iff : ∀ y : Fin d → ℝ, (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec ↔
        s ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 < 1 := by
      intro y
      have hsq1 : sqNormVec (sliceMeasEquiv e₀ (s, y)) = ‖WithLp.toLp 2 (sliceMeasEquiv e₀ (s, y))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [sqNormVec, innerVec]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Real.norm_eq_abs, sq]
      have hsq2 : ‖WithLp.toLp 2 (sliceMeasEquiv e₀ (s, y))‖ ^ 2 = s ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
        have h := (sliceLinIso e₀).norm_map (WithLp.toLp 2 (s, WithLp.toLp 2 y))
        change ‖WithLp.toLp 2 (sliceMeasEquiv e₀ (s, y))‖ = ‖WithLp.toLp 2 (s, WithLp.toLp 2 y)‖ at h
        rw [h, WithLp.prod_norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs]
      simp only [mem_preimage, B_vec, Set.mem_ofPred_eq, hsq1, hsq2]
    by_cases hs : s ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hs]
      have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      let rad := Real.sqrt (1 - s ^ 2)
      have hrad_pos : 0 < rad := Real.sqrt_pos.mpr h1s
      have hset : {y : Fin d → ℝ | (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec} =
          WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rad := by
        ext y
        rw [Set.mem_ofPred_eq, hmem_iff y, mem_preimage, Metric.mem_ball, dist_zero_right]
        have hsq : rad ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s.le
        constructor
        · intro hlt; nlinarith [norm_nonneg (WithLp.toLp 2 y)]
        · intro hlt; nlinarith [norm_nonneg (WithLp.toLp 2 y)]
      rw [hset, measureReal_def,
        (PiLp.volume_preserving_toLp (Fin d)).measure_preimage measurableSet_ball.nullMeasurableSet,
        ← measureReal_def]
      have hball_scale : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rad =
          rad • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        ext z
        simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set]
        constructor
        · intro hz
          refine ⟨rad⁻¹ • z, ?_, by simp [hrad_pos.ne']⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrad_pos)]
          exact (inv_mul_lt_iff₀ hrad_pos).mpr (by linarith)
        · rintro ⟨w, hw, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos]
          nlinarith
      rw [hball_scale, measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos hrad_pos d), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hrad_pos.le d), ← measureReal_def,
        kappa_eq_volume_real_ball hd_pos, hd_eq]
      rw [mul_comm]
      congr 1
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← Real.rpow_natCast rad (n - 1), hcast, show rad = (1 - s ^ 2) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
        ← Real.rpow_mul h1s.le]
      congr 1; ring
    · rw [indicator_of_notMem hs]
      have hempty : {y : Fin d → ℝ | (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, hmem_iff y, mem_empty_iff_false, iff_false, not_lt]
        have hge : 1 ≤ s ^ 2 := by
          simp only [mem_Ioo, not_and_or, not_lt] at hs
          rcases hs with h1 | h2 <;> nlinarith
        nlinarith [sq_nonneg ‖WithLp.toLp 2 y‖]
      rw [hempty, measureReal_empty]
  have hstep2 : (∫ x in B_vec, ψ (|innerVec e₀.1.ofLp x| / u)) =
      ∫ s in Ioo (-1 : ℝ) 1, ψ (|s| / u) * (kappa (n - 1) * (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2)) := by
    rw [← integral_indicator hB_meas, ← (sliceMeasEquiv_measurePreserving e₀).integral_comp']
    have hcomp : (fun p => B_vec.indicator (fun x => ψ (|innerVec e₀.1.ofLp x| / u)) (sliceMeasEquiv e₀ p)) = F := by
      ext ⟨s, y⟩
      by_cases hp : (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec
      · have hpB : sliceMeasEquiv e₀ (s, y) ∈ B_vec := hp
        simp [F, indicator_of_mem hp, indicator_of_mem hpB, innerVec_sliceMeasEquiv]
      · have hpB : sliceMeasEquiv e₀ (s, y) ∉ B_vec := hp
        simp [F, indicator_of_notMem hp, indicator_of_notMem hpB]
    rw [hcomp, Measure.volume_eq_prod, integral_prod F hF_int]
    have hinner : ∀ s : ℝ, (∫ y, F (s, y)) =
        (Ioo (-1 : ℝ) 1).indicator (fun r => ψ (|r| / u) * (kappa (n - 1) * (1 - r ^ 2) ^ (((n : ℝ) - 1) / 2))) s := by
      intro s
      let S_s : Set (Fin d → ℝ) := {y | (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec}
      have hSs_meas : MeasurableSet S_s := hpre_B_meas.preimage (measurable_const.prodMk measurable_id)
      have hslice : (fun y => F (s, y)) = S_s.indicator (fun _ => ψ (|s| / u)) := by
        ext y; by_cases hy : y ∈ S_s
        · simp [F, indicator_of_mem hy, indicator_of_mem (show (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec from hy)]
        · simp [F, indicator_of_notMem hy, indicator_of_notMem (show (s, y) ∉ sliceMeasEquiv e₀ ⁻¹' B_vec from hy)]
      rw [hslice, integral_indicator_const _ hSs_meas, smul_eq_mul, mul_comm, hslice_vol s]
      by_cases hs : s ∈ Ioo (-1 : ℝ) 1
      · simp [indicator_of_mem hs]
      · simp [indicator_of_notMem hs]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Ioo]
  -- Split `Ioo (-1) 1` into `Ioo (-1) 0` and `Ioo 0 1` by evenness
  let g : ℝ → ℝ := fun s => ψ (|s| / u) * (kappa (n - 1) * (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2))
  have hg_int : IntegrableOn g (Ioo (-1 : ℝ) 1) volume := by
    have h1 := hF_int.integral_prod_left
    have heq : (Ioo (-1 : ℝ) 1).indicator g = fun s => ∫ y, F (s, y) := by
      ext s
      let S_s : Set (Fin d → ℝ) := {y | (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec}
      have hSs_meas : MeasurableSet S_s := hpre_B_meas.preimage (measurable_const.prodMk measurable_id)
      have hslice : (fun y => F (s, y)) = S_s.indicator (fun _ => ψ (|s| / u)) := by
        ext y; by_cases hy : y ∈ S_s
        · simp [F, indicator_of_mem hy, indicator_of_mem (show (s, y) ∈ sliceMeasEquiv e₀ ⁻¹' B_vec from hy)]
        · simp [F, indicator_of_notMem hy, indicator_of_notMem (show (s, y) ∉ sliceMeasEquiv e₀ ⁻¹' B_vec from hy)]
      rw [hslice, integral_indicator_const _ hSs_meas, smul_eq_mul, mul_comm, hslice_vol s]
      by_cases hs : s ∈ Ioo (-1 : ℝ) 1 <;> simp [g, indicator, hs]
    rw [← integrable_indicator_iff measurableSet_Ioo, heq]
    exact h1
  have hg_even : ∀ s, g (-s) = g s := fun s => by simp [g]
  have hstep3 : (∫ s in Ioo (-1 : ℝ) 1, g s) = 2 * ∫ s in Ioo (0 : ℝ) 1, g s := by
    have hunion : Ioo (-1 : ℝ) 0 ∪ Ico (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
      ext x; simp only [mem_union, mem_Ioo, mem_Ico]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      · rintro ⟨h1, h2⟩
        rcases lt_or_ge x 0 with hlt | hge
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hge, h2⟩
    have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ico (0 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico
      (hg_int.mono_set (fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
      (hg_int.mono_set (fun x hx => ⟨by linarith [hx.1], hx.2⟩)),
      setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    have hneg : (∫ s in Ioo (-1 : ℝ) 0, g s) = ∫ s in Ioo (0 : ℝ) 1, g s := by
      have hneg_mp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
        ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [← hpre]
      have h1 : (∫ s in Neg.neg ⁻¹' Ioo (0 : ℝ) 1, g s) =
          ∫ s in Neg.neg ⁻¹' Ioo (0 : ℝ) 1, g (-s) :=
        setIntegral_congr_fun (measurableSet_Ioo.preimage measurable_neg) fun s _ => (hg_even s).symm
      rw [h1]
      exact hneg_mp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioo 0 1)
    rw [hneg, two_mul]
  -- Change variable `s = u * t` on `Ioi 0`
  rw [hstep1, hstep2]
  change (kappa n)⁻¹ * (∫ s in Ioo (-1 : ℝ) 1, g s) = _
  rw [hstep3]
  have hIoo_to_Ioi : (∫ s in Ioo (0 : ℝ) 1, g s) =
      ∫ s in Ioi (0 : ℝ), ψ (s / u) * (kappa (n - 1) * (max 0 (1 - s ^ 2)) ^ (((n : ℝ) - 1) / 2)) := by
    have hzero : ∀ s ∈ Ioi (1 : ℝ),
        ψ (s / u) * (kappa (n - 1) * (max 0 (1 - s ^ 2)) ^ (((n : ℝ) - 1) / 2)) = 0 := by
      intro s (hs : 1 < s)
      have hle : 1 - s ^ 2 ≤ 0 := by nlinarith
      have hexp : ((n : ℝ) - 1) / 2 ≠ 0 := by
        have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
        linarith
      rw [max_eq_left hle, Real.zero_rpow hexp, mul_zero, mul_zero]
    have hIoc_eq : ∀ s ∈ Ioc (0 : ℝ) 1,
        ψ (s / u) * (kappa (n - 1) * (max 0 (1 - s ^ 2)) ^ (((n : ℝ) - 1) / 2)) = g s := by
      intro s hs
      have hge : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      simp only [g, abs_of_pos hs.1, max_eq_right hge]
    have hint_Ioc : IntegrableOn (fun s => ψ (s / u) * (kappa (n - 1) * (max 0 (1 - s ^ 2)) ^ (((n : ℝ) - 1) / 2)))
        (Ioc (0 : ℝ) 1) volume := by
      have h1 : IntegrableOn g (Ioo (0 : ℝ) 1) volume :=
        hg_int.mono_set (show Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 from fun x hx => ⟨by linarith [hx.1], hx.2⟩)
      have h2 : IntegrableOn (fun s => ψ (s / u) * (kappa (n - 1) * (max 0 (1 - s ^ 2)) ^ (((n : ℝ) - 1) / 2)))
          (Ioo (0 : ℝ) 1) volume :=
        h1.congr_fun (fun s hs => (hIoc_eq s ⟨hs.1, hs.2.le⟩).symm) measurableSet_Ioo
      exact h2.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hint_Ioi : IntegrableOn (fun s => ψ (s / u) * (kappa (n - 1) * (max 0 (1 - s ^ 2)) ^ (((n : ℝ) - 1) / 2)))
        (Ioi (1 : ℝ)) volume :=
      integrableOn_zero.congr_fun (fun s hs => (hzero s hs).symm) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
      setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero,
      setIntegral_congr_fun measurableSet_Ioc hIoc_eq, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  rw [hIoo_to_Ioi]
  have hsub := integral_comp_mul_left_Ioi
    (fun s => ψ (s / u) * (kappa (n - 1) * (max 0 (1 - s ^ 2)) ^ (((n : ℝ) - 1) / 2))) (0 : ℝ) hu
  simp only [mul_zero, smul_eq_mul] at hsub
  have hmul_sub : (∫ s in Ioi (0 : ℝ), ψ (s / u) * (kappa (n - 1) * (max 0 (1 - s ^ 2)) ^ (((n : ℝ) - 1) / 2))) =
      u * ∫ t in Ioi (0 : ℝ), ψ t * (kappa (n - 1) * (max 0 (1 - t ^ 2 * u ^ 2)) ^ (((n : ℝ) - 1) / 2)) := by
    have h1 := congrArg (fun z => u * z) hsub
    rw [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul] at h1
    rw [← h1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [mul_div_cancel_left₀ t hu.ne', mul_pow, mul_comm (u ^ 2) (t ^ 2)]
  rw [hmul_sub, ← mul_assoc, ← mul_assoc, ← integral_const_mul]
  have heq_Dt : (∫ t in Ioi (0 : ℝ), (kappa n)⁻¹ * 2 * u *
        (ψ t * (kappa (n - 1) * (max 0 (1 - t ^ 2 * u ^ 2)) ^ (((n : ℝ) - 1) / 2)))) =
      ∫ t in Ioi (0 : ℝ), (Ioc a b).indicator (fun r => DtFn n r u) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    by_cases ht : t ∈ Ioc a b
    · simp only [ψ, indicator_of_mem ht, DtFn, cConst]
      ring
    · simp [ψ, indicator_of_notMem ht]
  rw [heq_Dt, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc a b ⊆ Ioi (0 : ℝ) from fun x hx => lt_trans ha hx.1)]

private lemma mem_K_iff_gauge_le_one {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) (x : Vec n) :
    x ∈ K ↔ gauge K x ≤ 1 := by
  have hnhds : K ∈ 𝓝 (0 : Vec n) :=
    mem_interior_iff_mem_nhds.mp (symConvexBody_zero_mem_interior hK)
  have h := gauge_le_one_iff_mem_closure hK.convex hnhds (x := x)
  rw [(symConvexBody_closed hK).closure_eq] at h
  exact h.symm

private lemma sectionDensity_sphere_avg_Ioc {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : IsIsotropicBody K) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∫ t in Ioc a b, ∫ v, sectionDensity K v t ∂sphereProb n) =
      ∫ t in Ioc a b, (QVal K)⁻¹ * ∫ θ, DtFn n t (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n := by
  have : IsProbabilityMeasure (sphereProb n) := sphereProb_isProbabilityMeasure (by omega)
  have hHpos : 0 < HConst n := HConst_pos n
  have ha_pos : 0 < aConst n := aConst_pos n
  have hQpos : 0 < QVal K := Spherical.eq_iso_pos (by omega) hK
  have hQvol : QVal K = volume.real K / (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) :=
    Spherical.eq_iso_vol (by omega) hK
  let ψ : ℝ → ℝ := (Ioc a b).indicator (fun _ => (1 : ℝ))
  have hψ_meas : Measurable ψ := measurable_const.indicator measurableSet_Ioc
  -- Step 1: Fubini swap on `Ioc a b × sphere 0 1`
  have hfub1 : (∫ t in Ioc a b, ∫ v, sectionDensity K v t ∂sphereProb n) =
      ∫ v, (∫ t in Ioc a b, sectionDensity K v t) ∂sphereProb n := by
    have hsub : Ioc a b ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨lt_trans ha ht.1, lt_of_le_of_lt ht.2 hb⟩
    -- Joint measurability on `Ioc a b × sphere 0 1`
    have hjoint_meas : AEStronglyMeasurable
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => sectionDensity K p.2 p.1)
        ((volume.restrict (Ioc a b)).prod (sphereProb n)) := by
      let g : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
        fun p => if p.1 ∈ Ioo (0 : ℝ) 1 then sectionDensity K p.2 p.1 else 0
      have hg_meas : Measurable g := by
        let proj : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
            Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioo (0 : ℝ) 1 :=
          fun p => (p.2, ⟨if p.1 ∈ Ioo (0 : ℝ) 1 then p.1 else 1 / 2, by
            split_ifs with h
            · exact h
            · exact ⟨by norm_num, by norm_num⟩⟩)
        have hproj_meas : Measurable proj := by
          refine measurable_snd.prodMk (Measurable.subtype_mk ?_)
          exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst) measurable_fst measurable_const
        have hcomp : g = (Ioo (0 : ℝ) 1 ×ˢ univ).indicator
            (fun p => (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioo (0 : ℝ) 1 =>
              sectionDensity K q.1 q.2.1) (proj p)) := by
          ext ⟨t, v⟩
          by_cases ht : t ∈ Ioo (0 : ℝ) 1
          · simp only [g, proj, ht, ↓reduceIte,
              indicator_of_mem (show (t, v) ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨ht, mem_univ v⟩)]
          · simp only [g, ht, ↓reduceIte,
              indicator_of_notMem (show (t, v) ∉ Ioo (0 : ℝ) 1 ×ˢ univ from fun h => ht h.1)]
        rw [hcomp]
        exact ((sectionDensity_measurable_pair hn hK.body).comp hproj_meas).indicator
          (measurableSet_Ioo.prod MeasurableSet.univ)
      refine hg_meas.aestronglyMeasurable.congr ?_
      have hae : ∀ᵐ p ∂((volume.restrict (Ioc a b)).prod (sphereProb n)), p.1 ∈ Ioc a b :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with p hp
      have hp' : p.1 ∈ Ioo (0 : ℝ) 1 := hsub hp
      simp only [g, hp', ↓reduceIte]
    have hjoint_int : Integrable
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => sectionDensity K p.2 p.1)
        ((volume.restrict (Ioc a b)).prod (sphereProb n)) := by
      have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
        ⟨by simp [Real.volume_Ioc]⟩
      refine Integrable.of_bound hjoint_meas (n : ℝ) ?_
      have hae : ∀ᵐ p ∂((volume.restrict (Ioc a b)).prod (sphereProb n)), p.1 ∈ Ioc a b :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with p hp
      have ht0 : 0 ≤ p.1 := (lt_trans ha hp.1).le
      rw [Real.norm_eq_abs, abs_of_nonneg (sectionDensity_nonneg hn hK p.2 p.1)]
      exact (sectionDensity_le_central hn hK p.2 ht0).trans (centralVal_bounds hn hK p.2).2
    exact integral_integral_swap hjoint_int
  -- Step 2: Rewrite inner `t`-integral as `x ∈ K` integral, then swap `v` and `x`
  have hfub2 : (∫ v, (∫ t in Ioc a b, sectionDensity K v t) ∂sphereProb n) =
      (volume.real K)⁻¹ * ∫ x in K, (∫ v, ψ (|innerVec v.1.ofLp x| / HConst n) ∂sphereProb n) := by
    have hinner_v : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ t in Ioc a b, sectionDensity K v t) =
          (volume.real K)⁻¹ * ∫ x in K, ψ (|innerVec v.1.ofLp x| / HConst n) := by
      intro v
      have h := integral_indicator_K_abs_innerVec hK.body v hψ_meas
        (fun _ _ => ⟨1, fun t _ => by by_cases ht : t ∈ Ioc a b <;> simp [ψ, ht]⟩)
      rw [h]
      have heq : (∫ t in Ioi (0 : ℝ), ψ t * sectionDensity K v t) =
          ∫ t in Ioi (0 : ℝ), (Ioc a b).indicator (sectionDensity K v) t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        by_cases ht : t ∈ Ioc a b <;> simp [ψ, ht]
      rw [heq, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc a b ⊆ Ioi (0 : ℝ) from fun x hx => lt_trans ha hx.1)]
    simp_rw [hinner_v]
    rw [integral_const_mul]
    congr 1
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.body.compact.measure_lt_top⟩
    have hmeas_vx : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Vec n =>
        ψ (|innerVec p.1.1.ofLp p.2| / HConst n)) := by
      have hinner : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Vec n =>
          innerVec p.1.1.ofLp p.2) := by
        unfold innerVec
        refine Finset.measurable_sum Finset.univ fun i _ => ?_
        have h1 : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Vec n => p.1.1.ofLp i) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtypeVal).measurable.comp measurable_fst
        exact h1.mul ((measurable_pi_apply i).comp measurable_snd)
      exact hψ_meas.comp (hinner.abs.div_const (HConst n))
    have hint_vx : Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Vec n =>
        ψ (|innerVec p.1.1.ofLp p.2| / HConst n)) ((sphereProb n).prod (volume.restrict K)) := by
      refine Integrable.of_bound hmeas_vx.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
      by_cases hmem : |innerVec p.1.1.ofLp p.2| / HConst n ∈ Ioc a b <;> simp [ψ, hmem]
    exact integral_integral_swap hint_vx
  -- Step 3: Polar coordinates on `K`
  have hpolar : (volume.real K)⁻¹ * ∫ x in K, (∫ v, ψ (|innerVec v.1.ofLp x| / HConst n) ∂sphereProb n) =
      (QVal K)⁻¹ * ∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) *
        (∫ t in Ioc a b, DtFn n t (scaledGauge K θ / aConst n)) ∂sphereProb n := by
    let KE : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' K
    have hKE_meas : MeasurableSet KE :=
      (symConvexBody_measurableSet hK.body).preimage (PiLp.continuous_ofLp 2 _).measurable
    let F_E : EuclideanSpace ℝ (Fin n) → ℝ :=
      KE.indicator (fun x => ∫ v, ψ (|inner ℝ v.1 x| / HConst n) ∂sphereProb n)
    have hK_eq_FE : (∫ x in K, ∫ v, ψ (|innerVec v.1.ofLp x| / HConst n) ∂sphereProb n) =
        ∫ x : EuclideanSpace ℝ (Fin n), F_E x := by
      rw [← integral_indicator (symConvexBody_measurableSet hK.body),
        ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.integral_comp']
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
      by_cases hx : x ∈ K
      · have hxE : WithLp.toLp 2 x ∈ KE := hx
        simp only [F_E, indicator_of_mem hx, indicator_of_mem hxE]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [← innerVec_eq_inner]
      · have hxE : WithLp.toLp 2 x ∉ KE := hx
        simp [F_E, indicator_of_notMem hx, indicator_of_notMem hxE]
    have hFE_int : Integrable F_E volume := by
      have hKE_fin : volume KE < ∞ := by
        have hpre : WithLp.toLp 2 ⁻¹' KE = K := rfl
        rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hKE_meas.nullMeasurableSet, hpre]
        exact hK.body.compact.measure_lt_top
      have hsm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          ψ (|inner ℝ p.2.1 p.1| / HConst n)) := by
        have hcont_in : Continuous (fun p : EuclideanSpace ℝ (Fin n) ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => |inner ℝ p.2.1 p.1| / HConst n) := by
          have hc : Continuous (fun p : EuclideanSpace ℝ (Fin n) ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => inner ℝ p.2.1 p.1) :=
            continuous_inner.comp ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst)
          exact (hc.abs).div_const (HConst n)
        exact (hψ_meas.comp hcont_in.measurable).stronglyMeasurable
      refine Integrable.mono' ((integrable_indicator_iff hKE_meas).mpr
        (integrableOn_const (C := (1 : ℝ)) hKE_fin.ne))
        (hsm.integral_prod_right'.indicator hKE_meas).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ KE
      · simp only [F_E, indicator_of_mem hx, Real.norm_eq_abs]
        calc |∫ v, ψ (|inner ℝ v.1 x| / HConst n) ∂sphereProb n|
            ≤ ∫ v, |ψ (|inner ℝ v.1 x| / HConst n)| ∂sphereProb n := abs_integral_le_integral_abs
          _ ≤ ∫ _v, (1 : ℝ) ∂sphereProb n := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const 1) (Eventually.of_forall fun v => ?_)
              by_cases hmem : |inner ℝ v.1 x| / HConst n ∈ Ioc a b <;> simp [ψ, hmem]
          _ = 1 := by simp
      · simp [F_E, indicator_of_notMem hx]
    rw [hK_eq_FE, integral_polar_eq (by omega : 1 ≤ n) hFE_int, ← mul_assoc, ← integral_const_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    -- Evaluate the radial integral for fixed `θ`
    have hX_pos : 0 < scaledGauge K θ := lt_of_lt_of_le ha_pos (Spherical.scaledGauge_bounds hn hK θ).1
    have hg_pos : 0 < gauge K θ.1.ofLp := by
      have hsq : 0 < Real.sqrt ((n : ℝ) + 2) := by positivity
      unfold scaledGauge at hX_pos
      exact pos_of_mul_pos_right hX_pos hsq.le
    let R := (gauge K θ.1.ofLp)⁻¹
    have hR_pos : 0 < R := inv_pos.mpr hg_pos
    let Uθ := scaledGauge K θ / aConst n
    have hUθ_pos : 0 < Uθ := div_pos hX_pos ha_pos
    have hUθ_eq : Uθ = HConst n * gauge K θ.1.ofLp := by
      dsimp [Uθ]
      unfold scaledGauge
      rw [← aConst_mul_HConst n]
      field_simp [ha_pos.ne']
    have hR_div_H : R / HConst n = Uθ⁻¹ := by
      rw [hUθ_eq]
      dsimp [R]
      field_simp [hHpos.ne', hg_pos.ne']
    -- Identify `r • θ.1 ∈ KE ↔ r ≤ R` for `r > 0`
    have hmem_radial : ∀ r : ℝ, 0 < r → (r • θ.1 ∈ KE ↔ r ≤ R) := fun r hr => by
      change (r • θ.1).ofLp ∈ K ↔ r ≤ (gauge K θ.1.ofLp)⁻¹
      rw [mem_K_iff_gauge_le_one hK.body]
      have hsm : (r • θ.1).ofLp = r • θ.1.ofLp := rfl
      rw [hsm, gauge_smul_of_nonneg hr.le, smul_eq_mul, ← one_div, le_div_iff₀ hg_pos]
    -- Rewrite the radial integral using `hmem_radial` and rotational invariance
    have hrad_eq1 : (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F_E (r • θ.1)) =
        ∫ r in Ioo (0 : ℝ) R, r ^ (n - 1) * ∫ v, ψ (r * |v.1.ofLp ⟨0, by omega⟩| / HConst n) ∂sphereProb n := by
      have hfun : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) * F_E (r • θ.1) =
          (Iic R).indicator (fun r => r ^ (n - 1) *
            ∫ v, ψ (r * |v.1.ofLp ⟨0, by omega⟩| / HConst n) ∂sphereProb n) r := by
        intro r (hr : 0 < r)
        by_cases hle : r ≤ R
        · have hmem : r • θ.1 ∈ KE := (hmem_radial r hr).mpr hle
          simp only [F_E, indicator_of_mem hmem, indicator_of_mem (show r ∈ Iic R from hle)]
          congr 1
          have hrot := sphere_integral_inner_eq_coord0 (by omega : 1 ≤ n) θ
            (fun s => ψ (r * s / HConst n))
          rw [← hrot]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [inner_smul_right, abs_mul, abs_of_pos hr]
        · have hnmem : r • θ.1 ∉ KE := fun h => hle ((hmem_radial r hr).mp h)
          simp [F_E, indicator_of_notMem hnmem, indicator_of_notMem (show r ∉ Iic R from hle)]
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic,
        show Iic R ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) R from inter_comm _ _,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    -- Substitute `r = R * ρ` on `Ioo 0 R`
    have hrad_eq2 : (∫ r in Ioo (0 : ℝ) R, r ^ (n - 1) *
          ∫ v, ψ (r * |v.1.ofLp ⟨0, by omega⟩| / HConst n) ∂sphereProb n) =
        R ^ n * ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (n - 1) *
          ∫ v, ψ (ρ * |v.1.ofLp ⟨0, by omega⟩| / Uθ) ∂sphereProb n := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR_pos.le]
      have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun r => r ^ (n - 1) * ∫ v, ψ (r * |v.1.ofLp ⟨0, by omega⟩| / HConst n) ∂sphereProb n)
        (c := R) hR_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      have h1 := congrArg (fun z => R * z) hsub
      simp only [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1
      rw [← h1]
      have h2 : (∫ x in (0 : ℝ)..1, (R * x) ^ (n - 1) *
            ∫ v, ψ ((R * x) * |v.1.ofLp ⟨0, by omega⟩| / HConst n) ∂sphereProb n) =
          R ^ (n - 1) * ∫ x in (0 : ℝ)..1, x ^ (n - 1) *
            ∫ v, ψ (x * |v.1.ofLp ⟨0, by omega⟩| / Uθ) ∂sphereProb n := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [mul_pow, mul_assoc]
        congr 2
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        congr 1
        have harg : R * x * |v.1.ofLp ⟨0, by omega⟩| / HConst n =
            x * |v.1.ofLp ⟨0, by omega⟩| / Uθ := by
          rw [show R * x * |v.1.ofLp ⟨0, by omega⟩| / HConst n =
              (R / HConst n) * (x * |v.1.ofLp ⟨0, by omega⟩|) by ring, hR_div_H]
          ring
        rw [harg]
      rw [h2, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n),
        intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    -- Apply `integral_polar_eq` BACKWARD on `ball 0 1` to evaluate the `ρ`-integral!
    have hball_back : (n : ℝ) * ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (n - 1) *
          (∫ v, ψ (ρ * |v.1.ofLp ⟨0, by omega⟩| / Uθ) ∂sphereProb n) =
        ∫ t in Ioc a b, DtFn n t Uθ := by
      rw [← unitBall_coord0_integral hn hUθ_pos ha hab]
      let hB_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
          (fun w => ψ (|w.ofLp ⟨0, by omega⟩| / Uθ))
      have hhB_int : Integrable hB_fn volume := by
        have hball_int : Integrable
            ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ => (1 : ℝ))) volume :=
          (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
        refine Integrable.mono' hball_int ?_ ?_
        · have hm : Measurable (fun w : EuclideanSpace ℝ (Fin n) => ψ (|w.ofLp ⟨0, by omega⟩| / Uθ)) :=
            hψ_meas.comp (((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨0, by omega⟩).measurable.abs).div_const Uθ)
          exact (hm.indicator measurableSet_ball).aestronglyMeasurable
        · refine Eventually.of_forall fun w => ?_
          by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
          · simp only [hB_fn, indicator_of_mem hw, Real.norm_eq_abs]
            by_cases hmem : |w.ofLp ⟨0, by omega⟩| / Uθ ∈ Ioc a b <;> simp [ψ, hmem]
          · simp [hB_fn, indicator_of_notMem hw]
      have hpol := integral_polar_eq (by omega : 1 ≤ n) hhB_int
      rw [integral_indicator measurableSet_ball] at hpol
      rw [hpol]
      have hkap_ne : kappa n ≠ 0 := (kappa_pos (by omega)).ne'
      have hcancel : (kappa n)⁻¹ * ((n : ℝ) * kappa n) = (n : ℝ) := by field_simp
      rw [← mul_assoc, hcancel]
      congr 1
      -- Swap `ρ ∈ Ioo 0 1` and `v ~ sphereProb n`!
      have hinner_θ : ∀ θ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * hB_fn (r • θ'.1)) =
            ∫ r in Ioo (0 : ℝ) 1, r ^ (n - 1) * ψ (r * |θ'.1.ofLp ⟨0, by omega⟩| / Uθ) := by
        intro θ'
        have hfun : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) * hB_fn (r • θ'.1) =
            (Iio (1 : ℝ)).indicator (fun r => r ^ (n - 1) * ψ (r * |θ'.1.ofLp ⟨0, by omega⟩| / Uθ)) r := by
          intro r (hr : 0 < r)
          have hnorm : ‖r • θ'.1‖ = r := by simp [norm_smul, abs_of_pos hr]
          by_cases hr1 : r < 1
          · have hmem : r • θ'.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
              simp [Metric.mem_ball, dist_zero_right, hnorm, hr1]
            simp only [hB_fn, indicator_of_mem hmem, indicator_of_mem (show r ∈ Iio (1 : ℝ) from hr1)]
            congr 2
            change |r * θ'.1.ofLp ⟨0, by omega⟩| / Uθ = r * |θ'.1.ofLp ⟨0, by omega⟩| / Uθ
            rw [abs_mul, abs_of_pos hr]
          · have hnmem : r • θ'.1 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
              simp [Metric.mem_ball, dist_zero_right, hnorm, hr1]
            simp [hB_fn, indicator_of_notMem hnmem, indicator_of_notMem (show r ∉ Iio (1 : ℝ) from hr1)]
        rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio,
          show Iio (1 : ℝ) ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 from inter_comm _ _]
      simp_rw [hinner_θ]
      -- Now swap `v` and `ρ` on `sphereProb n × Ioo 0 1`
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by simp [Real.volume_Ioo]⟩
      have hmeas_ρv : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          p.1 ^ (n - 1) * ψ (p.1 * |p.2.1.ofLp ⟨0, by omega⟩| / Uθ)) := by
        have hv0 : Measurable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
            |p.2.1.ofLp ⟨0, by omega⟩|) :=
          (((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨0, by omega⟩).comp
            continuous_subtypeVal).measurable.comp measurable_snd).abs
        exact (measurable_fst.pow_const _).mul (hψ_meas.comp ((measurable_fst.mul hv0).div_const Uθ))
      have hint_ρv : Integrable (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          p.1 ^ (n - 1) * ψ (p.1 * |p.2.1.ofLp ⟨0, by omega⟩| / Uθ))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (sphereProb n)) := by
        refine Integrable.of_bound hmeas_ρv.aestronglyMeasurable 1 ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with p hp
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hp.1.le _)]
        have h1 : p.1 ^ (n - 1) ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
        have h2 : |ψ (p.1 * |p.2.1.ofLp ⟨0, by omega⟩| / Uθ)| ≤ 1 := by
          by_cases hmem : p.1 * |p.2.1.ofLp ⟨0, by omega⟩| / Uθ ∈ Ioc a b <;> simp [ψ, hmem]
        nlinarith [pow_nonneg hp.1.le (n - 1), abs_nonneg (ψ (p.1 * |p.2.1.ofLp ⟨0, by omega⟩| / Uθ))]
      have hswap := integral_integral_swap
        (f := fun ρ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =>
          ρ ^ (n - 1) * ψ (ρ * |v.1.ofLp ⟨0, by omega⟩| / Uθ)) hint_ρv
      rw [← hswap]
      refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
      rw [integral_const_mul]
    -- Combine constants!
    dsimp only
    rw [hrad_eq1, hrad_eq2]
    have hcoeff : (volume.real K)⁻¹ * ((n : ℝ) * kappa n) * R ^ n =
        (QVal K)⁻¹ * (scaledGauge K θ) ^ (-(n : ℝ)) * (n : ℝ) := by
      have hR_eq : R = Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ := by
        dsimp [R]; unfold scaledGauge
        have hsq : Real.sqrt ((n : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hg_pos.ne']
      have hRn : R ^ n = ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * (scaledGauge K θ) ^ (-(n : ℝ)) := by
        rw [hR_eq, div_pow, ← Real.rpow_natCast (Real.sqrt ((n : ℝ) + 2)) n,
          Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          show ((1 : ℝ) / 2) * (n : ℝ) = (n : ℝ) / 2 by ring,
          div_eq_mul_inv, Real.rpow_neg hX_pos.le, Real.rpow_natCast]
      have hvolK : volume.real K = QVal K * (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) := by
        rw [hQvol, div_mul_cancel₀]
        exact mul_ne_zero (by positivity) (kappa_pos (by omega)).ne'
      rw [hvolK, hRn]
      have h1 : ((n : ℝ) + 2) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
      have h2 : kappa n ≠ 0 := (kappa_pos (by omega)).ne'
      have h3 : QVal K ≠ 0 := hQpos.ne'
      field_simp
    calc (volume.real K)⁻¹ * ((n : ℝ) * kappa n) *
          (R ^ n * ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (n - 1) *
            ∫ v, ψ (ρ * |v.1.ofLp ⟨0, by omega⟩| / Uθ) ∂sphereProb n)
        = ((volume.real K)⁻¹ * ((n : ℝ) * kappa n) * R ^ n) *
            ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (n - 1) *
              ∫ v, ψ (ρ * |v.1.ofLp ⟨0, by omega⟩| / Uθ) ∂sphereProb n := by ring
      _ = ((QVal K)⁻¹ * (scaledGauge K θ) ^ (-(n : ℝ))) *
            ((n : ℝ) * ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (n - 1) *
              ∫ v, ψ (ρ * |v.1.ofLp ⟨0, by omega⟩| / Uθ) ∂sphereProb n) := by
            rw [hcoeff]; ring
      _ = (QVal K)⁻¹ * ((scaledGauge K θ) ^ (-(n : ℝ)) * ∫ t in Ioc a b, DtFn n t Uθ) := by
            rw [hball_back]; ring
  -- Step 4: Swap `θ` and `t` on RHS
  have hfub_rhs : (QVal K)⁻¹ * ∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) *
        (∫ t in Ioc a b, DtFn n t (scaledGauge K θ / aConst n)) ∂sphereProb n =
      ∫ t in Ioc a b, (QVal K)⁻¹ * ∫ θ, DtFn n t (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n := by
    rw [integral_const_mul]
    congr 1
    have hpull : ∀ θ, (scaledGauge K θ) ^ (-(n : ℝ)) *
          (∫ t in Ioc a b, DtFn n t (scaledGauge K θ / aConst n)) =
        ∫ t in Ioc a b, DtFn n t (scaledGauge K θ / aConst n) * (scaledGauge K θ) ^ (-(n : ℝ)) := by
      intro θ
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => mul_comm _ _
    simp_rw [hpull]
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
    have hX_meas : AEStronglyMeasurable (scaledGauge K) (sphereProb n) :=
      (Spherical.scaledGauge_integrable hn hK).1.aestronglyMeasurable
    have hF_meas : AEStronglyMeasurable
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
          DtFn n p.2 (scaledGauge K p.1 / aConst n) * (scaledGauge K p.1) ^ (-(n : ℝ)))
        ((sphereProb n).prod (volume.restrict (Ioc a b))) := by
      have hX_fst : AEStronglyMeasurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
          scaledGauge K p.1) ((sphereProb n).prod (volume.restrict (Ioc a b))) :=
        hX_meas.comp_fst
      have ht_snd : AEStronglyMeasurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ => p.2)
          ((sphereProb n).prod (volume.restrict (Ioc a b))) :=
        measurable_snd.aestronglyMeasurable
      have hU_fst : AEStronglyMeasurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
          scaledGauge K p.1 / aConst n) ((sphereProb n).prod (volume.restrict (Ioc a b))) :=
        (continuous_id.div_const (aConst n)).comp_aestronglyMeasurable hX_fst
      have hcont_dt : Continuous (fun q : ℝ × ℝ => DtFn n q.1 q.2) := by
        unfold DtFn
        have hc1 : Continuous (fun q : ℝ × ℝ => cConst n * q.2) := by fun_prop
        have hc2 : Continuous (fun q : ℝ × ℝ => max (0 : ℝ) (1 - q.1 ^ 2 * q.2 ^ 2)) := by fun_prop
        have hc3 : Continuous (fun q : ℝ × ℝ => (max (0 : ℝ) (1 - q.1 ^ 2 * q.2 ^ 2)) ^ (((n : ℝ) - 1) / 2)) :=
          hc2.rpow_const (fun _ => Or.inr (by
            have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
            linarith))
        exact hc1.mul hc3
      have hdt_meas := hcont_dt.comp_aestronglyMeasurable (ht_snd.prodMk hU_fst)
      have hpow_meas : AEStronglyMeasurable
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
            (scaledGauge K p.1) ^ (-(n : ℝ)))
          ((sphereProb n).prod (volume.restrict (Ioc a b))) :=
        (Spherical.scaledGauge_integrable hn hK).2.1.aestronglyMeasurable.comp_fst
      exact hdt_meas.mul hpow_meas
    have hF_int : Integrable
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
          DtFn n p.2 (scaledGauge K p.1 / aConst n) * (scaledGauge K p.1) ^ (-(n : ℝ)))
        ((sphereProb n).prod (volume.restrict (Ioc a b))) := by
      let M : ℝ := cConst n * (HConst n / Real.sqrt 3) * (aConst n) ^ (-(n : ℝ))
      refine Integrable.of_bound hF_meas M (Eventually.of_forall fun p => ?_)
      have hbd := Spherical.scaledGauge_bounds hn hK p.1
      have hX_pos : 0 < scaledGauge K p.1 := lt_of_lt_of_le ha_pos hbd.1
      have hU_le : scaledGauge K p.1 / aConst n ≤ HConst n / Real.sqrt 3 := by
        rw [div_le_iff₀ ha_pos]
        linarith [hbd.2]
      have hU_nn : 0 ≤ scaledGauge K p.1 / aConst n := div_nonneg hX_pos.le ha_pos.le
      have hc_nn : 0 ≤ cConst n := by
        unfold cConst
        exact div_nonneg (mul_nonneg zero_le_two (kappa_pos (by omega)).le) (kappa_pos (by omega)).le
      have hmax_le : (max (0 : ℝ) (1 - p.2 ^ 2 * (scaledGauge K p.1 / aConst n) ^ 2)) ^ (((n : ℝ) - 1) / 2) ≤ 1 := by
        have h1 : max (0 : ℝ) (1 - p.2 ^ 2 * (scaledGauge K p.1 / aConst n) ^ 2) ≤ 1 :=
          max_le zero_le_one (by nlinarith [sq_nonneg p.2, sq_nonneg (scaledGauge K p.1 / aConst n)])
        exact Real.rpow_le_one (le_max_left _ _) h1 (by
          have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
          linarith)
      have hpow_le : (scaledGauge K p.1) ^ (-(n : ℝ)) ≤ (aConst n) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg hX_pos.le, Real.rpow_neg ha_pos.le,
          inv_le_inv₀ (Real.rpow_pos_of_pos hX_pos _) (Real.rpow_pos_of_pos ha_pos _)]
        exact Real.rpow_le_rpow ha_pos.le hbd.1 (Nat.cast_nonneg n)
      have hdt_nn : 0 ≤ DtFn n p.2 (scaledGauge K p.1 / aConst n) := by
        unfold DtFn
        exact mul_nonneg (mul_nonneg hc_nn hU_nn) (Real.rpow_nonneg (le_max_left _ _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdt_nn (Real.rpow_nonneg hX_pos.le _))]
      have hdt_le : DtFn n p.2 (scaledGauge K p.1 / aConst n) ≤ cConst n * (HConst n / Real.sqrt 3) := by
        unfold DtFn
        calc cConst n * (scaledGauge K p.1 / aConst n) *
              (max 0 (1 - p.2 ^ 2 * (scaledGauge K p.1 / aConst n) ^ 2)) ^ (((n : ℝ) - 1) / 2)
            ≤ cConst n * (scaledGauge K p.1 / aConst n) * 1 :=
              mul_le_mul_of_nonneg_left hmax_le (mul_nonneg hc_nn hU_nn)
          _ ≤ cConst n * (HConst n / Real.sqrt 3) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hU_le hc_nn
      exact mul_le_mul hdt_le hpow_le (Real.rpow_nonneg hX_pos.le _) (mul_nonneg hc_nn (by positivity))
    exact integral_integral_swap hF_int
  rw [hfub1, hfub2, hpolar, hfub_rhs]

theorem sectionDensity_sphere_avg {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∫ v, sectionDensity K v t ∂sphereProb n) =
      (QVal K)⁻¹ * ∫ θ, DtFn n t (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n := by
  have : IsProbabilityMeasure (sphereProb n) := sphereProb_isProbabilityMeasure (by omega)
  have ha_pos : 0 < aConst n := aConst_pos n
  let LHS : ℝ → ℝ := fun s => ∫ v, sectionDensity K v s ∂sphereProb n
  let RHS : ℝ → ℝ := fun s => (QVal K)⁻¹ * ∫ θ, DtFn n s (scaledGauge K θ / aConst n) *
    (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n
  -- Left-continuity of `LHS` at `t` by Dominated Convergence
  have hLHS_left : Tendsto LHS (𝓝[<] t) (𝓝 (LHS t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (n : ℝ)) ?_ ?_
      (integrable_const (n : ℝ)) ?_
    · filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
      exact (sectionDensity_measurable_v hn hK.body hs.1.le).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
      refine Eventually.of_forall fun v => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sectionDensity_nonneg hn hK v s)]
      exact (sectionDensity_le_central hn hK v hs.1.le).trans (centralVal_bounds hn hK v).2
    · refine Eventually.of_forall fun v => sectionDensity_tendsto_nhdsWithin_Iio hn hK.body v ht0
  -- Continuity (hence left-continuity) of `RHS` at `t` by Dominated Convergence
  have hRHS_left : Tendsto RHS (𝓝[<] t) (𝓝 (RHS t)) := by
    let M : ℝ := cConst n * (HConst n / Real.sqrt 3) * (aConst n) ^ (-(n : ℝ))
    have hc_nn : 0 ≤ cConst n := by
      unfold cConst
      exact div_nonneg (mul_nonneg zero_le_two (kappa_pos (by omega)).le) (kappa_pos (by omega)).le
    have hX_meas : AEStronglyMeasurable (scaledGauge K) (sphereProb n) :=
      (Spherical.scaledGauge_integrable hn hK).1.aestronglyMeasurable
    have hint_lim : Tendsto (fun s => ∫ θ, DtFn n s (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n) (𝓝[<] t)
        (𝓝 (∫ θ, DtFn n t (scaledGauge K θ / aConst n) *
          (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
        (integrable_const M) ?_
      · refine Eventually.of_forall fun s => ?_
        have hcont_u : Continuous (fun u : ℝ => DtFn n s u) := by
          unfold DtFn
          have hc1 : Continuous (fun u : ℝ => cConst n * u) := by fun_prop
          have hc2 : Continuous (fun u : ℝ => max (0 : ℝ) (1 - s ^ 2 * u ^ 2)) := by fun_prop
          exact hc1.mul (hc2.rpow_const fun _ => Or.inr (by
            have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
            linarith))
        exact (hcont_u.comp_aestronglyMeasurable ((continuous_id.div_const (aConst n)).comp_aestronglyMeasurable hX_meas)).mul
          (Spherical.scaledGauge_integrable hn hK).2.1.aestronglyMeasurable
      · refine Eventually.of_forall fun s => Eventually.of_forall fun θ => ?_
        have hbd := Spherical.scaledGauge_bounds hn hK θ
        have hX_pos : 0 < scaledGauge K θ := lt_of_lt_of_le ha_pos hbd.1
        have hU_le : scaledGauge K θ / aConst n ≤ HConst n / Real.sqrt 3 := by
          rw [div_le_iff₀ ha_pos]; linarith [hbd.2]
        have hU_nn : 0 ≤ scaledGauge K θ / aConst n := div_nonneg hX_pos.le ha_pos.le
        have hmax_le : (max (0 : ℝ) (1 - s ^ 2 * (scaledGauge K θ / aConst n) ^ 2)) ^ (((n : ℝ) - 1) / 2) ≤ 1 := by
          have h1 : max (0 : ℝ) (1 - s ^ 2 * (scaledGauge K θ / aConst n) ^ 2) ≤ 1 :=
            max_le zero_le_one (by nlinarith [sq_nonneg s, sq_nonneg (scaledGauge K θ / aConst n)])
          exact Real.rpow_le_one (le_max_left _ _) h1 (by
            have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
            linarith)
        have hpow_le : (scaledGauge K θ) ^ (-(n : ℝ)) ≤ (aConst n) ^ (-(n : ℝ)) := by
          rw [Real.rpow_neg hX_pos.le, Real.rpow_neg ha_pos.le,
            inv_le_inv₀ (Real.rpow_pos_of_pos hX_pos _) (Real.rpow_pos_of_pos ha_pos _)]
          exact Real.rpow_le_rpow ha_pos.le hbd.1 (Nat.cast_nonneg n)
        have hdt_nn : 0 ≤ DtFn n s (scaledGauge K θ / aConst n) := by
          unfold DtFn
          exact mul_nonneg (mul_nonneg hc_nn hU_nn) (Real.rpow_nonneg (le_max_left _ _) _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdt_nn (Real.rpow_nonneg hX_pos.le _))]
        have hdt_le : DtFn n s (scaledGauge K θ / aConst n) ≤ cConst n * (HConst n / Real.sqrt 3) := by
          unfold DtFn
          calc cConst n * (scaledGauge K θ / aConst n) *
                (max 0 (1 - s ^ 2 * (scaledGauge K θ / aConst n) ^ 2)) ^ (((n : ℝ) - 1) / 2)
              ≤ cConst n * (scaledGauge K θ / aConst n) * 1 :=
                mul_le_mul_of_nonneg_left hmax_le (mul_nonneg hc_nn hU_nn)
            _ ≤ cConst n * (HConst n / Real.sqrt 3) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left hU_le hc_nn
        exact mul_le_mul hdt_le hpow_le (Real.rpow_nonneg hX_pos.le _)
          (mul_nonneg hc_nn (div_nonneg (HConst_pos n).le (Real.sqrt_nonneg 3)))
      · refine Eventually.of_forall fun θ => ?_
        have hcont_s : Continuous (fun s : ℝ => DtFn n s (scaledGauge K θ / aConst n) *
            (scaledGauge K θ) ^ (-(n : ℝ))) := by
          unfold DtFn
          have hc2 : Continuous (fun s : ℝ => max (0 : ℝ) (1 - s ^ 2 * (scaledGauge K θ / aConst n) ^ 2)) := by
            fun_prop
          exact (continuous_const.mul (hc2.rpow_const fun _ => Or.inr (by
            have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
            linarith))).mul continuous_const
        exact tendsto_nhdsWithin_of_tendsto_nhds hcont_s.continuousAt.tendsto
    exact tendsto_const_nhds.mul hint_lim
  -- Compare left averages on `Ioc (t - h_k) t` as `k → ∞`
  let h : ℕ → ℝ := fun k => min (t / 2) (1 / ((k : ℝ) + 2))
  have hh_pos : ∀ k, 0 < h k := fun k => lt_min (half_pos ht0) (by positivity)
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmin := (tendsto_const_nhds (x := t / 2)).min hinv
    rwa [min_eq_right (half_pos ht0).le] at hmin
  have hLHS_int : ∀ a < t, IntegrableOn LHS (Ioc a t) volume := by
    intro a hat
    -- Only need `a ∈ (0, t)` for `tendsto_avg_Ioc_left`! Wait: `tendsto_avg_Ioc_left` asks `∀ a < t`,
    -- actually `LHS` is bounded by `n` on `Ioc a t` and measurable on `Ioo 0 1`!
    -- Even easier: `LHS` is antitone on `Ici 0` and `0` on `Iio 0`, hence measurable everywhere!
    have hLHS_anti : AntitoneOn LHS (Ici (0 : ℝ)) := fun s₁ hs₁ s₂ hs₂ hle =>
      integral_mono (sectionDensity_integrable hn hK hs₂) (sectionDensity_integrable hn hK hs₁)
        (fun v => sectionDensity_antitoneOn hn hK.body v hs₁ hs₂ hle)
    have hLHS_zero : ∀ s < 0, LHS s = 0 := fun s hs => by
      simp [LHS, sectionDensity, not_le.mpr hs]
    have hLHS_meas : Measurable LHS := by
      have heq : LHS = (Ici (0 : ℝ)).indicator (fun s => LHS (max s 0)) := by
        ext s
        by_cases hs : 0 ≤ s
        · simp [indicator_of_mem (show s ∈ Ici (0 : ℝ) from hs), max_eq_left hs]
        · push Not at hs
          rw [indicator_of_notMem (show s ∉ Ici (0 : ℝ) from not_le.mpr hs), hLHS_zero s hs]
      have hanti_all : Antitone (fun s => LHS (max s 0)) := fun s₁ s₂ hle =>
        hLHS_anti (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hle)
      rw [heq]
      exact hanti_all.measurable.indicator measurableSet_Ici
    have : IsFiniteMeasure (volume.restrict (Ioc a t)) := ⟨by simp [Real.volume_Ioc]⟩
    refine Integrable.of_bound hLHS_meas.aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun s => ?_)
    by_cases hs : 0 ≤ s
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun v => sectionDensity_nonneg hn hK v s)]
      calc LHS s ≤ ∫ _v, (n : ℝ) ∂sphereProb n :=
            integral_mono (sectionDensity_integrable hn hK hs) (integrable_const _)
              (fun v => (sectionDensity_le_central hn hK v hs).trans (centralVal_bounds hn hK v).2)
        _ = (n : ℝ) := by simp
    · push Not at hs
      rw [hLHS_zero s hs, norm_zero]
      positivity
  have hRHS_int : ∀ a < t, IntegrableOn RHS (Ioc a t) volume := by
    intro a _
    -- `RHS` is continuous on `ℝ`!
    have hRHS_cont : Continuous RHS := by
      let M : ℝ := cConst n * (HConst n / Real.sqrt 3) * (aConst n) ^ (-(n : ℝ))
      have hc_nn : 0 ≤ cConst n := by
        unfold cConst
        exact div_nonneg (mul_nonneg zero_le_two (kappa_pos (by omega)).le) (kappa_pos (by omega)).le
      have hX_meas : AEStronglyMeasurable (scaledGauge K) (sphereProb n) :=
        (Spherical.scaledGauge_integrable hn hK).1.aestronglyMeasurable
      refine continuous_const.mul (continuous_of_dominated (bound := fun _ => M) ?_ ?_
        (integrable_const M) ?_)
      · intro s
        have hcont_u : Continuous (fun u : ℝ => DtFn n s u) := by
          unfold DtFn
          have hc1 : Continuous (fun u : ℝ => cConst n * u) := by fun_prop
          have hc2 : Continuous (fun u : ℝ => max (0 : ℝ) (1 - s ^ 2 * u ^ 2)) := by fun_prop
          exact hc1.mul (hc2.rpow_const fun _ => Or.inr (by
            have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
            linarith))
        exact (hcont_u.comp_aestronglyMeasurable ((continuous_id.div_const (aConst n)).comp_aestronglyMeasurable hX_meas)).mul
          (Spherical.scaledGauge_integrable hn hK).2.1.aestronglyMeasurable
      · intro s
        refine Eventually.of_forall fun θ => ?_
        have hbd := Spherical.scaledGauge_bounds hn hK θ
        have hX_pos : 0 < scaledGauge K θ := lt_of_lt_of_le ha_pos hbd.1
        have hU_le : scaledGauge K θ / aConst n ≤ HConst n / Real.sqrt 3 := by
          rw [div_le_iff₀ ha_pos]; linarith [hbd.2]
        have hU_nn : 0 ≤ scaledGauge K θ / aConst n := div_nonneg hX_pos.le ha_pos.le
        have hmax_le : (max (0 : ℝ) (1 - s ^ 2 * (scaledGauge K θ / aConst n) ^ 2)) ^ (((n : ℝ) - 1) / 2) ≤ 1 := by
          have h1 : max (0 : ℝ) (1 - s ^ 2 * (scaledGauge K θ / aConst n) ^ 2) ≤ 1 :=
            max_le zero_le_one (by nlinarith [sq_nonneg s, sq_nonneg (scaledGauge K θ / aConst n)])
          exact Real.rpow_le_one (le_max_left _ _) h1 (by
            have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
            linarith)
        have hpow_le : (scaledGauge K θ) ^ (-(n : ℝ)) ≤ (aConst n) ^ (-(n : ℝ)) := by
          rw [Real.rpow_neg hX_pos.le, Real.rpow_neg ha_pos.le,
            inv_le_inv₀ (Real.rpow_pos_of_pos hX_pos _) (Real.rpow_pos_of_pos ha_pos _)]
          exact Real.rpow_le_rpow ha_pos.le hbd.1 (Nat.cast_nonneg n)
        have hdt_nn : 0 ≤ DtFn n s (scaledGauge K θ / aConst n) := by
          unfold DtFn
          exact mul_nonneg (mul_nonneg hc_nn hU_nn) (Real.rpow_nonneg (le_max_left _ _) _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdt_nn (Real.rpow_nonneg hX_pos.le _))]
        have hdt_le : DtFn n s (scaledGauge K θ / aConst n) ≤ cConst n * (HConst n / Real.sqrt 3) := by
          unfold DtFn
          calc cConst n * (scaledGauge K θ / aConst n) *
                (max 0 (1 - s ^ 2 * (scaledGauge K θ / aConst n) ^ 2)) ^ (((n : ℝ) - 1) / 2)
              ≤ cConst n * (scaledGauge K θ / aConst n) * 1 :=
                mul_le_mul_of_nonneg_left hmax_le (mul_nonneg hc_nn hU_nn)
            _ ≤ cConst n * (HConst n / Real.sqrt 3) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left hU_le hc_nn
        exact mul_le_mul hdt_le hpow_le (Real.rpow_nonneg hX_pos.le _)
          (mul_nonneg hc_nn (div_nonneg (HConst_pos n).le (Real.sqrt_nonneg 3)))
      · refine Eventually.of_forall fun θ => ?_
        unfold DtFn
        have hc2 : Continuous (fun s : ℝ => max (0 : ℝ) (1 - s ^ 2 * (scaledGauge K θ / aConst n) ^ 2)) := by
          fun_prop
        exact (continuous_const.mul (hc2.rpow_const fun _ => Or.inr (by
          have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
          linarith))).mul continuous_const
    exact hRHS_cont.integrableOn_Ioc
  have havg_L := tendsto_avg_Ioc_left hLHS_left hLHS_int hh_pos hh_lim
  have havg_R := tendsto_avg_Ioc_left hRHS_left hRHS_int hh_pos hh_lim
  have havg_eq : ∀ k, (h k)⁻¹ * (∫ s in Ioc (t - h k) t, LHS s) =
      (h k)⁻¹ * ∫ s in Ioc (t - h k) t, RHS s := fun k => by
    congr 1
    have ha_pos' : 0 < t - h k := by linarith [min_le_left (t / 2) (1 / ((k : ℝ) + 2))]
    exact sectionDensity_sphere_avg_Ioc hn hK ha_pos' (by linarith [hh_pos k]) ht1
  simp_rw [havg_eq] at havg_L
  exact tendsto_nhds_unique havg_L havg_R

/-! ### Polynomial moments `polyM` and crossing lemma -/

private lemma beta_integral_nat (a b : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b) =
      (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) / (Nat.factorial (a + b + 1) : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have hne : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp
  | succ b ih =>
    let F : ℝ → ℝ := fun x => x ^ (a + 1) / ((a : ℝ) + 1) * (1 - x) ^ (b + 1)
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (x ^ a * (1 - x) ^ (b + 1) -
          (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (x ^ (a + 1) * (1 - x) ^ b)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => y ^ (a + 1) / ((a : ℝ) + 1)) (x ^ a) x := by
        have h := (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)
        convert h using 1
        have ha : ((a : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
      have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (b + 1)) (-((b : ℝ) + 1) * (1 - x) ^ b) x := by
        have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        have h := hsub.pow (b + 1)
        convert h using 1
        push_cast
        ring
      convert h1.mul h2 using 1
      ring
    have hc1 : Continuous (fun x : ℝ => x ^ a * (1 - x) ^ (b + 1)) := by fun_prop
    have hc2 : Continuous (fun x : ℝ => (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (x ^ (a + 1) * (1 - x) ^ b)) := by
      fun_prop
    have h0 : (∫ x in (0 : ℝ)..1, (x ^ a * (1 - x) ^ (b + 1) -
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (x ^ (a + 1) * (1 - x) ^ b))) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hc1.sub hc2).intervalIntegrable _ _)]
      simp [F]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at h0
    have heq : (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1)) =
        (((b : ℝ) + 1) / ((a : ℝ) + 1)) * (∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b) := by
      linarith
    rw [heq, ih (a + 1)]
    have hadd : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hadd, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp

private lemma integral_polyM {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (z : ℝ) :
    (∫ x in (0 : ℝ)..1, x ^ i * (1 - x + z * x) ^ (n - 1)) = polyM n i z := by
  have hexp : ∀ x : ℝ, x ^ i * (1 - x + z * x) ^ (n - 1) =
      ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * z ^ j * (x ^ (j + i) * (1 - x) ^ (n - 1 - j)) := by
    intro x
    have h1 : (1 - x + z * x) ^ (n - 1) = (z * x + (1 - x)) ^ (n - 1) := by ring
    rw [h1, add_pow, Nat.sub_add_cancel hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, pow_add]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous (fun x : ℝ => ((n - 1).choose j : ℝ) * z ^ j *
      (x ^ (j + i) * (1 - x) ^ (n - 1 - j)))).intervalIntegrable _ _)]
  unfold polyM
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  rw [intervalIntegral.integral_const_mul, beta_integral_nat]
  have hsum_eq : j + i + (n - 1 - j) + 1 = n + i := by omega
  rw [hsum_eq, Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n - 1)]
  have hdvd : j.factorial * (n - 1 - j).factorial ∣ (n - 1).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial (by omega : j ≤ n - 1)
  rw [Nat.cast_div hdvd (by positivity), Nat.cast_mul]
  have h1 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h2 : (Nat.factorial (n - 1 - j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (Nat.factorial (n + i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private lemma polyM_zero_pos {n : ℕ} (hn : 3 ≤ n) {z : ℝ} (hz0 : 0 ≤ z) :
    0 < polyM n 0 z := by
  unfold polyM
  refine mul_pos (by positivity) ?_
  have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hterm0 : (0 : ℝ) < ((Nat.factorial (0 + 0) : ℝ) / (Nat.factorial 0 : ℝ)) * z ^ 0 := by
    simp
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨0, h0, hterm0⟩

private lemma polyM_zero_lt_one {n : ℕ} (hn : 3 ≤ n) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    polyM n 0 z < 1 := by
  unfold polyM
  have hfac : ((Nat.factorial (n - 1) : ℝ) / (Nat.factorial (n + 0) : ℝ)) = 1 / (n : ℝ) := by
    rw [add_zero]
    have h : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h, Nat.factorial_succ]
    push_cast
    have hne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hsub]
    field_simp
  rw [hfac]
  have hsum_lt : ∑ j ∈ Finset.range n, ((Nat.factorial (j + 0) : ℝ) / (Nat.factorial j : ℝ)) * z ^ j < n := by
    have hterm : ∀ j ∈ Finset.range n,
        ((Nat.factorial (j + 0) : ℝ) / (Nat.factorial j : ℝ)) * z ^ j = z ^ j := by
      intro j _
      rw [add_zero, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul]
    rw [Finset.sum_congr rfl hterm]
    calc ∑ j ∈ Finset.range n, z ^ j
        < ∑ _j ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_lt_sum (fun j _ => pow_le_one₀ hz0 hz1.le) ?_
          exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hz1⟩
      _ = (n : ℝ) := by simp
  calc (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, ((Nat.factorial (j + 0) : ℝ) / (Nat.factorial j : ℝ)) * z ^ j
      < (1 / (n : ℝ)) * (n : ℝ) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
    _ = 1 := one_div_mul_cancel (by positivity)

/-- Crossing contradiction core for concave `(n-1)`-th root comparisons. -/
private lemma crossing_contradiction {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {q : ℝ → ℝ} {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (hx₀t : x₀ < t)
    (hq_int : IntegrableOn q (Ioi (0 : ℝ)) volume)
    (hq2_int : IntegrableOn (fun x => x ^ 2 * q x) (Ioi (0 : ℝ)) volume)
    (hq_mass : (∫ x in Ioi (0 : ℝ), q x) = 1)
    (hq_sec : (HConst n) ^ (-2 : ℤ) ≤ ∫ x in Ioi (0 : ℝ), x ^ 2 * q x)
    (hleft : ∀ x ∈ Ioo (0 : ℝ) x₀, sectionDensity K v x ≤ q x)
    (hmid : ∀ x ∈ Ioo x₀ t, q x < sectionDensity K v x)
    (hright : ∀ x ∈ Ioi t, q x ≤ sectionDensity K v x) :
    False := by
  let f := sectionDensity K v
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume := sectionDensity_integrableOn_Ioi hK.body v
  have hf2_int : IntegrableOn (fun x => x ^ 2 * f x) (Ioi (0 : ℝ)) volume :=
    sectionDensity_pow_integrableOn_Ioi hK.body v 2
  have hf_mass : (∫ x in Ioi (0 : ℝ), f x) = 1 := integral_sectionDensity_Ioi hK.body v
  have hf_sec : (∫ x in Ioi (0 : ℝ), x ^ 2 * f x) = (HConst n) ^ (-2 : ℤ) :=
    integral_sq_mul_sectionDensity_Ioi hK v
  let D : ℝ → ℝ := fun x => (x ^ 2 - x₀ ^ 2) * (f x - q x)
  have hD_int : IntegrableOn D (Ioi (0 : ℝ)) volume := by
    have heq : D = fun x => (x ^ 2 * f x - x ^ 2 * q x) - x₀ ^ 2 * (f x - q x) := by
      ext x; dsimp [D]; ring
    rw [heq]
    exact (hf2_int.sub hq2_int).sub ((hf_int.sub hq_int).const_mul _)
  have hD_nonneg_ae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ D x := by
    have hnull : ({x₀, t} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioi (0 : ℝ))) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply' measurableSet_Ioi]
      have hfin : volume ({x₀, t} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) volume
      exact measure_mono_null inter_subset_left hfin
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnull] with x hx hne
    have hx_ne_x0 : x ≠ x₀ := fun h => hne (Or.inl h)
    have hx_ne_t : x ≠ t := fun h => hne (Or.inr h)
    rcases lt_or_gt_of_ne hx_ne_x0 with hlt | hgt
    · have h1 : x ^ 2 - x₀ ^ 2 ≤ 0 := by nlinarith [le_of_lt hx]
      have h2 : f x - q x ≤ 0 := sub_nonpos.mpr (hleft x ⟨hx, hlt⟩)
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have h1 : 0 ≤ x ^ 2 - x₀ ^ 2 := by nlinarith
      rcases lt_or_gt_of_ne hx_ne_t with hlt_t | hgt_t
      · exact mul_nonneg h1 (sub_nonneg.mpr (hmid x ⟨hgt, hlt_t⟩).le)
      · exact mul_nonneg h1 (sub_nonneg.mpr (hright x hgt_t))
  have hD_pos : 0 < ∫ x in Ioi (0 : ℝ), D x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hD_nonneg_ae hD_int]
    have hsub : Ioo x₀ t ⊆ Function.support D ∩ Ioi (0 : ℝ) := by
      intro x hx
      refine ⟨?_, lt_of_le_of_lt hx₀ hx.1⟩
      rw [Function.mem_support]
      have h1 : 0 < x ^ 2 - x₀ ^ 2 := by nlinarith [hx.1]
      have h2 : 0 < f x - q x := sub_pos.mpr (hmid x hx)
      exact (mul_pos h1 h2).ne'
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo, hx₀t]) (measure_mono hsub)
  have hD_val : (∫ x in Ioi (0 : ℝ), D x) =
      (∫ x in Ioi (0 : ℝ), x ^ 2 * f x) - (∫ x in Ioi (0 : ℝ), x ^ 2 * q x) := by
    have heq : D = fun x => (x ^ 2 * f x - x ^ 2 * q x) - x₀ ^ 2 * (f x - q x) := by
      ext x; dsimp [D]; ring
    rw [heq]
    have hsub2 : IntegrableOn (fun x => x ^ 2 * f x - x ^ 2 * q x) (Ioi (0 : ℝ)) volume :=
      hf2_int.sub hq2_int
    have hsub1 : IntegrableOn (fun x => x₀ ^ 2 * (f x - q x)) (Ioi (0 : ℝ)) volume :=
      (hf_int.sub hq_int).const_mul (x₀ ^ 2)
    rw [integral_sub hsub2 hsub1, integral_sub hf2_int hq2_int, integral_const_mul,
      integral_sub hf_int hq_int, hf_mass, hq_mass, sub_self, mul_zero, sub_zero]
  linarith

theorem sectionDensity_universal_witness {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : IsIsotropicBody K) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {t z : ℝ} (ht0 : 1 / (HConst n / Real.sqrt 3) < t) (ht1 : t < 1)
    (hz0 : 0 < z) (hz1 : z < 1)
    (hw : polyM n 0 z / (HConst n) ^ 2 < t ^ 2 * polyM n 2 z) :
    sectionDensity K v t ≤ z ^ (n - 1) / (t * polyM n 0 z) := by
  have hHpos : 0 < HConst n := HConst_pos n
  have ht_pos : 0 < t := lt_trans (by positivity) ht0
  have hm0_pos : 0 < polyM n 0 z := polyM_zero_pos hn hz0.le
  by_contra hlt
  push Not at hlt
  have hft_pos : 0 < sectionDensity K v t := lt_trans (by positivity) hlt
  -- Comparison density `q(x) = (1 - x/t + z x/t)^{n-1} / (t * m_0)` on `[0, t]`, `0` on `(t, ∞)`
  let c : ℝ := t * polyM n 0 z
  have hc_pos : 0 < c := mul_pos ht_pos hm0_pos
  let L : ℝ → ℝ := fun x => (1 - x / t + z * (x / t)) / c ^ ((1 : ℝ) / ((n : ℝ) - 1))
  let q : ℝ → ℝ := (Iic t).indicator (fun x => (1 - x / t + z * (x / t)) ^ (n - 1) / c)
  have hL_nn : ∀ x ∈ Icc (0 : ℝ) t, 0 ≤ L x := fun x hx => by
    have h1 : 0 ≤ 1 - x / t + z * (x / t) := by
      have hx1 : x / t ≤ 1 := (div_le_one ht_pos).mpr hx.2
      have hx0 : 0 ≤ x / t := div_nonneg hx.1 ht_pos.le
      nlinarith
    exact div_nonneg h1 (by positivity)
  have hL_pow : ∀ x ∈ Icc (0 : ℝ) t, (L x) ^ (n - 1) = q x := fun x hx => by
    simp only [q, indicator_of_mem (show x ∈ Iic t from hx.2), L, div_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    rw [hn1, one_div_mul_cancel hne, Real.rpow_one]
  -- Integrability, mass, and second moment of `q`
  have hq_eq_Ioc : (Ioi (0 : ℝ)).indicator q =
      (Ioc (0 : ℝ) t).indicator (fun x => (1 - x / t + z * (x / t)) ^ (n - 1) / c) := by
    ext x
    by_cases h1 : 0 < x <;> by_cases h2 : x ≤ t
    · simp [q, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h1),
        indicator_of_mem (show x ∈ Iic t from h2),
        indicator_of_mem (show x ∈ Ioc (0 : ℝ) t from ⟨h1, h2⟩)]
    · simp [q, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h1),
        indicator_of_notMem (show x ∉ Iic t from h2),
        indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h2 h.2)]
    · simp [q, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from h1),
        indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h1 h.1)]
    · simp [q, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from h1),
        indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h1 h.1)]
  have hq_int : IntegrableOn q (Ioi (0 : ℝ)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi, hq_eq_Ioc]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (by fun_prop : Continuous (fun x : ℝ => (1 - x / t + z * (x / t)) ^ (n - 1) / c)).integrableOn_Ioc
  have hq2_int : IntegrableOn (fun x => x ^ 2 * q x) (Ioi (0 : ℝ)) volume := by
    have heq : (Ioi (0 : ℝ)).indicator (fun x => x ^ 2 * q x) =
        (Ioc (0 : ℝ) t).indicator (fun x => x ^ 2 * ((1 - x / t + z * (x / t)) ^ (n - 1) / c)) := by
      ext x
      by_cases h1 : 0 < x <;> by_cases h2 : x ≤ t
      · simp [q, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h1),
          indicator_of_mem (show x ∈ Iic t from h2),
          indicator_of_mem (show x ∈ Ioc (0 : ℝ) t from ⟨h1, h2⟩)]
      · simp [q, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h1),
          indicator_of_notMem (show x ∉ Iic t from h2),
          indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h2 h.2)]
      · simp [q, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from h1),
          indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h1 h.1)]
      · simp [q, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from h1),
          indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h1 h.1)]
    rw [← integrable_indicator_iff measurableSet_Ioi, heq]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (by fun_prop : Continuous (fun x : ℝ => x ^ 2 * ((1 - x / t + z * (x / t)) ^ (n - 1) / c))).integrableOn_Ioc
  have hq_mass : (∫ x in Ioi (0 : ℝ), q x) = 1 := by
    rw [← integral_indicator measurableSet_Ioi, hq_eq_Ioc, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun x => (1 - x / t + z * (x / t)) ^ (n - 1)) (c := t) ht_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hsimp : (∫ x in (0 : ℝ)..1, (1 - t * x / t + z * (t * x / t)) ^ (n - 1)) = polyM n 0 z := by
      have h1 := integral_polyM (by omega : 1 ≤ n) 0 z
      simp only [pow_zero, one_mul] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [mul_div_cancel_left₀ x ht_pos.ne']
    rw [hsimp] at hsub
    have hmul : (∫ x in (0 : ℝ)..t, (1 - x / t + z * (x / t)) ^ (n - 1)) = t * polyM n 0 z := by
      have := congrArg (fun u => t * u) hsub
      simp only [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at this
      exact this.symm
    rw [hmul]
    exact div_self hc_pos.ne'
  have hq_sec : (HConst n) ^ (-2 : ℤ) ≤ ∫ x in Ioi (0 : ℝ), x ^ 2 * q x := by
    have heq : (Ioi (0 : ℝ)).indicator (fun x => x ^ 2 * q x) =
        (Ioc (0 : ℝ) t).indicator (fun x => x ^ 2 * (1 - x / t + z * (x / t)) ^ (n - 1) / c) := by
      ext x; by_cases h1 : 0 < x <;> by_cases h2 : x ≤ t <;> simp [q, h1, h2, mul_div_assoc]
    rw [← integral_indicator measurableSet_Ioi, heq, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun x => x ^ 2 * (1 - x / t + z * (x / t)) ^ (n - 1)) (c := t) ht_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hsimp : (∫ x in (0 : ℝ)..1, (t * x) ^ 2 * (1 - t * x / t + z * (t * x / t)) ^ (n - 1)) =
        t ^ 2 * polyM n 2 z := by
      rw [← integral_polyM (by omega : 1 ≤ n) 2 z, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [mul_div_cancel_left₀ x ht_pos.ne', mul_pow]
      ring
    rw [hsimp] at hsub
    have hmul : (∫ x in (0 : ℝ)..t, x ^ 2 * (1 - x / t + z * (x / t)) ^ (n - 1)) =
        t ^ 3 * polyM n 2 z := by
      have := congrArg (fun u => t * u) hsub
      simp only [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at this
      linarith [show t * (t ^ 2 * polyM n 2 z) = t ^ 3 * polyM n 2 z by ring]
    rw [hmul, show t ^ 3 * polyM n 2 z / c = t ^ 2 * polyM n 2 z / polyM n 0 z by
      dsimp [c]; field_simp]
    have hz2 : (HConst n) ^ (-2 : ℤ) = 1 / (HConst n) ^ 2 := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, one_div]
    rw [hz2]
    exact le_of_lt ((div_lt_div_iff₀ (sq_pos_of_pos hHpos) hm0_pos).mpr (by
      have := (div_lt_iff₀ (sq_pos_of_pos hHpos)).mp hw
      linarith))
  -- Concavity of `D(x) = f_v(x)^{1/(n-1)} - L(x)` on `[0, t]`
  let G : ℝ → ℝ := fun x => (sectionDensity K v x) ^ ((1 : ℝ) / ((n : ℝ) - 1))
  let D : ℝ → ℝ := fun x => G x - L x
  have hG_conc : ConcaveOn ℝ (Icc (0 : ℝ) t) G :=
    sectionDensity_rpow_concaveOn hn hK.body v ht_pos.le hft_pos
  have hL_conv : ConvexOn ℝ (Icc (0 : ℝ) t) L := by
    refine ⟨convex_Icc 0 t, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [L, smul_eq_mul]
    have h : 1 - (a * x + b * y) / t + z * ((a * x + b * y) / t) =
        a * (1 - x / t + z * (x / t)) + b * (1 - y / t + z * (y / t)) := by
      have h1 : 1 = a + b := hab.symm
      calc 1 - (a * x + b * y) / t + z * ((a * x + b * y) / t)
          = (a + b) - (a * x + b * y) / t + z * ((a * x + b * y) / t) := by rw [← h1]
        _ = a * (1 - x / t + z * (x / t)) + b * (1 - y / t + z * (y / t)) := by field_simp; ring
    rw [h]
    ring_nf
    exact le_rfl
  have hD_conc : ConcaveOn ℝ (Icc (0 : ℝ) t) D := hG_conc.sub hL_conv
  have hG_pow : ∀ x ∈ Icc (0 : ℝ) t, (G x) ^ (n - 1) = sectionDensity K v x := fun x hx => by
    simp only [G]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sectionDensity_nonneg hn hK v x)]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    rw [hn1, one_div_mul_cancel hne, Real.rpow_one]
  have hDt_pos : 0 < D t := by
    dsimp [D]
    have hqt : q t = z ^ (n - 1) / c := by
      simp [q, div_self ht_pos.ne']
    have h1 : (L t) ^ (n - 1) < (G t) ^ (n - 1) := by
      rw [hL_pow t ⟨ht_pos.le, le_rfl⟩, hG_pow t ⟨ht_pos.le, le_rfl⟩, hqt]
      exact hlt
    have h2 : L t < G t := by
      by_contra hge
      push Not at hge
      exact not_lt.mpr (pow_le_pow_left₀ (by positivity) hge (n - 1)) h1
    linarith
  -- Find left neighborhood of `t` where `D > 0`
  have hD_left : Tendsto D (𝓝[<] t) (𝓝 (D t)) := by
    have hG_lim : Tendsto G (𝓝[<] t) (𝓝 (G t)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hft_pos.ne')).tendsto.comp
        (sectionDensity_tendsto_nhdsWithin_Iio hn hK.body v ht_pos)
    have hL_lim : Tendsto L (𝓝[<] t) (𝓝 (L t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous L).continuousAt.tendsto
    exact hG_lim.sub hL_lim
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hD_left (D t) hDt_pos
  have hD_pos_near : ∀ x ∈ Ioo (max 0 (t - δ)) t, 0 < D x := by
    intro x hx
    have hdist : dist x t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      linarith [le_max_right (0 : ℝ) (t - δ), hx.1]
    have h := hδ hx.2 hdist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  -- Case split on whether `0 ≤ D 0`
  by_cases hD0 : 0 ≤ D 0
  · -- Then `D > 0` on all of `(0, t]`, violating mass `∫ f = 1 = ∫ q`
    have hgt_all : ∀ x ∈ Ioo (0 : ℝ) t, q x < sectionDensity K v x := by
      intro x hx
      have hlam0 : 0 < x / t := div_pos hx.1 ht_pos
      have hlam1 : x / t < 1 := (div_lt_one ht_pos).mpr hx.2
      have hcomb : (1 - x / t) * 0 + (x / t) * t = x := by
        have htne : t ≠ 0 := ht_pos.ne'
        field_simp; ring
      have hDx : 0 < D x := by
        have h := hD_conc.2 ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ (sub_pos.mpr hlam1).le hlam0.le
          (sub_add_cancel 1 (x / t))
        simp only [smul_eq_mul] at h
        rw [hcomb] at h
        nlinarith
      rw [← hL_pow x ⟨hx.1.le, hx.2.le⟩, ← hG_pow x ⟨hx.1.le, hx.2.le⟩]
      exact pow_lt_pow_left₀ (by linarith : L x < G x) (hL_nn x ⟨hx.1.le, hx.2.le⟩) (by omega)
    have hmass_gt : (∫ x in Ioo (0 : ℝ) t, q x) < ∫ x in Ioo (0 : ℝ) t, sectionDensity K v x := by
      have hf_Ioo_int : IntegrableOn (sectionDensity K v) (Ioo (0 : ℝ) t) volume :=
        (sectionDensity_integrableOn_Ioi hK.body v).mono_set Ioo_subset_Ioi_self
      have hq_Ioo_int : IntegrableOn q (Ioo (0 : ℝ) t) volume :=
        hq_int.mono_set Ioo_subset_Ioi_self
      have hdiff_int : IntegrableOn (fun x => sectionDensity K v x - q x) (Ioo (0 : ℝ) t) volume :=
        hf_Ioo_int.sub hq_Ioo_int
      have hpos : 0 < ∫ x in Ioo (0 : ℝ) t, (sectionDensity K v x - q x) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact (sub_pos.mpr (hgt_all x hx)).le)
          hdiff_int]
        have hsub : Ioo (0 : ℝ) t ⊆ Function.support (fun x => sectionDensity K v x - q x) ∩ Ioo 0 t :=
          fun x hx => ⟨(sub_pos.mpr (hgt_all x hx)).ne', hx⟩
        exact lt_of_lt_of_le (by simp [Real.volume_Ioo, ht_pos]) (measure_mono hsub)
      rw [integral_sub hf_Ioo_int hq_Ioo_int] at hpos
      linarith
    have hq_Ioo : (∫ x in Ioo (0 : ℝ) t, q x) = 1 := by
      have hq_eq_Ioc' : (Ioc (0 : ℝ) t).indicator q = (Ioi (0 : ℝ)).indicator q := by
        ext x
        by_cases h1 : 0 < x <;> by_cases h2 : x ≤ t
        · simp [q, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h1),
            indicator_of_mem (show x ∈ Iic t from h2),
            indicator_of_mem (show x ∈ Ioc (0 : ℝ) t from ⟨h1, h2⟩)]
        · simp [q, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h1),
            indicator_of_notMem (show x ∉ Iic t from h2),
            indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h2 h.2)]
        · simp [q, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from h1),
            indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h1 h.1)]
        · simp [q, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from h1),
            indicator_of_notMem (show x ∉ Ioc (0 : ℝ) t from fun h => h1 h.1)]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioc, hq_eq_Ioc',
        integral_indicator measurableSet_Ioi, hq_mass]
    have hf_Ioo : (∫ x in Ioo (0 : ℝ) t, sectionDensity K v x) ≤ 1 := by
      rw [← integral_sectionDensity_Ioi hK.body v]
      exact setIntegral_mono_set (sectionDensity_integrableOn_Ioi hK.body v)
        (Eventually.of_forall fun x => sectionDensity_nonneg hn hK v x)
        (Eventually.of_forall Ioo_subset_Ioi_self)
    linarith
  · -- `D 0 < 0`, so `x₀ = sSup {x ∈ Icc 0 t | D x ≤ 0}` satisfies `0 ≤ x₀ < t`
    push Not at hD0
    let Sneg : Set ℝ := {x ∈ Icc (0 : ℝ) t | D x ≤ 0}
    have hSneg_ne : Sneg.Nonempty := ⟨0, ⟨le_rfl, ht_pos.le⟩, hD0.le⟩
    have hSneg_ub : ∀ x ∈ Sneg, x ≤ max 0 (t - δ) := by
      intro x hx
      by_contra hgt
      push Not at hgt
      by_cases hxt : x = t
      · subst hxt; linarith [hx.2]
      · have hlt_t : x < t := lt_of_le_of_ne hx.1.2 hxt
        linarith [hD_pos_near x ⟨hgt, hlt_t⟩, hx.2]
    let x₀ := sSup Sneg
    have hx₀_nn : 0 ≤ x₀ := le_csSup ⟨max 0 (t - δ), hSneg_ub⟩ ⟨⟨le_rfl, ht_pos.le⟩, hD0.le⟩
    have hx₀_lt : x₀ < t :=
      lt_of_le_of_lt (csSup_le hSneg_ne hSneg_ub) (max_lt ht_pos (by linarith))
    refine crossing_contradiction hn hK v hx₀_nn hx₀_lt hq_int hq2_int hq_mass hq_sec ?_ ?_ ?_
    · -- `x ∈ (0, x₀)`: `f_v(x) ≤ q(x)`
      intro x hx
      obtain ⟨y, hy_mem, hxy⟩ := exists_lt_of_lt_csSup hSneg_ne hx.2
      have hyt : y < t := lt_of_le_of_lt (le_csSup ⟨max 0 (t - δ), hSneg_ub⟩ hy_mem) hx₀_lt
      have hlam0 : 0 < (y - x) / (t - x) := div_pos (sub_pos.mpr hxy) (sub_pos.mpr (lt_trans hxy hyt))
      have hlam1 : (y - x) / (t - x) < 1 :=
        (div_lt_one (sub_pos.mpr (lt_trans hxy hyt))).mpr (by linarith)
      have hcomb : (1 - (y - x) / (t - x)) * x + ((y - x) / (t - x)) * t = y := by
        have hne : t - x ≠ 0 := (sub_pos.mpr (lt_trans hxy hyt)).ne'
        field_simp; ring
      have hconc := hD_conc.2 ⟨hx.1.le, (lt_trans hx.2 hx₀_lt).le⟩ ⟨ht_pos.le, le_rfl⟩
        (sub_pos.mpr hlam1).le hlam0.le (sub_add_cancel 1 _)
      simp only [smul_eq_mul] at hconc
      rw [hcomb] at hconc
      have hDx : D x ≤ 0 := by nlinarith [hy_mem.2, hDt_pos]
      rw [← hL_pow x ⟨hx.1.le, (lt_trans hx.2 hx₀_lt).le⟩,
        ← hG_pow x ⟨hx.1.le, (lt_trans hx.2 hx₀_lt).le⟩]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (sectionDensity_nonneg hn hK v x) _)
        (by linarith : G x ≤ L x) (n - 1)
    · -- `x ∈ (x₀, t)`: `q(x) < f_v(x)`
      intro x hx
      have hDx : 0 < D x := by
        by_contra hle
        push Not at hle
        have hmem : x ∈ Sneg := ⟨⟨hx₀_nn.trans hx.1.le, hx.2.le⟩, hle⟩
        exact not_le.mpr hx.1 (le_csSup ⟨max 0 (t - δ), hSneg_ub⟩ hmem)
      rw [← hL_pow x ⟨hx₀_nn.trans hx.1.le, hx.2.le⟩,
        ← hG_pow x ⟨hx₀_nn.trans hx.1.le, hx.2.le⟩]
      exact pow_lt_pow_left₀ (by linarith : L x < G x)
        (hL_nn x ⟨hx₀_nn.trans hx.1.le, hx.2.le⟩) (by omega)
    · -- `x > t`: `q(x) = 0 ≤ f_v(x)`
      intro x hx
      simp only [q, indicator_of_notMem (show x ∉ Iic t from not_le.mpr hx)]
      exact sectionDensity_nonneg hn hK v x

theorem sectionDensity_plateau {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : IsIsotropicBody K) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {t h z : ℝ} (hC : centralVal K v ≤ h) (hht : 1 < h * t)
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hs0 : 0 ≤ (1 / h - t * polyM n 0 z) / (1 - polyM n 0 z))
    (hst : (1 / h - t * polyM n 0 z) / (1 - polyM n 0 z) < t)
    (hsec : (HConst n) ^ (-2 : ℤ) ≤
      let s := (1 / h - t * polyM n 0 z) / (1 - polyM n 0 z)
      let l := t - s
      h * (s ^ 3 / 3 + l * (s ^ 2 * polyM n 0 z + 2 * s * l * polyM n 1 z + l ^ 2 * polyM n 2 z))) :
    sectionDensity K v t ≤ h * z ^ (n - 1) := by
  have hh_pos : 0 < h := lt_of_lt_of_le (centralVal_pos hK.body v) hC
  have ht_pos : 0 < t := by nlinarith
  have hm0_pos : 0 < polyM n 0 z := polyM_zero_pos hn hz0
  have hm0_lt : polyM n 0 z < 1 := polyM_zero_lt_one hn hz0 hz1
  let s : ℝ := (1 / h - t * polyM n 0 z) / (1 - polyM n 0 z)
  let l : ℝ := t - s
  have hl_pos : 0 < l := sub_pos.mpr hst
  by_contra hlt
  push Not at hlt
  have hft_pos : 0 < sectionDensity K v t := lt_of_le_of_lt (by positivity) hlt
  -- Plateau comparison density `q`
  let L : ℝ → ℝ := fun x => h ^ ((1 : ℝ) / ((n : ℝ) - 1)) * (1 - (x - s) / l + z * ((x - s) / l))
  let q : ℝ → ℝ := fun x =>
    if x ≤ s then h
    else if x ≤ t then h * (1 - (x - s) / l + z * ((x - s) / l)) ^ (n - 1)
    else 0
  have hL_nn : ∀ x ∈ Icc s t, 0 ≤ L x := fun x hx => by
    have hu0 : 0 ≤ (x - s) / l := div_nonneg (sub_nonneg.mpr hx.1) hl_pos.le
    have hu1 : (x - s) / l ≤ 1 := (div_le_one hl_pos).mpr (by linarith [hx.2])
    exact mul_nonneg (by positivity) (by nlinarith)
  have hL_pow : ∀ x ∈ Icc s t, (L x) ^ (n - 1) = h * (1 - (x - s) / l + z * ((x - s) / l)) ^ (n - 1) := by
    intro x _
    simp only [L, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    rw [hn1, one_div_mul_cancel hne, Real.rpow_one]
  have hq_eq_Lpow : ∀ x ∈ Ioc s t, q x = (L x) ^ (n - 1) := by
    intro x hx
    rw [hL_pow x ⟨hx.1.le, hx.2⟩]
    have hns : ¬ x ≤ s := not_le.mpr hx.1
    simp [q, hns, hx.2]
  have hq_Ioc_s : ∀ x ∈ Ioc (0 : ℝ) s, q x = h := fun x hx => by simp [q, hx.2]
  have hq_Ioi_t : ∀ x ∈ Ioi t, q x = 0 := fun x hx => by
    have h1 : ¬ x ≤ s := not_le.mpr (lt_trans hst hx)
    have h2 : ¬ x ≤ t := not_le.mpr hx
    simp [q, h1, h2]
  -- Integrability of `q` and `x^2 * q` on `Ioi 0`
  have hq_int_s : IntegrableOn q (Ioc (0 : ℝ) s) volume :=
    (integrableOn_const (by simp)).congr_fun (fun x hx => (hq_Ioc_s x hx).symm) measurableSet_Ioc
  have hq_int_st : IntegrableOn q (Ioc s t) volume :=
    (by fun_prop : Continuous (fun x : ℝ => h * (1 - (x - s) / l + z * ((x - s) / l)) ^ (n - 1))).integrableOn_Ioc.congr_fun
      (fun x hx => (hq_eq_Lpow x hx ▸ hL_pow x ⟨hx.1.le, hx.2⟩).symm) measurableSet_Ioc
  have hq_int_t : IntegrableOn q (Ioi t) volume :=
    integrableOn_zero.congr_fun (fun x hx => (hq_Ioi_t x hx).symm) measurableSet_Ioi
  have hq_int_Ioi_s : IntegrableOn q (Ioi s) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hst.le]
    exact hq_int_st.union hq_int_t
  have hq_int : IntegrableOn q (Ioi (0 : ℝ)) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hs0]
    exact hq_int_s.union hq_int_Ioi_s
  have hq2_s : IntegrableOn (fun x => x ^ 2 * q x) (Ioc (0 : ℝ) s) volume :=
    (by fun_prop : Continuous (fun x : ℝ => x ^ 2 * h)).integrableOn_Ioc.congr_fun
      (fun x hx => by rw [hq_Ioc_s x hx]) measurableSet_Ioc
  have hq2_st : IntegrableOn (fun x => x ^ 2 * q x) (Ioc s t) volume :=
    (by fun_prop : Continuous (fun x : ℝ => x ^ 2 * (h * (1 - (x - s) / l + z * ((x - s) / l)) ^ (n - 1)))).integrableOn_Ioc.congr_fun
      (fun x hx => by rw [hq_eq_Lpow x hx, hL_pow x ⟨hx.1.le, hx.2⟩]) measurableSet_Ioc
  have hq2_t : IntegrableOn (fun x => x ^ 2 * q x) (Ioi t) volume :=
    integrableOn_zero.congr_fun
      (fun x hx => by rw [hq_Ioi_t x hx, mul_zero]) measurableSet_Ioi
  have hq2_Ioi_s : IntegrableOn (fun x => x ^ 2 * q x) (Ioi s) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hst.le]
    exact hq2_st.union hq2_t
  have hq2_int : IntegrableOn (fun x => x ^ 2 * q x) (Ioi (0 : ℝ)) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hs0]
    exact hq2_s.union hq2_Ioi_s
  -- Mass of `q` is `1`
  have hq_mass : (∫ x in Ioi (0 : ℝ), q x) = 1 := by
    rw [← Ioc_union_Ioi_eq_Ioi hs0,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hq_int_s hq_int_Ioi_s,
      ← Ioc_union_Ioi_eq_Ioi hst.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hq_int_st hq_int_t,
      setIntegral_eq_zero_of_forall_eq_zero hq_Ioi_t, add_zero]
    have hpart1 : (∫ x in Ioc (0 : ℝ) s, q x) = h * s := by
      rw [setIntegral_congr_fun measurableSet_Ioc hq_Ioc_s, setIntegral_const,
        Real.volume_real_Ioc_of_le hs0, sub_zero, smul_eq_mul, mul_comm]
    have hpart2 : (∫ x in Ioc s t, q x) = h * l * polyM n 0 z := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx => hq_eq_Lpow x hx ▸ hL_pow x ⟨hx.1.le, hx.2⟩),
        ← intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_const_mul]
      -- Substitute `x = s + l * u`
      have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun y => (1 - y / l + z * (y / l)) ^ (n - 1)) (c := l) hl_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      have hshift := intervalIntegral.integral_comp_sub_right
        (f := fun y => (1 - y / l + z * (y / l)) ^ (n - 1)) (a := s) (b := t) s
      simp only [sub_self] at hshift
      rw [hshift]
      have hsimp : (∫ u in (0 : ℝ)..1, (1 - l * u / l + z * (l * u / l)) ^ (n - 1)) = polyM n 0 z := by
        have h1 := integral_polyM (by omega : 1 ≤ n) 0 z
        simp only [pow_zero, one_mul] at h1
        rw [← h1]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [mul_div_cancel_left₀ u hl_pos.ne']
      rw [hsimp] at hsub
      have hmul : (∫ y in (0 : ℝ)..l, (1 - y / l + z * (y / l)) ^ (n - 1)) = l * polyM n 0 z := by
        have := congrArg (fun u => l * u) hsub
        simp only [← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul] at this
        exact this.symm
      change h * (∫ y in (0 : ℝ)..(t - s), (1 - y / l + z * (y / l)) ^ (n - 1)) = _
      rw [show t - s = l from rfl, hmul, mul_assoc]
    rw [hpart1, hpart2]
    dsimp [l, s]
    have h1m : 1 - polyM n 0 z ≠ 0 := (sub_pos.mpr hm0_lt).ne'
    have hhne : h ≠ 0 := hh_pos.ne'
    field_simp
    ring
  -- Second moment of `q` is `≥ H_n^{-2}`
  have hq_sec : (HConst n) ^ (-2 : ℤ) ≤ ∫ x in Ioi (0 : ℝ), x ^ 2 * q x := by
    have hzero_t : (∫ x in Ioi t, x ^ 2 * q x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by rw [hq_Ioi_t x hx, mul_zero])
    rw [← Ioc_union_Ioi_eq_Ioi hs0,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hq2_s hq2_Ioi_s,
      ← Ioc_union_Ioi_eq_Ioi hst.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hq2_st hq2_t,
      hzero_t, add_zero]
    have hpart1 : (∫ x in Ioc (0 : ℝ) s, x ^ 2 * q x) = h * (s ^ 3 / 3) := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx => by rw [hq_Ioc_s x hx]),
        ← intervalIntegral.integral_of_le hs0, intervalIntegral.integral_mul_const, integral_pow]
      ring
    have hpart2 : (∫ x in Ioc s t, x ^ 2 * q x) =
        h * (l * (s ^ 2 * polyM n 0 z + 2 * s * l * polyM n 1 z + l ^ 2 * polyM n 2 z)) := by
      rw [setIntegral_congr_fun measurableSet_Ioc
          (fun x hx => by rw [hq_eq_Lpow x hx, hL_pow x ⟨hx.1.le, hx.2⟩]),
        ← intervalIntegral.integral_of_le hst.le]
      have hpull : (∫ x in s..t, x ^ 2 * (h * (1 - (x - s) / l + z * ((x - s) / l)) ^ (n - 1))) =
          h * ∫ x in s..t, x ^ 2 * (1 - (x - s) / l + z * ((x - s) / l)) ^ (n - 1) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => by ring
      rw [hpull]
      congr 1
      have hshift := intervalIntegral.integral_comp_sub_right
        (f := fun y => (y + s) ^ 2 * (1 - y / l + z * (y / l)) ^ (n - 1)) (a := s) (b := t) s
      simp only [sub_self, sub_add_cancel] at hshift
      rw [hshift, show t - s = l from rfl]
      have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun y => (y + s) ^ 2 * (1 - y / l + z * (y / l)) ^ (n - 1)) (c := l) hl_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      have hexp : ∀ u : ℝ, (l * u + s) ^ 2 * (1 - l * u / l + z * (l * u / l)) ^ (n - 1) =
          s ^ 2 * (u ^ 0 * (1 - u + z * u) ^ (n - 1)) +
          2 * s * l * (u ^ 1 * (1 - u + z * u) ^ (n - 1)) +
          l ^ 2 * (u ^ 2 * (1 - u + z * u) ^ (n - 1)) := by
        intro u
        rw [mul_div_cancel_left₀ u hl_pos.ne']
        ring
      have hsimp : (∫ u in (0 : ℝ)..1, (l * u + s) ^ 2 * (1 - l * u / l + z * (l * u / l)) ^ (n - 1)) =
          s ^ 2 * polyM n 0 z + 2 * s * l * polyM n 1 z + l ^ 2 * polyM n 2 z := by
        simp_rw [hexp]
        have hc0 : Continuous (fun u : ℝ => s ^ 2 * (u ^ 0 * (1 - u + z * u) ^ (n - 1))) := by fun_prop
        have hc1 : Continuous (fun u : ℝ => 2 * s * l * (u ^ 1 * (1 - u + z * u) ^ (n - 1))) := by fun_prop
        have hc01 : Continuous (fun u : ℝ => s ^ 2 * (u ^ 0 * (1 - u + z * u) ^ (n - 1)) +
            2 * s * l * (u ^ 1 * (1 - u + z * u) ^ (n - 1))) := hc0.add hc1
        have hc2 : Continuous (fun u : ℝ => l ^ 2 * (u ^ 2 * (1 - u + z * u) ^ (n - 1))) := by fun_prop
        rw [intervalIntegral.integral_add (hc01.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hc1.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          integral_polyM (by omega : 1 ≤ n) 0 z,
          integral_polyM (by omega : 1 ≤ n) 1 z,
          integral_polyM (by omega : 1 ≤ n) 2 z]
      rw [hsimp] at hsub
      have := congrArg (fun u => l * u) hsub
      simp only [← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul] at this
      exact this.symm
    rw [hpart1, hpart2, ← mul_add]
    exact hsec
  -- Concavity of `D(x) = f_v(x)^{1/(n-1)} - L(x)` on `[s, t]`
  let G : ℝ → ℝ := fun x => (sectionDensity K v x) ^ ((1 : ℝ) / ((n : ℝ) - 1))
  let D : ℝ → ℝ := fun x => G x - L x
  have hG_conc : ConcaveOn ℝ (Icc s t) G :=
    (sectionDensity_rpow_concaveOn hn hK.body v ht_pos.le hft_pos).subset
      (Icc_subset_Icc_left hs0) (convex_Icc s t)
  have hL_conv : ConvexOn ℝ (Icc s t) L := by
    refine ⟨convex_Icc s t, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [L, smul_eq_mul]
    have h1 : 1 = a + b := hab.symm
    have h : 1 - (a * x + b * y - s) / l + z * ((a * x + b * y - s) / l) =
        a * (1 - (x - s) / l + z * ((x - s) / l)) + b * (1 - (y - s) / l + z * ((y - s) / l)) := by
      have hlne : l ≠ 0 := hl_pos.ne'
      have hs_eq : a * x + b * y - s = a * (x - s) + b * (y - s) := by
        calc a * x + b * y - s = a * x + b * y - (a + b) * s := by rw [← h1, one_mul]
          _ = a * (x - s) + b * (y - s) := by ring
      rw [hs_eq]
      calc 1 - (a * (x - s) + b * (y - s)) / l + z * ((a * (x - s) + b * (y - s)) / l)
          = (a + b) - (a * (x - s) + b * (y - s)) / l + z * ((a * (x - s) + b * (y - s)) / l) := by
            rw [← h1]
        _ = a * (1 - (x - s) / l + z * ((x - s) / l)) + b * (1 - (y - s) / l + z * ((y - s) / l)) := by
            field_simp; ring
    rw [h]
    ring_nf
    exact le_rfl
  have hD_conc : ConcaveOn ℝ (Icc s t) D := hG_conc.sub hL_conv
  have hG_pow : ∀ x ∈ Icc s t, (G x) ^ (n - 1) = sectionDensity K v x := fun x hx => by
    simp only [G]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sectionDensity_nonneg hn hK v x)]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    rw [hn1, one_div_mul_cancel hne, Real.rpow_one]
  have hDs_le : D s ≤ 0 := by
    dsimp [D]
    have h1 : (G s) ^ (n - 1) ≤ (L s) ^ (n - 1) := by
      rw [hG_pow s ⟨le_rfl, hst.le⟩, hL_pow s ⟨le_rfl, hst.le⟩]
      simp only [sub_self, zero_div, sub_zero, mul_zero, add_zero, one_pow, mul_one]
      exact (sectionDensity_le_central hn hK v hs0).trans hC
    have h2 : G s ≤ L s := by
      by_contra hgt
      push Not at hgt
      exact not_lt.mpr h1 (pow_lt_pow_left₀ hgt (hL_nn s ⟨le_rfl, hst.le⟩) (by omega))
    linarith
  have hDt_pos : 0 < D t := by
    dsimp [D]
    have h1 : (L t) ^ (n - 1) < (G t) ^ (n - 1) := by
      rw [hL_pow t ⟨hst.le, le_rfl⟩, hG_pow t ⟨hst.le, le_rfl⟩]
      have hdiv : (t - s) / l = 1 := div_self hl_pos.ne'
      rw [hdiv]
      simpa using hlt
    have h2 : L t < G t := by
      by_contra hge
      push Not at hge
      exact not_lt.mpr (pow_le_pow_left₀ (by positivity) hge (n - 1)) h1
    linarith
  -- Left neighborhood of `t` where `D > 0`
  have hD_left : Tendsto D (𝓝[<] t) (𝓝 (D t)) := by
    have hG_lim : Tendsto G (𝓝[<] t) (𝓝 (G t)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hft_pos.ne')).tendsto.comp
        (sectionDensity_tendsto_nhdsWithin_Iio hn hK.body v ht_pos)
    have hL_lim : Tendsto L (𝓝[<] t) (𝓝 (L t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous L).continuousAt.tendsto
    exact hG_lim.sub hL_lim
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hD_left (D t) hDt_pos
  have hD_pos_near : ∀ x ∈ Ioo (max s (t - δ)) t, 0 < D x := by
    intro x hx
    have hdist : dist x t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      linarith [le_max_right s (t - δ), hx.1]
    have h := hδ hx.2 hdist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  let Sneg : Set ℝ := {x ∈ Icc s t | D x ≤ 0}
  have hSneg_ne : Sneg.Nonempty := ⟨s, ⟨le_rfl, hst.le⟩, hDs_le⟩
  have hSneg_ub : ∀ x ∈ Sneg, x ≤ max s (t - δ) := by
    intro x hx
    by_contra hgt
    push Not at hgt
    by_cases hxt : x = t
    · subst hxt; linarith [hx.2]
    · exact not_lt.mpr hx.2 (hD_pos_near x ⟨hgt, lt_of_le_of_ne hx.1.2 hxt⟩)
  let x₀ := sSup Sneg
  have hx₀_ge_s : s ≤ x₀ := le_csSup ⟨max s (t - δ), hSneg_ub⟩ ⟨⟨le_rfl, hst.le⟩, hDs_le⟩
  have hx₀_nn : 0 ≤ x₀ := hs0.trans hx₀_ge_s
  have hx₀_lt : x₀ < t :=
    lt_of_le_of_lt (csSup_le hSneg_ne hSneg_ub) (max_lt hst (by linarith))
  refine crossing_contradiction hn hK v hx₀_nn hx₀_lt hq_int hq2_int hq_mass hq_sec ?_ ?_ ?_
  · -- `x ∈ (0, x₀)`: `f_v(x) ≤ q(x)`
    intro x hx
    by_cases hxs : x ≤ s
    · simp only [q, hxs, ↓reduceIte]
      exact (sectionDensity_le_central hn hK v hx.1.le).trans hC
    · push Not at hxs
      obtain ⟨y, hy_mem, hxy⟩ := exists_lt_of_lt_csSup hSneg_ne hx.2
      have hyt : y < t := lt_of_le_of_lt (le_csSup ⟨max s (t - δ), hSneg_ub⟩ hy_mem) hx₀_lt
      have hlam0 : 0 < (y - x) / (t - x) := div_pos (sub_pos.mpr hxy) (sub_pos.mpr (lt_trans hxy hyt))
      have hlam1 : (y - x) / (t - x) < 1 :=
        (div_lt_one (sub_pos.mpr (lt_trans hxy hyt))).mpr (by linarith)
      have hcomb : (1 - (y - x) / (t - x)) * x + ((y - x) / (t - x)) * t = y := by
        have hne : t - x ≠ 0 := (sub_pos.mpr (lt_trans hxy hyt)).ne'
        field_simp; ring
      have hconc := hD_conc.2 ⟨hxs.le, (lt_trans hx.2 hx₀_lt).le⟩ ⟨hst.le, le_rfl⟩
        (sub_pos.mpr hlam1).le hlam0.le (sub_add_cancel 1 _)
      simp only [smul_eq_mul] at hconc
      rw [hcomb] at hconc
      have hDx : D x ≤ 0 := by nlinarith [hy_mem.2, hDt_pos]
      rw [hq_eq_Lpow x ⟨hxs, (lt_trans hx.2 hx₀_lt).le⟩,
        ← hG_pow x ⟨hxs.le, (lt_trans hx.2 hx₀_lt).le⟩]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (sectionDensity_nonneg hn hK v x) _)
        (by linarith : G x ≤ L x) (n - 1)
  · -- `x ∈ (x₀, t)`: `q(x) < f_v(x)`
    intro x hx
    have hxs : s < x := lt_of_le_of_lt hx₀_ge_s hx.1
    have hDx : 0 < D x := by
      by_contra hle
      push Not at hle
      have hmem : x ∈ Sneg := ⟨⟨hxs.le, hx.2.le⟩, hle⟩
      exact not_le.mpr hx.1 (le_csSup ⟨max s (t - δ), hSneg_ub⟩ hmem)
    rw [hq_eq_Lpow x ⟨hxs, hx.2.le⟩, ← hG_pow x ⟨hxs.le, hx.2.le⟩]
    exact pow_lt_pow_left₀ (by linarith : L x < G x) (hL_nn x ⟨hxs.le, hx.2.le⟩) (by omega)
  · -- `x > t`: `q(x) = 0 ≤ f_v(x)`
    intro x hx
    rw [hq_Ioi_t x hx]
    exact sectionDensity_nonneg hn hK v x

end PowersSlicing.Proofs.ParallelSections
