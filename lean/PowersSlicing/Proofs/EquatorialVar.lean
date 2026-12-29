-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
public import PowersSlicing.Proofs.Spherical
public import PowersSlicing.Proofs.ParallelSections

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Matrix Pointwise

namespace PowersSlicing.Proofs.EquatorialVar

/-! # Variation of Central Sections via Spherical Harmonics (§4, `3 ≤ n ≤ 6`)

Proves for any origin-symmetric isotropic convex body `K ⊂ ℝ^n` (`3 ≤ n ≤ 6`, in fact `n ≥ 3`):
- `eq_funk_mean` (equation (4.5)):
  `∫ v, centralVal K v ∂σ = c_n * E_ν[U] ∈ [c_n / a_n, c_n * A_n / a_n]` (when `meanGauge K ≤ AConst n`).
- `eq_variance` (equation (4.6)):
  For any `b s r m η : ℝ` with `[c_n / a_n, c_n * A_n / a_n] ⊆ [m - η, m + η]` and `meanGauge K ≤ AConst n`,
  `∫ v, (centralVal K v - m)^2 ∂σ ≤ E_ν[R(U)] + η^2`.
-/

/-- Harmonic variance bound integrand `R(u)` from §4. -/
def RFn (n : ℕ) (b s r u : ℝ) : ℝ :=
  let lam2 : ℝ := 1 / ((n : ℝ) - 1)
  let lam4 : ℝ := 3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))
  let x : ℝ := aConst n * u
  let w : ℝ := ParallelSections.cConst n * u * x ^ (-(n : ℝ))
  let j : ℝ := x ^ (-((n : ℝ) + 2))
  (AConst n) ^ n * x ^ n *
    (lam4 ^ 2 * (w - b) ^ 2 + (lam2 ^ 2 - lam4 ^ 2) * (w - b - s * (j - r)) ^ 2)

/-! ## Section 1: Basic spherical measure, constants, and gauge continuity -/

private abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

private lemma cont_add {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x + g x) := hf.add hg

private lemma cont_sub {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x - g x) := hf.sub hg

private lemma cont_mul {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x * g x) := hf.mul hg

private lemma cont_pow {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) (k : ℕ) : Continuous (fun x => f x ^ k) := hf.pow k

private lemma cont_const_mul {α : Type*} [TopologicalSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Continuous f) : Continuous (fun x => c * f x) := continuous_const.mul hf

private lemma cont_mul_const {α : Type*} [TopologicalSpace α] {f : α → ℝ} (c : ℝ)
    (hf : Continuous f) : Continuous (fun x => f x * c) := hf.mul continuous_const

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma int_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma int_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (int_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma sphere_ne_zero {n : ℕ} (u : Sphere n) : u.1 ≠ 0 := by
  intro h
  have h1 : ‖u.1‖ = 1 := by simp
  simp [h] at h1

private lemma nontrivial_euclidean (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

private lemma sphereProb_isProbabilityMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (sphereProb n) := by
  have := nontrivial_euclidean n hn
  refine ⟨?_⟩
  rw [sphereProb, smul_apply, smul_eq_mul]
  have hne0 : (volume.toSphere (Set.univ : Set (Sphere n))) ≠ 0 := by
    rw [Measure.measure_univ_eq_zero.ne]
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
  have hnetop : (volume.toSphere (Set.univ : Set (Sphere n))) ≠ ∞ := measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hne0 hnetop

private lemma cont_integrable {n : ℕ} (hn : 1 ≤ n) {f : Sphere n → ℝ} (hf : Continuous f) :
    Integrable f (sphereProb n) := by
  have := sphereProb_isProbabilityMeasure hn
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma int_add_cont {n : ℕ} (hn : 1 ≤ n) {f g : Sphere n → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ θ, (f θ + g θ) ∂sphereProb n = (∫ θ, f θ ∂sphereProb n) + ∫ θ, g θ ∂sphereProb n :=
  integral_add (cont_integrable hn hf) (cont_integrable hn hg)

private lemma int_sub_cont {n : ℕ} (hn : 1 ≤ n) {f g : Sphere n → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ θ, (f θ - g θ) ∂sphereProb n = (∫ θ, f θ ∂sphereProb n) - ∫ θ, g θ ∂sphereProb n :=
  integral_sub (cont_integrable hn hf) (cont_integrable hn hg)

private def sphereEquivOfIsometry {m n : ℕ}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Sphere m ≃ₜ Sphere n where
  toFun u := ⟨e u.1, by simp⟩
  invFun v := ⟨e.symm v.1, by simp⟩
  left_inv u := by ext1; simp
  right_inv v := by ext1; simp
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

private lemma sphereProb_map_isometry {m n : ℕ} (hm : 1 ≤ m)
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (sphereEquivOfIsometry e) (sphereProb m) (sphereProb n) := by
  have := nontrivial_euclidean m hm
  have hdim : m = n := by
    have h1 := e.toLinearEquiv.finrank_eq
    simpa using h1
  subst hdim
  let f : Sphere m ≃ₜ Sphere m := sphereEquivOfIsometry e
  have hf_meas : Measurable f := f.continuous.measurable
  have hpres_vol : MeasurePreserving e volume volume := e.measurePreserving
  have hpres_toSphere : MeasurePreserving f volume.toSphere volume.toSphere := by
    refine ⟨hf_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hf_meas hs,
      Measure.toSphere_apply' volume (hf_meas hs),
      Measure.toSphere_apply' volume hs]
    congr 1
    have hset : Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere m → EuclideanSpace ℝ (Fin m)) '' (f ⁻¹' s)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere m → EuclideanSpace ℝ (Fin m)) '' s)) := by
      rw [← Set.image2_smul, ← Set.image2_smul]
      ext x
      simp only [Set.mem_preimage, Set.mem_image2, Set.mem_image]
      constructor
      · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨r, hr, e u.1, ⟨f u, hu, rfl⟩, (map_smul e r u.1).symm⟩
      · rintro ⟨r, hr, y, ⟨v, hv, rfl⟩, hxy⟩
        refine ⟨r, hr, e.symm v.1, ⟨f.symm v, ?_, rfl⟩, ?_⟩
        · simpa [f] using hv
        · apply e.injective
          rw [map_smul, e.apply_symm_apply]
          exact hxy
    have hs_cone : MeasurableSet (Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere m → EuclideanSpace ℝ (Fin m)) '' s)) := by
      have : Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere m → EuclideanSpace ℝ (Fin m)) '' s) =
          (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m))).symm) ''
            (s ×ˢ Iio ⟨1, Set.mem_Ioi.2 one_pos⟩) := by
        rw [← Set.image2_smul, Set.image_comp, Homeomorph.image_symm]
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Set.mem_Iio, Set.mem_image2]
        constructor
        · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨u, hu, rfl⟩, rfl⟩
          have hne : r • u.1 ≠ 0 := smul_ne_zero hr0.ne' (sphere_ne_zero u)
          refine ⟨⟨r • u.1, hne⟩, ?_, rfl⟩
          refine ⟨?_, ?_⟩
          · convert hu
            ext1
            rw [homeomorphUnitSphereProd_apply_fst_coe]
            have hu1 : ‖u.1‖ = 1 := by simp
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hu1, mul_one,
              inv_smul_smul₀ hr0.ne']
          · change ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m))) ⟨r • u.1, hne⟩).2.1 < 1
            rw [homeomorphUnitSphereProd_apply_snd_coe]
            have hu1 : ‖u.1‖ = 1 := by simp
            simpa [norm_smul, abs_of_pos hr0, hu1] using hr1
        · rintro ⟨⟨x, hx⟩, ⟨hu, hr1⟩, rfl⟩
          have hx0 : x ≠ 0 := hx
          have hr1' : ‖x‖ < 1 := by
            have : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m))) ⟨x, hx⟩).2.1 < 1 := hr1
            rwa [homeomorphUnitSphereProd_apply_snd_coe] at this
          refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hr1'⟩, ‖x‖⁻¹ • x, ?_, by simp [hx0]⟩
          refine ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩, ?_, rfl⟩
          convert hu
          ext1
          rw [homeomorphUnitSphereProd_apply_fst_coe]
      rw [this]
      exact ((MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comp
        (Homeomorph.measurableEmbedding _)).measurableSet_image.mpr
        (hs.prod measurableSet_Iio)
    rw [hset, hpres_vol.measure_preimage hs_cone.nullMeasurableSet]
  refine ⟨hf_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hf_meas hs, sphereProb, smul_apply, smul_apply,
    ← Measure.map_apply hf_meas hs, hpres_toSphere.map_eq]

private lemma sphereProb_map_neg {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (sphereEquivOfIsometry (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
      (sphereProb n) (sphereProb n) :=
  sphereProb_map_isometry hn (LinearIsometryEquiv.neg ℝ)

private lemma kappa_pos (m : ℕ) : 0 < kappa m := by
  unfold kappa
  positivity

private lemma aConst_pos (n : ℕ) : 0 < aConst n := by
  unfold aConst
  positivity

private lemma cConst_pos (n : ℕ) : 0 < ParallelSections.cConst n := by
  unfold ParallelSections.cConst
  have h1 := kappa_pos (n - 1)
  have h2 := kappa_pos n
  positivity

private lemma volume_real_unitBall_eq_kappa {m : ℕ} (hm : 1 ≤ m) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) = kappa m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  unfold kappa
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    ring_nf
  · ring_nf

private lemma symConvexBody_zero_mem_interior {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    (0 : Vec n) ∈ interior K := by
  obtain ⟨x₀, hx₀⟩ := hK.interiorNonempty
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀ ⊢
  obtain ⟨r, hr, hball⟩ := hx₀
  refine ⟨r, hr, fun y hy => ?_⟩
  have h1 : x₀ + y ∈ K := hball (by simpa [dist_eq_norm] using hy)
  have h2 : -x₀ + y ∈ K := by
    have hneg : x₀ - y ∈ K := hball (by simpa [dist_eq_norm, norm_neg] using hy)
    have := hK.symm _ hneg
    simpa [sub_eq_add_neg, add_comm] using this
  have hmid := hK.convex h1 h2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)
  have heq : (1 / 2 : ℝ) • (x₀ + y) + (1 / 2 : ℝ) • (-x₀ + y) = y := by
    ext i; simp; ring
  rwa [heq] at hmid

private lemma symConvexBody_mem_iff_gauge_le_one {n : ℕ} {K : Set (Vec n)}
    (hK : SymConvexBody K) (x : Vec n) : x ∈ K ↔ gauge K x ≤ 1 := by
  have h0 : K ∈ 𝓝 (0 : Vec n) := mem_interior_iff_mem_nhds.mp (symConvexBody_zero_mem_interior hK)
  have hcl : closure K = K := hK.compact.isClosed.closure_eq
  have hiff := gauge_le_one_iff_mem_closure hK.convex h0 (x := x)
  rw [hcl] at hiff
  exact hiff.symm

private lemma continuous_scaledGauge {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    Continuous (scaledGauge K) := by
  have h0 : K ∈ 𝓝 (0 : Vec n) := mem_interior_iff_mem_nhds.mp (symConvexBody_zero_mem_interior hK)
  have hg : Continuous (gauge K) := continuous_gauge hK.convex h0
  unfold scaledGauge
  exact continuous_const.mul (hg.comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp
    continuous_subtypeVal))

private def WFn {n : ℕ} (K : Set (Vec n)) (θ : Sphere n) : ℝ :=
  ParallelSections.cConst n * (scaledGauge K θ / aConst n) *
    (scaledGauge K θ) ^ (-(n : ℝ))

private def JFn {n : ℕ} (K : Set (Vec n)) (θ : Sphere n) : ℝ :=
  (scaledGauge K θ) ^ (-((n : ℝ) + 2))

private lemma continuous_WFn {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K) :
    Continuous (WFn K) := by
  have hX := continuous_scaledGauge hK.body
  have hpos : ∀ θ : Sphere n, scaledGauge K θ ≠ 0 := fun θ =>
    (lt_of_lt_of_le (aConst_pos n) (Spherical.scaledGauge_bounds hn hK θ).1).ne'
  unfold WFn
  exact (continuous_const.mul (hX.div_const _)).mul (hX.rpow_const fun θ => Or.inl (hpos θ))

private lemma continuous_JFn {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K) :
    Continuous (JFn K) := by
  have hX := continuous_scaledGauge hK.body
  have hpos : ∀ θ : Sphere n, scaledGauge K θ ≠ 0 := fun θ =>
    (lt_of_lt_of_le (aConst_pos n) (Spherical.scaledGauge_bounds hn hK θ).1).ne'
  unfold JFn
  exact hX.rpow_const fun θ => Or.inl (hpos θ)

/-! ## Section 2: Equatorial averaging operator `eqAvg` and polar formula for `centralVal` -/

private lemma finrank_orth_span_eq {n : ℕ} (v : Sphere n) :
    Module.finrank ℝ (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ = n - 1 := by
  have hv0 : v.1 ≠ 0 := sphere_ne_zero v
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n)))) = 1 :=
    finrank_span_singleton hv0
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))
  have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  omega

private def orthIso {n : ℕ} (v : Sphere n) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  let W := (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  let b := stdOrthonormalBasis ℝ W
  W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry

private lemma orthIso_apply {n : ℕ} (v : Sphere n)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ))) :
    orthIso v y = ∑ j, y.ofLp j •
      (stdOrthonormalBasis ℝ (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ j :
        EuclideanSpace ℝ (Fin n)) := by
  let W := (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  let b := stdOrthonormalBasis ℝ W
  have h1 : b.repr.symm y = ∑ j, y.ofLp j • b j := by
    apply b.repr.injective
    ext i
    simp [map_sum, map_smul, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal, Pi.single_apply]
  change ((b.repr.symm y : W) : EuclideanSpace ℝ (Fin n)) = _
  rw [h1, Submodule.coe_sum]
  rfl

private lemma orthIso_range {n : ℕ} (v : Sphere n) :
    LinearMap.range (orthIso v).toLinearMap =
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
  ext x
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, orthIso,
    LinearIsometry.coe_comp, Function.comp_apply, Submodule.coe_subtypeₗᵢ,
    LinearIsometryEquiv.coe_toLinearIsometry]
  constructor
  · rintro ⟨y, rfl⟩
    exact (stdOrthonormalBasis ℝ _).repr.symm y |>.2
  · intro hx
    refine ⟨(stdOrthonormalBasis ℝ _).repr ⟨x, hx⟩, ?_⟩
    simp

/-- Normalized equatorial averaging operator `R_eq` on `S^{n-1}`. -/
private def eqAvg {n : ℕ} (f : Sphere n → ℝ) (v : Sphere n) : ℝ :=
  ∫ u : Sphere (Module.finrank ℝ
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ),
    f ⟨orthIso v u.1, by simp⟩
      ∂sphereProb (Module.finrank ℝ
        (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ)

private lemma eqAvg_eq_of_isometry {n m : ℕ} (hn : 2 ≤ n) (f : Sphere n → ℝ) (v : Sphere n)
    (ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hrange : LinearMap.range ι.toLinearMap =
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ) :
    eqAvg f v = ∫ u : Sphere m, f ⟨ι u.1, by simp⟩ ∂sphereProb m := by
  let W := (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  have hm_eq : m = Module.finrank ℝ W := by
    have h1 := ι.toLinearMap.finrank_range_of_inj ι.injective
    rw [hrange] at h1
    simpa using h1.symm
  have hm1 : 1 ≤ m := by
    rw [hm_eq, finrank_orth_span_eq v]; omega
  let b := stdOrthonormalBasis ℝ W
  let ιW : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] W :=
    { toLinearMap := ι.toLinearMap.codRestrict W (fun x => by
        change ι.toLinearMap x ∈ (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
        rw [← hrange]; exact ⟨x, rfl⟩)
      norm_map' := fun x => ι.norm_map x }
  let eLin : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    b.repr.toLinearIsometry.comp ιW
  have he_surj : Function.Surjective eLin := by
    have hinj := eLin.injective
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) := by
      simp [hm_eq]
    exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hinj
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    LinearIsometryEquiv.ofSurjective eLin he_surj
  have he_apply : ∀ u : EuclideanSpace ℝ (Fin m), orthIso v (e u) = ι u := by
    intro u
    change ((b.repr.symm (b.repr (ιW u)) : W) : EuclideanSpace ℝ (Fin n)) = ι u
    rw [b.repr.symm_apply_apply]
    rfl
  have hpres := sphereProb_map_isometry hm1 e
  rw [eqAvg, ← hpres.integral_comp (sphereEquivOfIsometry e).measurableEmbedding]
  congr 1
  ext u
  congr 1
  ext1
  exact he_apply u.1

private lemma eqAvg_comp_isometry {n : ℕ} (hn : 2 ≤ n) (f : Sphere n → ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (v : Sphere n) :
    eqAvg (fun θ => f ⟨U θ.1, by simp⟩) v = eqAvg f ⟨U v.1, by simp⟩ := by
  let ι := U.toLinearIsometry.comp (orthIso v)
  have hrange : LinearMap.range ι.toLinearMap =
      (Submodule.span ℝ ({U v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
    ext x
    simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, ι,
      LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
    constructor
    · rintro ⟨y, rfl⟩
      rw [U.inner_map_map]
      have hy : orthIso v y ∈ LinearMap.range (orthIso v).toLinearMap := ⟨y, rfl⟩
      rw [orthIso_range v] at hy
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hy
    · intro hx
      have hpre : U.symm x ∈ (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        have h1 := U.inner_map_map (U.symm x) v.1
        rw [U.apply_symm_apply] at h1
        rw [← h1, hx]
      rw [← orthIso_range v] at hpre
      obtain ⟨y, hy⟩ := hpre
      refine ⟨y, ?_⟩
      change U (orthIso v y) = x
      rw [show orthIso v y = U.symm x from hy, U.apply_symm_apply]
  rw [eqAvg_eq_of_isometry hn f ⟨U v.1, by simp⟩ ι hrange]
  rfl

private def householderMap {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (hw : w ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => (2 * inner ℝ x w / ‖w‖ ^ 2) • w - x
      map_add' := fun x y => by
        rw [inner_add_left, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x => by
        simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub, smul_smul]
        congr 2; ring }
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
    intro x
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, norm_sub_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, RCLike.conj_to_real]
      have hcomm : inner ℝ w x = inner ℝ x w := real_inner_comm x w
      rw [hcomm]
      field_simp [hw2]
      ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let fi : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨f, hnorm⟩
  LinearIsometryEquiv.ofSurjective fi
    (LinearMap.injective_iff_surjective.mp fi.injective)

private lemma householderMap_apply_self {n : ℕ} (v₀ v : Sphere n) (h : v.1 + v₀.1 ≠ 0) :
    householderMap (v.1 + v₀.1) h v₀.1 = v.1 := by
  have hv₀ : ‖v₀.1‖ = 1 := by simp
  have hv : ‖v.1‖ = 1 := by simp
  have hden : ‖v.1 + v₀.1‖ ^ 2 = 2 * inner ℝ v₀.1 (v.1 + v₀.1) := by
    rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, hv, hv₀,
      real_inner_comm v₀.1 v.1]
    ring
  have hne : ‖v.1 + v₀.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  change (2 * inner ℝ v₀.1 (v.1 + v₀.1) / ‖v.1 + v₀.1‖ ^ 2) • (v.1 + v₀.1) - v₀.1 = v.1
  rw [← hden, div_self hne, one_smul, add_sub_cancel_right]

private lemma eqAvg_continuous {n : ℕ} (hn : 2 ≤ n) {f : Sphere n → ℝ} (hf : Continuous f) :
    Continuous (eqAvg f) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  let m := Module.finrank ℝ (Submodule.span ℝ ({v₀.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  have hm1 : 1 ≤ m := by dsimp only [m]; rw [finrank_orth_span_eq v₀]; omega
  have : IsProbabilityMeasure (sphereProb m) := sphereProb_isProbabilityMeasure hm1
  let Uset : Set (Sphere n) := {v | v.1 + v₀.1 ≠ 0}
  have hUopen : IsOpen Uset := isOpen_ne.preimage (continuous_subtypeVal.add continuous_const)
  have hv₀U : v₀ ∈ Uset := by
    change v₀.1 + v₀.1 ≠ 0
    intro h
    have : (2 : ℝ) • v₀.1 = 0 := by rw [two_smul]; exact h
    have hv0 : v₀.1 = 0 := (smul_eq_zero.mp this).resolve_left (by norm_num)
    exact sphere_ne_zero v₀ hv0
  let F : Sphere n → Sphere m → ℝ := fun v u =>
    if h : v.1 + v₀.1 ≠ 0 then
      f ⟨householderMap (v.1 + v₀.1) h (orthIso v₀ u.1), by simp⟩
    else 0
  have hEq : ∀ᶠ v in 𝓝 v₀, eqAvg f v = ∫ u : Sphere m, F v u ∂sphereProb m := by
    filter_upwards [hUopen.mem_nhds hv₀U] with v hv
    have hv' : v.1 + v₀.1 ≠ 0 := hv
    have hcomp := eqAvg_comp_isometry hn f (householderMap (v.1 + v₀.1) hv') v₀
    have hv_eq : (⟨householderMap (v.1 + v₀.1) hv' v₀.1, by simp⟩ : Sphere n) = v := by
      ext1; exact householderMap_apply_self v₀ v hv'
    rw [hv_eq] at hcomp
    rw [← hcomp, eqAvg]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [F, hv']
  refine ContinuousAt.congr ?_ (hEq.mono fun _ h => h.symm)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ θ : Sphere n, ‖f θ‖ ≤ M := by
    have hcomp := (isCompact_univ (X := Sphere n)).image hf.norm
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨M, fun θ => ?_⟩
    have := hM ⟨θ, Set.mem_univ _, rfl⟩
    simpa [Real.norm_eq_abs] using this
  refine continuousAt_of_dominated (bound := fun _ : Sphere m => M) ?_ ?_ (integrable_const M) ?_
  · filter_upwards [hUopen.mem_nhds hv₀U] with v hv
    have hv' : v.1 + v₀.1 ≠ 0 := hv
    have hcont_u : Continuous (F v) := by
      have : F v = fun u => f ⟨householderMap (v.1 + v₀.1) hv' (orthIso v₀ u.1), by simp⟩ := by
        ext u; simp [F, hv']
      rw [this]
      exact hf.comp (((householderMap (v.1 + v₀.1) hv').continuous.comp
        ((orthIso v₀).continuous.comp continuous_subtypeVal)).subtype_mk _)
    exact hcont_u.aestronglyMeasurable
  · filter_upwards [hUopen.mem_nhds hv₀U] with v hv
    have hv' : v.1 + v₀.1 ≠ 0 := hv
    filter_upwards with u
    have hFu : F v u = f ⟨householderMap (v.1 + v₀.1) hv' (orthIso v₀ u.1), by simp⟩ := by
      simp [F, hv']
    rw [hFu]
    exact hM _
  · filter_upwards with u
    let g : Sphere n → EuclideanSpace ℝ (Fin n) := fun v =>
      (2 * inner ℝ (orthIso v₀ u.1) (v.1 + v₀.1) / ‖v.1 + v₀.1‖ ^ 2) • (v.1 + v₀.1) -
        orthIso v₀ u.1
    have hg_cont : ContinuousAt g v₀ := by
      have hsum : ContinuousAt (fun v : Sphere n => v.1 + v₀.1) v₀ :=
        continuousAt_subtypeVal.add continuousAt_const
      have hden : ‖v₀.1 + v₀.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀U)
      refine (((continuousAt_const.mul (continuousAt_const.inner hsum)).div
        (hsum.norm.pow 2) hden).smul hsum).sub continuousAt_const
    have hnorm_g : ∀ v : Sphere n, v.1 + v₀.1 ≠ 0 → ‖g v‖ = 1 := fun v hv => by
      have : g v = householderMap (v.1 + v₀.1) hv (orthIso v₀ u.1) := rfl
      rw [this]; simp
    let gSub : Sphere n → Sphere n := fun v =>
      ⟨if h : v.1 + v₀.1 ≠ 0 then g v else v₀.1, by
        split_ifs with h
        · simp [hnorm_g v h]
        · exact v₀.2⟩
    have hgSub_cont : ContinuousAt gSub v₀ := by
      have hval : ContinuousAt (fun v : Sphere n => (gSub v).1) v₀ := by
        refine hg_cont.congr ?_
        filter_upwards [hUopen.mem_nhds hv₀U] with v hv
        have hv' : v.1 + v₀.1 ≠ 0 := hv
        simp [gSub, hv']
      rw [Metric.continuousAt_iff] at hval ⊢
      exact hval
    have hcont_f : ContinuousAt (fun v : Sphere n => f (gSub v)) v₀ :=
      (hf.continuousAt).comp hgSub_cont
    refine hcont_f.congr ?_
    filter_upwards [hUopen.mem_nhds hv₀U] with v hv
    have hv' : v.1 + v₀.1 ≠ 0 := hv
    have h1 : F v u = f ⟨householderMap (v.1 + v₀.1) hv' (orthIso v₀ u.1), by simp⟩ := by
      simp [F, hv']
    have h2 : gSub v = ⟨householderMap (v.1 + v₀.1) hv' (orthIso v₀ u.1), by simp⟩ := by
      ext1; simp [gSub, hv', g, householderMap]
    rw [h1, h2]

private lemma eqAvg_const {n : ℕ} (hn : 2 ≤ n) (c : ℝ) (v : Sphere n) :
    eqAvg (fun _ => c) v = c := by
  have hm1 : 1 ≤ Module.finrank ℝ
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
    rw [finrank_orth_span_eq v]; omega
  have := sphereProb_isProbabilityMeasure hm1
  simp [eqAvg]

private lemma eqAvg_add {n : ℕ} (hn : 2 ≤ n) {f g : Sphere n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (v : Sphere n) :
    eqAvg (fun θ => f θ + g θ) v = eqAvg f v + eqAvg g v := by
  have hm1 : 1 ≤ Module.finrank ℝ
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
    rw [finrank_orth_span_eq v]; omega
  unfold eqAvg
  exact int_add_cont hm1
    (hf.comp (((orthIso v).continuous.comp continuous_subtypeVal).subtype_mk _))
    (hg.comp (((orthIso v).continuous.comp continuous_subtypeVal).subtype_mk _))

private lemma eqAvg_sub {n : ℕ} (hn : 2 ≤ n) {f g : Sphere n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (v : Sphere n) :
    eqAvg (fun θ => f θ - g θ) v = eqAvg f v - eqAvg g v := by
  have hm1 : 1 ≤ Module.finrank ℝ
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
    rw [finrank_orth_span_eq v]; omega
  unfold eqAvg
  exact int_sub_cont hm1
    (hf.comp (((orthIso v).continuous.comp continuous_subtypeVal).subtype_mk _))
    (hg.comp (((orthIso v).continuous.comp continuous_subtypeVal).subtype_mk _))

private lemma eqAvg_finset_sum {n : ℕ} {ι : Type*} (hn : 2 ≤ n) (s : Finset ι)
    (f : ι → Sphere n → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) (v : Sphere n) :
    eqAvg (fun θ => ∑ i ∈ s, f i θ) v = ∑ i ∈ s, eqAvg (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [eqAvg_const hn 0 v]
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun θ => ∑ i ∈ s, f i θ) :=
      cont_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun θ => ∑ i ∈ insert a s, f i θ) =
        fun θ => f a θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [heq, eqAvg_add hn hfa hfs v, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma abs_eqAvg_le {n : ℕ} (hn : 2 ≤ n) {f : Sphere n → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ θ, |f θ| ≤ M) (v : Sphere n) :
    |eqAvg f v| ≤ M := by
  have hm1 : 1 ≤ Module.finrank ℝ
      (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
    rw [finrank_orth_span_eq v]; omega
  have := sphereProb_isProbabilityMeasure hm1
  unfold eqAvg
  calc
    |∫ u, f ⟨orthIso v u.1, by simp⟩ ∂sphereProb _|
        ≤ ∫ u, |f ⟨orthIso v u.1, by simp⟩| ∂sphereProb _ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _u, M ∂sphereProb _ :=
          integral_mono
            (cont_integrable hm1
              (hf.abs.comp (((orthIso v).continuous.comp continuous_subtypeVal).subtype_mk (fun u => by simp))))
            (integrable_const M) (fun u => hM _)
    _ = M := by simp

private lemma centralVal_eq_eqAvg {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Sphere n) :
    ParallelSections.centralVal K v = (QVal K)⁻¹ * eqAvg (WFn K) v := by
  let W := (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  let m := Module.finrank ℝ W
  have hm : m = n - 1 := finrank_orth_span_eq v
  have hm1 : 1 ≤ m := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclidean m hm1
  have : IsProbabilityMeasure (sphereProb m) := sphereProb_isProbabilityMeasure hm1
  unfold ParallelSections.centralVal ParallelSections.sectionDensity
  simp only [le_refl, ↓reduceDIte, mul_zero, zero_smul, zero_add]
  let Sv : Set (EuclideanSpace ℝ (Fin m)) := {y | (orthIso v y).ofLp ∈ K}
  have hvol_eq : volume.real {y : Fin m → ℝ |
      (∑ j, y j • (stdOrthonormalBasis ℝ W j : EuclideanSpace ℝ (Fin n)).ofLp) ∈ K} =
      volume.real Sv := by
    have hpre : {y : Fin m → ℝ |
        (∑ j, y j • (stdOrthonormalBasis ℝ W j : EuclideanSpace ℝ (Fin n)).ofLp) ∈ K} =
        (@WithLp.toLp 2 (Fin m → ℝ)) ⁻¹' Sv := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Sv, orthIso_apply]
      have hvec : (∑ j, y j • (stdOrthonormalBasis ℝ W j : EuclideanSpace ℝ (Fin n)).ofLp) =
          (∑ j, y j • (stdOrthonormalBasis ℝ W j : EuclideanSpace ℝ (Fin n))).ofLp := by
        ext i
        simp [Finset.sum_apply]
      rw [hvec]
    rw [hpre, Measure.real, Measure.real,
      (PiLp.volume_preserving_toLp (Fin m)).measure_preimage]
    have hclosed : IsClosed Sv :=
      hK.body.compact.isClosed.preimage
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp (orthIso v).continuous)
    exact hclosed.measurableSet.nullMeasurableSet
  rw [hvol_eq]
  let R : Sphere m → ℝ := fun u =>
    Real.sqrt ((n : ℝ) + 2) / scaledGauge K ⟨orthIso v u.1, by simp⟩
  have hR_pos : ∀ u : Sphere m, 0 < R u := fun u => by
    have hX : 0 < scaledGauge K ⟨orthIso v u.1, by simp⟩ :=
      lt_of_lt_of_le (aConst_pos n) (Spherical.scaledGauge_bounds hn hK ⟨orthIso v u.1, by simp⟩).1
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) hX
  have hR_cont : Continuous R :=
    continuous_const.div
      ((continuous_scaledGauge hK.body).comp
        (((orthIso v).continuous.comp continuous_subtypeVal).subtype_mk _))
      (fun u => (lt_of_lt_of_le (aConst_pos n)
        (Spherical.scaledGauge_bounds hn hK ⟨orthIso v u.1, by simp⟩).1).ne')
  have hvol_Sv : volume Sv =
      ∫⁻ u : Sphere m, ENNReal.ofReal ((R u) ^ m / (m : ℝ)) ∂volume.toSphere := by
    have hmp := (volume : Measure (EuclideanSpace ℝ (Fin m))).measurePreserving_homeomorphUnitSphereProd
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m by simp] at hmp
    have h0 : volume (Sv \ {0}) = volume Sv := measure_sdiff_null (measure_singleton 0)
    rw [← h0]
    let A : Set (Sphere m × Set.Ioi (0 : ℝ)) := {p | p.2.1 ≤ R p.1}
    have hA_meas : MeasurableSet A :=
      isClosed_le (continuous_subtypeVal.comp continuous_snd) (hR_cont.comp continuous_fst)
        |>.measurableSet
    have hpre_A : (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m))).symm) '' A =
        Sv \ {0} := by
      ext x
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Function.comp_apply]
      constructor
      · rintro ⟨⟨u, ⟨r, hr⟩⟩, hrle, rfl⟩
        have hxr : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m))).symm (u, ⟨r, hr⟩)).1 =
            r • u.1 := rfl
        rw [hxr]
        refine ⟨?_, smul_ne_zero (Set.mem_Ioi.mp hr).ne' (sphere_ne_zero u)⟩
        change (orthIso v (r • u.1)).ofLp ∈ K
        rw [symConvexBody_mem_iff_gauge_le_one hK.body, map_smul]
        change gauge K (r • (orthIso v u.1).ofLp) ≤ 1
        rw [gauge_smul_of_nonneg (Set.mem_Ioi.mp hr).le]
        have hg_eq : gauge K (orthIso v u.1).ofLp = (R u)⁻¹ := by
          simp only [R, scaledGauge, inv_div]
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
        rw [hg_eq, smul_eq_mul, mul_inv_le_iff₀ (hR_pos u), one_mul]
        exact hrle
      · rintro ⟨hxK, hx0⟩
        let u : Sphere m := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩
        let r : Set.Ioi (0 : ℝ) := ⟨‖x‖, norm_pos_iff.mpr hx0⟩
        refine ⟨(u, r), ?_, ?_⟩
        · change ‖x‖ ≤ R u
          have hxle : gauge K (orthIso v x).ofLp ≤ 1 :=
            (symConvexBody_mem_iff_gauge_le_one hK.body _).mp hxK
          have hxu : x = ‖x‖ • u.1 := by simp [u, hx0]
          rw [hxu, map_smul] at hxle
          change gauge K (‖x‖ • (orthIso v u.1).ofLp) ≤ 1 at hxle
          rw [gauge_smul_of_nonneg (norm_nonneg x)] at hxle
          have hg_eq : gauge K (orthIso v u.1).ofLp = (R u)⁻¹ := by
            simp only [R, scaledGauge, inv_div]
            rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
          rw [hg_eq, smul_eq_mul, mul_inv_le_iff₀ (hR_pos u), one_mul] at hxle
          exact hxle
        · change ‖x‖ • (‖x‖⁻¹ • x) = x
          simp [hx0]
    have hvol_A : volume (Sv \ {0}) =
        (volume.toSphere.prod (Measure.volumeIoiPow (m - 1))) A := by
      rw [← hmp.measure_preimage hA_meas.nullMeasurableSet]
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun s hs => (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).measurableSet_image.mpr hs) _
        ((homeomorphUnitSphereProd _).measurable hA_meas)]
      congr 1
      rw [← hpre_A, Set.image_comp, Homeomorph.image_symm]
    rw [hvol_A, Measure.prod_apply hA_meas]
    refine lintegral_congr fun u => ?_
    have hsec : Prod.mk u ⁻¹' A = Set.Iic ⟨R u, hR_pos u⟩ := rfl
    rw [hsec]
    have hIic : Measure.volumeIoiPow (m - 1) (Set.Iic ⟨R u, hR_pos u⟩) =
        Measure.volumeIoiPow (m - 1) (Set.Iio ⟨R u, hR_pos u⟩) := by
      have hunion : Set.Iic (⟨R u, hR_pos u⟩ : Set.Ioi (0 : ℝ)) =
          Set.Iio ⟨R u, hR_pos u⟩ ∪ {⟨R u, hR_pos u⟩} := Set.Iio_union_right.symm
      have hsing : Measure.volumeIoiPow (m - 1) ({⟨R u, hR_pos u⟩} : Set (Set.Ioi (0 : ℝ))) = 0 := by
        rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton _)]
        have hzero : (volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) {⟨R u, hR_pos u⟩} = 0 := by
          rw [Measure.comap_apply _ Subtype.val_injective
            (fun s hs => (MeasurableEmbedding.subtypeVal measurableSet_Ioi).measurableSet_image.mpr hs) _
            (measurableSet_singleton _)]
          simp
        rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
      rw [hunion]
      exact le_antisymm
        ((measure_union_le _ _).trans (by rw [hsing, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [hIic, Measure.volumeIoiPow_apply_Iio]
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      rw [Nat.cast_sub hm1]; simp
    rw [hm_sub, hcast]
  have hvol_real_Sv : volume.real Sv =
      kappa (n - 1) * ∫ u : Sphere m, (R u) ^ m ∂sphereProb m := by
    rw [Measure.real, hvol_Sv]
    have hint_R : Integrable (fun u : Sphere m => (R u) ^ m / (m : ℝ)) volume.toSphere :=
      ((hR_cont.pow m).div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_R
      (ae_of_all _ fun u => div_nonneg (pow_nonneg (hR_pos u).le _) (Nat.cast_nonneg _)),
      ENNReal.toReal_ofReal (integral_nonneg fun u =>
        div_nonneg (pow_nonneg (hR_pos u).le _) (Nat.cast_nonneg _))]
    have hball := volume_real_unitBall_eq_kappa hm1
    have hprob_int : ∫ u : Sphere m, (R u) ^ m ∂sphereProb m =
        ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ)⁻¹ *
          ∫ u : Sphere m, (R u) ^ m ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere := by
      rw [sphereProb, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, Measure.real]
    have htot_eq : (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ = (m : ℝ) * kappa m := by
      rw [Measure.toSphere_real_apply_univ, hball]; simp
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hkm_pos : 0 < kappa m := kappa_pos m
    rw [hprob_int, htot_eq, integral_div, ← hm]
    field_simp [hm_pos.ne', hkm_pos.ne']
  rw [hvol_real_Sv]
  have hQpos : 0 < QVal K := Spherical.eq_iso_pos (by omega) hK
  have hvolK : volume.real K = QVal K * (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) := by
    have hv := Spherical.eq_iso_vol (by omega) hK
    have hden : ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne' (kappa_pos n).ne'
    rw [hv, div_mul_cancel₀ _ hden]
  rw [hvolK, eqAvg, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  set x := scaledGauge K ⟨orthIso v u.1, by simp⟩
  have hxpos : 0 < x := lt_of_lt_of_le (aConst_pos n)
    (Spherical.scaledGauge_bounds hn hK ⟨orthIso v u.1, by simp⟩).1
  have hkn_pos : 0 < kappa n := kappa_pos n
  have hH_rel : HConst n / Real.sqrt ((n : ℝ) + 2) = (aConst n)⁻¹ := by
    unfold HConst aConst
    rw [← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
    congr 1
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1, hn2]
  have hrpow_num : Real.sqrt ((n : ℝ) + 2) ^ m / ((n : ℝ) + 2) ^ ((n : ℝ) / 2) =
      (Real.sqrt ((n : ℝ) + 2))⁻¹ := by
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn2.le,
      ← Real.rpow_sub hn2, ← Real.rpow_neg hn2.le]
    congr 1
    have hmc : (m : ℝ) = (n : ℝ) - 1 := by rw [hm, Nat.cast_sub (by omega)]; simp
    rw [hmc]; ring
  have hrpow_x : x ^ (-(m : ℝ)) = x * x ^ (-(n : ℝ)) := by
    have hmc : (m : ℝ) = (n : ℝ) - 1 := by rw [hm, Nat.cast_sub (by omega)]; simp
    rw [hmc, show -((n : ℝ) - 1) = 1 + -(n : ℝ) by ring, Real.rpow_add hxpos, Real.rpow_one]
  have hRm : (R u) ^ m = Real.sqrt ((n : ℝ) + 2) ^ m * x ^ (-(m : ℝ)) := by
    simp only [R, x, div_pow]
    rw [div_eq_mul_inv, ← Real.rpow_natCast x m, ← Real.rpow_neg hxpos.le]
  rw [hRm, hrpow_x]
  unfold WFn ParallelSections.cConst
  have hrpow_pos : 0 < ((n : ℝ) + 2) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  calc
    2 * HConst n / (QVal K * (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n)) * kappa (n - 1) *
        (Real.sqrt ((n : ℝ) + 2) ^ m * (x * x ^ (-(n : ℝ))))
      = (QVal K)⁻¹ * (2 * kappa (n - 1) / kappa n) *
          (HConst n * (Real.sqrt ((n : ℝ) + 2) ^ m / ((n : ℝ) + 2) ^ ((n : ℝ) / 2))) *
          (x * x ^ (-(n : ℝ))) := by
          field_simp [hQpos.ne', hrpow_pos.ne', hkn_pos.ne']
    _ = (QVal K)⁻¹ * (2 * kappa (n - 1) / kappa n) *
          (HConst n / Real.sqrt ((n : ℝ) + 2)) * (x * x ^ (-(n : ℝ))) := by
          rw [hrpow_num, ← div_eq_mul_inv]
    _ = (QVal K)⁻¹ * (2 * kappa (n - 1) / kappa n * (x / aConst n) * x ^ (-(n : ℝ))) := by
          rw [hH_rel]; ring

/-! ## Section 3: Polynomials, Laplacian, Fischer inner product, and Harmonic Decomposition -/

private lemma weight_one_eq_sum {n : ℕ} (s : Fin n →₀ ℕ) :
    (Finsupp.weight (1 : Fin n → ℕ)) s = ∑ i : Fin n, s i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

private lemma isHomogeneous_sum_eq {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) {s : Fin n →₀ ℕ} (hs : s ∈ p.support) :
    ∑ i : Fin n, s i = d := by
  rw [← weight_one_eq_sum]
  exact hp (MvPolynomial.mem_support_iff.mp hs)

private lemma isHomogeneous_monomial_of_sum {n d : ℕ} {s : Fin n →₀ ℕ} (c : ℝ)
    (hs : ∑ i : Fin n, s i = d) :
    (MvPolynomial.monomial s c).IsHomogeneous d := by
  refine MvPolynomial.isHomogeneous_monomial c ?_
  rw [Finsupp.degree, ← hs]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

private def Rsq (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.X i ^ 2

private lemma eval_Rsq {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (Rsq n) = ∑ i : Fin n, x i ^ 2 := by
  simp [Rsq]

private lemma eval_Rsq_sphere {n : ℕ} (θ : Sphere n) :
    MvPolynomial.eval θ.1.ofLp (Rsq n) = 1 := by
  rw [eval_Rsq]
  have h1 : ‖θ.1‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [Real.norm_eq_abs, sq_abs] using h1

private lemma isHomogeneous_Rsq (n : ℕ) : (Rsq n).IsHomogeneous 2 := by
  unfold Rsq
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2

private lemma Rsq_ne_zero {n : ℕ} (hn : 1 ≤ n) : Rsq n ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : ℝ))) h
  simp only [eval_Rsq, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, map_zero] at this
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith

private def laplacian (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, (MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap

private lemma laplacian_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    laplacian n p = ∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) := by
  simp [laplacian, LinearMap.sum_apply]

private lemma pderiv_isHomogeneous_succ {n d : ℕ} (i : Fin n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (d + 1)) : (MvPolynomial.pderiv i p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.pderiv_monomial]
  have hdeg : ∑ j : Fin n, s j = d + 1 := isHomogeneous_sum_eq hp hs
  by_cases hsi : s i = 0
  · simp [hsi, MvPolynomial.isHomogeneous_zero]
  · refine isHomogeneous_monomial_of_sum _ ?_
    let s' : Fin n →₀ ℕ := s - Finsupp.single i 1
    have hsum : (∑ j : Fin n, s' j) + 1 = ∑ j : Fin n, s j := by
      have h1 : ∀ j : Fin n, s' j + (Finsupp.single i 1 : Fin n →₀ ℕ) j = s j := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [s']; omega
        · simp [s', Finsupp.single_apply, hj, Ne.symm hj]
      calc
        (∑ j : Fin n, s' j) + 1
            = (∑ j : Fin n, s' j) + ∑ j : Fin n, (Finsupp.single i 1 : Fin n →₀ ℕ) j := by
              simp
        _ = ∑ j : Fin n, (s' j + (Finsupp.single i 1 : Fin n →₀ ℕ) j) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ j : Fin n, s j := Finset.sum_congr rfl fun j _ => h1 j
    change ∑ j : Fin n, s' j = d
    omega

private lemma pderiv_isHomogeneous_zero {n : ℕ} (i : Fin n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous 0) : MvPolynomial.pderiv i p = 0 := by
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hdeg : ∑ j : Fin n, s j = 0 := isHomogeneous_sum_eq hp hs
  have hs0 : s = 0 := by
    ext j
    have hle : s j ≤ ∑ k : Fin n, s k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have : s j = 0 := by omega
    simp [this]
  simp [hs0]

private lemma laplacian_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (d + 2)) : (laplacian n p).IsHomogeneous d := by
  rw [laplacian_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    pderiv_isHomogeneous_succ i (pderiv_isHomogeneous_succ i hp)

private lemma laplacian_isHomogeneous_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous 0) : laplacian n p = 0 := by
  rw [laplacian_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [pderiv_isHomogeneous_zero i hp, map_zero]

private lemma laplacian_isHomogeneous_one {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous 1) : laplacian n p = 0 := by
  rw [laplacian_apply]
  exact Finset.sum_eq_zero fun i _ => pderiv_isHomogeneous_zero i (pderiv_isHomogeneous_succ i hp)

private def fischer {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ s ∈ p.support, (∏ i : Fin n, ((s i).factorial : ℝ)) * p.coeff s * q.coeff s

private lemma fischer_eq_sum_of_subset {n : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    {S : Finset (Fin n →₀ ℕ)} (hS : p.support ⊆ S) :
    fischer p q = ∑ s ∈ S, (∏ i : Fin n, ((s i).factorial : ℝ)) * p.coeff s * q.coeff s := by
  unfold fischer
  refine Finset.sum_subset hS fun s _ hs => ?_
  simp [MvPolynomial.notMem_support_iff.mp hs]

private lemma fischer_symm {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischer p q = fischer q p := by
  rw [fischer_eq_sum_of_subset p q Finset.subset_union_left,
    fischer_eq_sum_of_subset q p Finset.subset_union_right]
  refine Finset.sum_congr rfl fun s _ => by ring

private lemma fischer_add_left {n : ℕ} (p₁ p₂ q : MvPolynomial (Fin n) ℝ) :
    fischer (p₁ + p₂) q = fischer p₁ q + fischer p₂ q := by
  let S := p₁.support ∪ p₂.support
  have h12 : (p₁ + p₂).support ⊆ S := MvPolynomial.support_add
  rw [fischer_eq_sum_of_subset (p₁ + p₂) q h12,
    fischer_eq_sum_of_subset p₁ q Finset.subset_union_left,
    fischer_eq_sum_of_subset p₂ q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring

private lemma fischer_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (q : MvPolynomial (Fin n) ℝ) :
    fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer]
  | insert a s ha ih => rw [Finset.sum_insert ha, fischer_add_left, ih, Finset.sum_insert ha]

private lemma fischer_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : MvPolynomial (Fin n) ℝ) (g : ι → MvPolynomial (Fin n) ℝ) :
    fischer p (∑ i ∈ s, g i) = ∑ i ∈ s, fischer p (g i) := by
  rw [fischer_symm, fischer_sum_left]
  exact Finset.sum_congr rfl fun i _ => fischer_symm _ _

private lemma fischer_monomial_monomial {n : ℕ} (s t : Fin n →₀ ℕ) (a b : ℝ) :
    fischer (MvPolynomial.monomial s a) (MvPolynomial.monomial t b) =
      if s = t then (∏ i : Fin n, ((s i).factorial : ℝ)) * a * b else 0 := by
  rw [fischer_eq_sum_of_subset _ _ (MvPolynomial.support_monomial_subset (s := s) (a := a))]
  simp only [Finset.sum_singleton]
  by_cases h : s = t
  · subst h; simp [MvPolynomial.coeff_monomial]
  · simp [MvPolynomial.coeff_monomial, h, Ne.symm h]

private lemma fischer_X_mul {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    fischer (MvPolynomial.X i * p) q = fischer p (MvPolynomial.pderiv i q) := by
  rw [p.as_sum, q.as_sum, Finset.mul_sum, map_sum, fischer_sum_left, fischer_sum_left]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fischer_sum_right, fischer_sum_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.pderiv_monomial, fischer_monomial_monomial, fischer_monomial_monomial]
  by_cases hti : t i = 0
  · simp only [hti, Nat.cast_zero, mul_zero, ite_self]
    have hne : Finsupp.single i 1 + s ≠ t := by
      intro heq
      have := congrArg (fun f : Fin n →₀ ℕ => f i) heq
      simp [hti] at this
    simp [hne]
  · have hiff : Finsupp.single i 1 + s = t ↔ s = t - Finsupp.single i 1 := by
      constructor
      · intro h; ext j
        have := congrArg (fun f : Fin n →₀ ℕ => f j) h
        by_cases hj : j = i
        · subst hj; simp at this ⊢; omega
        · simp [Finsupp.single_apply, hj, Ne.symm hj] at this ⊢; omega
      · intro h; subst h; rw [add_comm, Finsupp.sub_add_single_one_cancel hti]
    by_cases hst : s = t - Finsupp.single i 1
    · have hst' : Finsupp.single i 1 + s = t := hiff.mpr hst
      rw [if_pos hst', if_pos hst, hst']
      have hprod : (∏ j : Fin n, ((t j).factorial : ℝ)) =
          (t i : ℝ) * ∏ j : Fin n, ((s j).factorial : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hti_eq : t i = s i + 1 := by
          have := congrArg (fun f : Fin n →₀ ℕ => f i) hst'
          simp at this; omega
        have hfac : ((t i).factorial : ℝ) = (t i : ℝ) * ((s i).factorial : ℝ) := by
          rw [hti_eq, Nat.factorial_succ]; push_cast; ring
        rw [hfac, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have htj : t j = s j := by
          have := congrArg (fun f : Fin n →₀ ℕ => f j) hst'
          simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg hji, zero_add] at this
          exact this.symm
        rw [htj]
      rw [hprod]; ring
    · have hst' : Finsupp.single i 1 + s ≠ t := fun h => hst (hiff.mp h)
      simp [hst', hst]

private lemma fischer_Rsq_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischer (Rsq n * p) q = fischer p (laplacian n q) := by
  rw [Rsq, Finset.sum_mul, fischer_sum_left, laplacian_apply, fischer_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, mul_assoc, fischer_X_mul, fischer_X_mul]

private lemma fischer_self_eq_zero_iff {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    fischer p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    unfold fischer at h
    have hnonneg : ∀ s ∈ p.support,
        0 ≤ (∏ i : Fin n, ((s i).factorial : ℝ)) * p.coeff s * p.coeff s := fun s _ => by
      have h1 : 0 ≤ ∏ i : Fin n, ((s i).factorial : ℝ) :=
        Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
      have h2 : p.coeff s * p.coeff s = (p.coeff s) ^ 2 := (sq _).symm
      rw [mul_assoc, h2]
      exact mul_nonneg h1 (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
    ext s
    by_cases hs : s ∈ p.support
    · have h0 := hall s hs
      have hpos : (0 : ℝ) < ∏ i : Fin n, ((s i).factorial : ℝ) :=
        Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hsq : (p.coeff s) ^ 2 = 0 := by
        rw [mul_assoc, ← sq] at h0
        exact (mul_eq_zero.mp h0).resolve_left hpos.ne'
      simp [sq_eq_zero_iff.mp hsq]
    · simp [MvPolynomial.notMem_support_iff.mp hs]
  · rintro rfl; simp [fischer]

private lemma finiteDimensional_homogeneousSubmodule (n d : ℕ) :
    FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ d) := by
  classical
  let toExp : (Fin n → Fin (d + 1)) → (Fin n →₀ ℕ) :=
    fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i).1)
  let S : Finset (MvPolynomial (Fin n) ℝ) :=
    Finset.univ.image (fun f => MvPolynomial.monomial (toExp f) (1 : ℝ))
  have hle : MvPolynomial.homogeneousSubmodule (Fin n) ℝ d ≤
      Submodule.span ℝ (S : Set (MvPolynomial (Fin n) ℝ)) := by
    intro p hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hdeg : ∑ i : Fin n, s i = d := isHomogeneous_sum_eq hp hs
    let f : Fin n → Fin (d + 1) := fun i => ⟨s i, by
      have hle_i : s i ≤ ∑ j : Fin n, s j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
    have hsf : toExp f = s := by
      ext i; simp [toExp, f]
    have hmem : MvPolynomial.monomial s (1 : ℝ) ∈ S := by
      rw [← hsf]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ f)
    have hsmul : MvPolynomial.monomial s (p.coeff s) =
        p.coeff s • MvPolynomial.monomial s (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  have : FiniteDimensional ℝ (Submodule.span ℝ (S : Set (MvPolynomial (Fin n) ℝ))) :=
    FiniteDimensional.span_of_finite ℝ S.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

private lemma fischer_decomp_step {n k : ℕ} (hn : 1 ≤ n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (k + 2)) :
    ∃ h q : MvPolynomial (Fin n) ℝ,
      h.IsHomogeneous (k + 2) ∧ laplacian n h = 0 ∧ q.IsHomogeneous k ∧ p = h + Rsq n * q := by
  have := finiteDimensional_homogeneousSubmodule n k
  let Vk := MvPolynomial.homogeneousSubmodule (Fin n) ℝ k
  let M : Vk →ₗ[ℝ] Vk :=
    { toFun := fun q => ⟨laplacian n (Rsq n * q.1),
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (laplacian_isHomogeneous (by
            simpa [add_comm] using (isHomogeneous_Rsq n).mul
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mp q.2)))⟩
      map_add' := fun a b => by ext1; simp [mul_add, map_add]
      map_smul' := fun c a => by ext1; simp [mul_smul_comm, map_smul] }
  have hMinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h0 : laplacian n (Rsq n * q.1) = 0 := congrArg Subtype.val hq
    have hf0 : fischer (Rsq n * q.1) (Rsq n * q.1) = 0 := by
      rw [fischer_Rsq_mul, h0, fischer_symm]; simp [fischer]
    have hmul0 : Rsq n * q.1 = 0 := (fischer_self_eq_zero_iff _).mp hf0
    have hq0 : q.1 = 0 := (mul_eq_zero.mp hmul0).resolve_left (Rsq_ne_zero hn)
    ext1; exact hq0
  have hMsurj : Function.Surjective M := LinearMap.injective_iff_surjective.mp hMinj
  let lp : Vk := ⟨laplacian n p,
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (laplacian_isHomogeneous hp)⟩
  obtain ⟨q, hq⟩ := hMsurj lp
  have hq_hom : q.1.IsHomogeneous k := (MvPolynomial.mem_homogeneousSubmodule _ _).mp q.2
  have hRq_hom : (Rsq n * q.1).IsHomogeneous (k + 2) := by
    simpa [add_comm] using (isHomogeneous_Rsq n).mul hq_hom
  refine ⟨p - Rsq n * q.1, q.1, hp.sub hRq_hom, ?_, hq_hom, by ring⟩
  rw [map_sub, sub_eq_zero]
  exact (congrArg Subtype.val hq).symm

private lemma harmonic_decomp_homogeneous_on_sphere {n : ℕ} (hn : 1 ≤ n) :
    ∀ d (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous d →
      ∃ h : ℕ → MvPolynomial (Fin n) ℝ,
        (∀ j, (h j).IsHomogeneous j ∧ laplacian n (h j) = 0) ∧
        (∀ j > d, h j = 0) ∧
        ∀ θ : Sphere n, MvPolynomial.eval θ.1.ofLp p =
          ∑ j ∈ Finset.range (d + 1), MvPolynomial.eval θ.1.ofLp (h j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hp
    match d with
    | 0 =>
      refine ⟨fun j => if j = 0 then p else 0, ?_, ?_, ?_⟩
      · intro j; dsimp only; split_ifs with hj
        · subst hj; exact ⟨hp, laplacian_isHomogeneous_zero hp⟩
        · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
      · intro j hj; simp [Nat.ne_of_gt hj]
      · intro θ; simp
    | 1 =>
      refine ⟨fun j => if j = 1 then p else 0, ?_, ?_, ?_⟩
      · intro j; dsimp only; split_ifs with hj
        · subst hj; exact ⟨hp, laplacian_isHomogeneous_one hp⟩
        · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
      · intro j hj; simp [Nat.ne_of_gt hj]
      · intro θ; simp [Finset.sum_range_succ]
    | k + 2 =>
      obtain ⟨h₀, q, hh₀, hlap₀, hq, hp_eq⟩ := fischer_decomp_step hn hp
      obtain ⟨hq_seq, hq_harm, hq_zero, hq_eval⟩ := ih k (by omega) q hq
      let h : ℕ → MvPolynomial (Fin n) ℝ := fun j =>
        if j = k + 2 then h₀ else hq_seq j
      refine ⟨h, ?_, ?_, ?_⟩
      · intro j; dsimp only [h]; split_ifs with hj
        · subst hj; exact ⟨hh₀, hlap₀⟩
        · exact hq_harm j
      · intro j hj; dsimp only [h]
        rw [if_neg (by omega)]
        exact hq_zero j (by omega)
      · intro θ
        rw [hp_eq, map_add, map_mul, eval_Rsq_sphere θ, one_mul, hq_eval θ]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hlast : h (k + 2) = h₀ := by simp [h]
        have hmid : h (k + 1) = 0 := by
          dsimp only [h]; rw [if_neg (by omega)]; exact hq_zero (k + 1) (by omega)
        rw [hlast, hmid, map_zero, add_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        dsimp only [h]; rw [if_neg (by omega)]

private lemma harmonic_decomp_on_sphere {n : ℕ} (hn : 1 ≤ n) (p : MvPolynomial (Fin n) ℝ) :
    ∃ D : ℕ, ∃ h : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ d, (h d).IsHomogeneous d ∧ laplacian n (h d) = 0) ∧
      ∀ θ : Sphere n, MvPolynomial.eval θ.1.ofLp p =
        ∑ d ∈ Finset.range (D + 1), MvPolynomial.eval θ.1.ofLp (h d) := by
  let D := p.totalDegree
  have hcomp : ∀ k ∈ Finset.range (D + 1),
      ∃ h : ℕ → MvPolynomial (Fin n) ℝ,
        (∀ j, (h j).IsHomogeneous j ∧ laplacian n (h j) = 0) ∧
        (∀ j > k, h j = 0) ∧
        ∀ θ : Sphere n, MvPolynomial.eval θ.1.ofLp (MvPolynomial.homogeneousComponent k p) =
          ∑ j ∈ Finset.range (k + 1), MvPolynomial.eval θ.1.ofLp (h j) :=
    fun k _ => harmonic_decomp_homogeneous_on_sphere hn k _ (MvPolynomial.homogeneousComponent_isHomogeneous k p)
  choose H hH_harm hH_zero hH_eval using hcomp
  let h : ℕ → MvPolynomial (Fin n) ℝ := fun d =>
    ∑ k ∈ (Finset.range (D + 1)).attach, H k.1 k.2 d
  refine ⟨D, h, ?_, ?_⟩
  · intro d
    refine ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => (hH_harm k.1 k.2 d).1, ?_⟩
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => (hH_harm k.1 k.2 d).2
  · intro θ
    have hsum_p : p = ∑ k ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent k p :=
      (MvPolynomial.sum_homogeneousComponent p).symm
    conv_lhs => rw [hsum_p]
    rw [map_sum, ← Finset.sum_attach (Finset.range (D + 1))]
    have h1 : ∀ k ∈ (Finset.range (D + 1)).attach,
        MvPolynomial.eval θ.1.ofLp (MvPolynomial.homogeneousComponent k.1 p) =
        ∑ d ∈ Finset.range (D + 1), MvPolynomial.eval θ.1.ofLp (H k.1 k.2 d) := by
      intro k _
      rw [hH_eval k.1 k.2 θ]
      refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp k.2; omega)) ?_
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [hH_zero k.1 k.2 j (by omega), map_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [h, map_sum]

/-- Orthogonal rotation of a polynomial by a matrix `Q`. -/
private def rotPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n => ∑ j : Fin n, MvPolynomial.C (Q i j) * MvPolynomial.X j)

private lemma eval_rotPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval y (rotPoly Q p) = MvPolynomial.eval (Q.mulVec y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rotPoly]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    simp [rotPoly, Matrix.mulVec, dotProduct]

private lemma isHomogeneous_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (deg : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).IsHomogeneous (deg i)) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) ℝ
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma rotPoly_isHomogeneous {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    (rotPoly Q p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hdeg : ∑ i : Fin n, s i = d := isHomogeneous_sum_eq hp hs
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  have hC : (rotPoly Q (MvPolynomial.C (p.coeff s))).IsHomogeneous 0 := by
    simp only [rotPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact MvPolynomial.isHomogeneous_C (Fin n) (p.coeff s)
  have hlin : ∀ i : Fin n, (rotPoly Q (MvPolynomial.X i)).IsHomogeneous 1 := fun i => by
    simp only [rotPoly, MvPolynomial.aeval_X]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) (Q i j)).mul
      (MvPolynomial.isHomogeneous_X ℝ j)
  have hprod_eq : (s.prod fun i k => rotPoly Q (MvPolynomial.X i ^ k)) =
      ∏ i : Fin n, (rotPoly Q (MvPolynomial.X i)) ^ (s i) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
    exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
  rw [hprod_eq]
  have hprod : (∏ i : Fin n, (rotPoly Q (MvPolynomial.X i)) ^ (s i)).IsHomogeneous d := by
    rw [← hdeg]
    exact isHomogeneous_finset_prod Finset.univ _ (fun i => s i) fun i _ => by
      simpa using (hlin i).pow (s i)
  simpa using hC.mul hprod

private lemma pderiv_rotPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv k (rotPoly Q p) =
      ∑ i : Fin n, MvPolynomial.C (Q i k) * rotPoly Q (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rotPoly]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p j ih =>
    have hX : MvPolynomial.pderiv k (rotPoly Q (MvPolynomial.X j)) = MvPolynomial.C (Q j k) := by
      simp only [rotPoly, MvPolynomial.aeval_X, map_sum, MvPolynomial.pderiv_C_mul]
      rw [Finset.sum_eq_single k]
      · simp [MvPolynomial.pderiv_X_self]
      · intro l _ hlk; simp [MvPolynomial.pderiv_X_of_ne hlk]
      · simp
    have hsum_rhs : ∑ i : Fin n, MvPolynomial.C (Q i k) *
          rotPoly Q (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
        (∑ i : Fin n, MvPolynomial.C (Q i k) * rotPoly Q (MvPolynomial.pderiv i p)) *
          rotPoly Q (MvPolynomial.X j) +
        MvPolynomial.C (Q j k) * rotPoly Q p := by
      simp_rw [MvPolynomial.pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp [MvPolynomial.pderiv_X_self]
        · intro i _ hij
          simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
        · simp
    rw [map_mul, MvPolynomial.pderiv_mul, ih, hX, hsum_rhs]
    ring

private lemma laplacian_rotPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q * Qᵀ = 1) (p : MvPolynomial (Fin n) ℝ) :
    laplacian n (rotPoly Q p) = rotPoly Q (laplacian n p) := by
  rw [laplacian_apply, laplacian_apply, map_sum]
  simp_rw [pderiv_rotPoly, map_sum, MvPolynomial.pderiv_C_mul, pderiv_rotPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin n,
      (∑ k : Fin n, MvPolynomial.C (Q i k) *
        (MvPolynomial.C (Q l k) * rotPoly Q (MvPolynomial.pderiv l (MvPolynomial.pderiv i p)))) =
      MvPolynomial.C ((Q * Qᵀ) i l) * rotPoly Q (MvPolynomial.pderiv l (MvPolynomial.pderiv i p)) := by
    intro l
    simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
    congr 2
  simp_rw [hinner, hQ, Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun l _ hli => by simp [Ne.symm hli]) (by simp)]
  simp only [↓reduceIte, map_one, one_mul]

/-! ## Section 4: Gaussian integration, Stein's Lemma, Spherical Harmonic Orthogonality & Eigenvalues -/

private def gaussWeight1 (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

private lemma gaussWeight1_nonneg (t : ℝ) : 0 ≤ gaussWeight1 t := by
  unfold gaussWeight1; positivity

private lemma integrable_pow_mul_gaussWeight1 (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * gaussWeight1 t) := by
  have hint_pos : IntegrableOn (fun t : ℝ => t ^ (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      (Set.Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hint_Ioi : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(t ^ 2) / 2))
      (Set.Ioi (0 : ℝ)) := by
    refine hint_pos.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    rw [abs_of_pos ht0]
    simp only [Real.rpow_natCast]
    congr 2; ring
  have hint_Ici : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(t ^ 2) / 2))
      (Set.Ici (0 : ℝ)) := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hint_Iio : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(t ^ 2) / 2))
      (Set.Iio (0 : ℝ)) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t; simp
    have h1 := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (s := Set.Ioi (0 : ℝ)) (f := fun t : ℝ => |t| ^ k * Real.exp (-(t ^ 2) / 2))).mpr hint_Ioi
    rw [hpre] at h1
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Iio
    simp
  have hint_abs : Integrable (fun t : ℝ => |t| ^ k * Real.exp (-(t ^ 2) / 2)) := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ici 0 from
      (Set.Iio_union_Ici).symm]
    exact hint_Iio.union hint_Ici
  have hcont : Continuous (fun t : ℝ => t ^ k * gaussWeight1 t) :=
    (continuous_pow k).mul (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_pow 2).neg.div_const 2)))
  refine Integrable.mono' (hint_abs.const_mul (Real.sqrt (2 * Real.pi))⁻¹)
    hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussWeight1_nonneg t)]
  unfold gaussWeight1
  apply le_of_eq; ring

private def gaussMoment (k : ℕ) : ℝ :=
  ∫ t : ℝ, t ^ k * gaussWeight1 t

private lemma gaussMoment_zero : gaussMoment 0 = 1 := by
  unfold gaussMoment gaussWeight1
  simp only [pow_zero, one_mul, integral_const_mul]
  have h1 : (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) =
      fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; congr 1; ring
  rw [h1, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma gaussMoment_one : gaussMoment 1 = 0 := by
  unfold gaussMoment gaussWeight1
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hcomp := hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding
    (fun t : ℝ => t ^ 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)))
  have hodd : (fun t : ℝ => (-t) ^ 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((-t) ^ 2) / 2))) =
      fun t : ℝ => -(t ^ 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))) := by
    ext t; ring_nf
  change ∫ t : ℝ, (-t) ^ 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((-t) ^ 2) / 2)) =
    ∫ t : ℝ, t ^ 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)) at hcomp
  rw [hodd, integral_neg] at hcomp
  linarith

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
  have h1 := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ)) (by norm_num) (k : ℝ)
  have h2 : Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hmul := h1.tendsto_div_nhds_zero.mul h2
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne', Real.rpow_natCast]
  congr 2; ring

private lemma tendsto_pow_mul_exp_neg_sq_atBot (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2) / 2)) atBot (𝓝 0) := by
  have h1 := (tendsto_pow_mul_exp_neg_sq_atTop k).comp tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun t : ℝ => (-1 : ℝ) ^ k * ((-t) ^ k * Real.exp (-((-t) ^ 2) / 2)))
      atBot (𝓝 ((-1 : ℝ) ^ k * 0)) := h1.const_mul _
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  have : (-1 : ℝ) ^ k * (-t) ^ k = t ^ k := by rw [← mul_pow]; simp
  rw [← mul_assoc, this, neg_sq]

private lemma gaussMoment_succ_succ (k : ℕ) :
    gaussMoment (k + 2) = (k + 1 : ℝ) * gaussMoment k := by
  let F : ℝ → ℝ := fun t => -(t ^ (k + 1)) * gaussWeight1 t
  let F' : ℝ → ℝ := fun t => (t ^ (k + 2) - (k + 1 : ℝ) * t ^ k) * gaussWeight1 t
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ (k + 1))) (-((k + 1 : ℝ) * t ^ k)) t := by
      have hp := (hasDerivAt_pow (k + 1) t).neg
      convert hp using 1
      simp
    have h2 : HasDerivAt gaussWeight1 (-t * gaussWeight1 t) t := by
      unfold gaussWeight1
      have hexp : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
        have := ((hasDerivAt_pow 2 t).neg).div_const 2
        convert this using 1; ring
      have := (hexp.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      convert this using 1; ring
    have hmul := h1.mul h2
    convert hmul using 1
    dsimp only [F']
    ring
  have hint1 : Integrable (fun t : ℝ => t ^ (k + 2) * gaussWeight1 t) :=
    integrable_pow_mul_gaussWeight1 (k + 2)
  have hint2 : Integrable (fun t : ℝ => t ^ k * gaussWeight1 t) :=
    integrable_pow_mul_gaussWeight1 k
  have hintF' : Integrable F' := by
    have : F' = fun t => t ^ (k + 2) * gaussWeight1 t -
        (k + 1 : ℝ) * (t ^ k * gaussWeight1 t) := by ext t; dsimp only [F']; ring
    rw [this]
    exact hint1.sub (hint2.const_mul _)
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop (k + 1)).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
    rw [mul_zero] at h
    exact h.congr fun t => by simp [F, gaussWeight1]; ring
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atBot (k + 1)).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
    rw [mul_zero] at h
    exact h.congr fun t => by simp [F, gaussWeight1]; ring
  have h0 : ∫ t : ℝ, F' t = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hintF' hbot htop
  have hsplit : ∫ t : ℝ, F' t = gaussMoment (k + 2) - (k + 1 : ℝ) * gaussMoment k := by
    have : F' = fun t => t ^ (k + 2) * gaussWeight1 t -
        (k + 1 : ℝ) * (t ^ k * gaussWeight1 t) := by ext t; dsimp only [F']; ring
    rw [this, integral_sub hint1 (hint2.const_mul _), integral_const_mul]
    rfl
  linarith

private lemma gaussMoment_step (k : ℕ) :
    gaussMoment (k + 1) = if k = 0 then 0 else (k : ℝ) * gaussMoment (k - 1) := by
  cases k with
  | zero => simp [gaussMoment_one]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact_mod_cast gaussMoment_succ_succ m

private def gaussWeight {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, gaussWeight1 (x i)

private lemma gaussWeight_eq_radial {m : ℕ} (x : Fin m → ℝ) :
    gaussWeight x = (Real.sqrt (2 * Real.pi))⁻¹ ^ m * Real.exp (-(∑ i : Fin m, x i ^ 2) / 2) := by
  unfold gaussWeight gaussWeight1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

private def gaussInt {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : ℝ :=
  ∫ x : Fin m → ℝ, MvPolynomial.eval x p * gaussWeight x

private lemma eval_monomial_mul_gaussWeight {m : ℕ} (s : Fin m →₀ ℕ) (c : ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial s c) * gaussWeight x =
      c * ∏ i : Fin m, (x i ^ (s i) * gaussWeight1 (x i)) := by
  rw [MvPolynomial.eval_monomial, gaussWeight, mul_assoc,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    ← Finset.prod_mul_distrib]

private lemma integrable_monomial_mul_gaussWeight {m : ℕ} (s : Fin m →₀ ℕ) (c : ℝ) :
    Integrable (fun x : Fin m → ℝ => MvPolynomial.eval x (MvPolynomial.monomial s c) * gaussWeight x) := by
  simp_rw [eval_monomial_mul_gaussWeight]
  exact (Integrable.fintype_prod fun i => integrable_pow_mul_gaussWeight1 (s i)).const_mul c

private lemma integrable_eval_mul_gaussWeight {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    Integrable (fun x : Fin m → ℝ => MvPolynomial.eval x p * gaussWeight x) := by
  have heq : (fun x : Fin m → ℝ => MvPolynomial.eval x p * gaussWeight x) =
      fun x => ∑ s ∈ p.support,
        MvPolynomial.eval x (MvPolynomial.monomial s (p.coeff s)) * gaussWeight x := by
    ext x
    conv_lhs => rw [p.as_sum]
    rw [map_sum, Finset.sum_mul]
  rw [heq]
  exact int_finset_sum _ _ fun s _ => integrable_monomial_mul_gaussWeight s (p.coeff s)

private lemma gaussInt_add {m : ℕ} (p q : MvPolynomial (Fin m) ℝ) :
    gaussInt (p + q) = gaussInt p + gaussInt q := by
  unfold gaussInt
  have : (fun x : Fin m → ℝ => MvPolynomial.eval x (p + q) * gaussWeight x) =
      fun x => MvPolynomial.eval x p * gaussWeight x + MvPolynomial.eval x q * gaussWeight x := by
    ext x; rw [map_add, add_mul]
  rw [this, integral_add (integrable_eval_mul_gaussWeight p) (integrable_eval_mul_gaussWeight q)]

private lemma gaussInt_smul {m : ℕ} (c : ℝ) (p : MvPolynomial (Fin m) ℝ) :
    gaussInt (c • p) = c * gaussInt p := by
  unfold gaussInt
  have : (fun x : Fin m → ℝ => MvPolynomial.eval x (c • p) * gaussWeight x) =
      fun x => c * (MvPolynomial.eval x p * gaussWeight x) := by
    ext x; rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, mul_assoc]
  rw [this, integral_const_mul]

private lemma gaussInt_neg {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    gaussInt (-p) = -gaussInt p := by
  simpa using gaussInt_smul (-1 : ℝ) p

private lemma gaussInt_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℝ) :
    gaussInt (∑ i ∈ s, f i) = ∑ i ∈ s, gaussInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussInt]
  | insert a s ha ih => rw [Finset.sum_insert ha, gaussInt_add, ih, Finset.sum_insert ha]

private lemma gaussInt_monomial {m : ℕ} (s : Fin m →₀ ℕ) (c : ℝ) :
    gaussInt (MvPolynomial.monomial s c) = c * ∏ i : Fin m, gaussMoment (s i) := by
  unfold gaussInt
  simp_rw [eval_monomial_mul_gaussWeight]
  rw [integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => t ^ (s i) * gaussWeight1 t)]
  rfl

private lemma gaussInt_C {m : ℕ} (c : ℝ) :
    gaussInt (MvPolynomial.C c : MvPolynomial (Fin m) ℝ) = c := by
  rw [← MvPolynomial.monomial_zero', gaussInt_monomial]
  simp [gaussMoment_zero]

/-- Multivariate Stein's Lemma for polynomials under standard Gaussian weight. -/
private lemma gaussInt_X_mul {m : ℕ} (j : Fin m) (p : MvPolynomial (Fin m) ℝ) :
    gaussInt (MvPolynomial.X j * p) = gaussInt (MvPolynomial.pderiv j p) := by
  rw [p.as_sum, Finset.mul_sum, map_sum, gaussInt_sum, gaussInt_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.pderiv_monomial, gaussInt_monomial, gaussInt_monomial]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ((Finsupp.single j 1 + s : Fin m →₀ ℕ) j) = s j + 1 := by simp [add_comm]
  have h2 : ((s - Finsupp.single j 1 : Fin m →₀ ℕ) j) = s j - 1 := by simp
  rw [h1, h2, gaussMoment_step (s j)]
  have hprod_eq : (∏ i ∈ Finset.univ.erase j, gaussMoment ((Finsupp.single j 1 + s : Fin m →₀ ℕ) i)) =
      ∏ i ∈ Finset.univ.erase j, gaussMoment ((s - Finsupp.single j 1 : Fin m →₀ ℕ) i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hij,
      zero_add, Nat.sub_zero]
  rw [hprod_eq]
  split_ifs with h0
  · simp [h0]
  · ring

private lemma euler_identity {m d : ℕ} {p : MvPolynomial (Fin m) ℝ} (hp : p.IsHomogeneous d) :
    ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.pderiv i p = (d : ℝ) • p := by
  rw [p.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i : Fin m, s i = d := isHomogeneous_sum_eq hp hs
  simp_rw [MvPolynomial.X_mul_pderiv_monomial, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hdeg, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_natCast]

private lemma gaussInt_laplacian_of_homogeneous {m d : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p.IsHomogeneous d) :
    (d : ℝ) * gaussInt p = gaussInt (laplacian m p) := by
  rw [← gaussInt_smul, ← euler_identity hp, gaussInt_sum, laplacian_apply, gaussInt_sum]
  exact Finset.sum_congr rfl fun i _ => gaussInt_X_mul i (MvPolynomial.pderiv i p)

private lemma pderiv_Rsq {m : ℕ} (i : Fin m) :
    MvPolynomial.pderiv i (Rsq m) = MvPolynomial.C (2 : ℝ) * MvPolynomial.X i := by
  unfold Rsq
  rw [map_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    simp [map_ofNat]
  · intro j _ hji
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma pderiv_Rsq_pow {m : ℕ} (i : Fin m) (k : ℕ) :
    MvPolynomial.pderiv i ((Rsq m) ^ (k + 1)) =
      MvPolynomial.C (2 * ((k : ℝ) + 1)) * MvPolynomial.X i * (Rsq m) ^ k := by
  rw [MvPolynomial.pderiv_pow, pderiv_Rsq]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, map_mul, map_add, map_one,
    map_natCast, map_ofNat]
  ring

private lemma laplacian_Rsq_pow (m k : ℕ) :
    laplacian m ((Rsq m) ^ (k + 1)) =
      (2 * ((k : ℝ) + 1) * ((m : ℝ) + 2 * (k : ℝ))) • (Rsq m) ^ k := by
  rw [laplacian_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero, pow_zero, mul_one]
    have hterm : ∀ i : Fin m,
        MvPolynomial.pderiv i (MvPolynomial.pderiv i ((Rsq m) ^ 1)) = MvPolynomial.C (2 : ℝ) := by
      intro i
      rw [pderiv_Rsq_pow i 0]
      simp [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      map_mul, map_natCast, map_ofNat]
    ring
  | succ k =>
    have hterm : ∀ i : Fin m,
        MvPolynomial.pderiv i (MvPolynomial.pderiv i ((Rsq m) ^ (k + 1 + 1))) =
          MvPolynomial.C (2 * ((k + 1 : ℕ) + 1 : ℝ)) * (Rsq m) ^ (k + 1) +
          MvPolynomial.C (4 * ((k + 1 : ℕ) + 1 : ℝ) * ((k : ℝ) + 1)) *
            (MvPolynomial.X i ^ 2 * (Rsq m) ^ k) := by
      intro i
      rw [pderiv_Rsq_pow i (k + 1), mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, one_mul, pderiv_Rsq_pow i k]
      simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, map_natCast, map_ofNat]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    change (m : MvPolynomial (Fin m) ℝ) *
        (MvPolynomial.C (2 * (((k + 1 : ℕ) : ℝ) + 1)) * (Rsq m) ^ (k + 1)) +
      MvPolynomial.C (4 * (((k + 1 : ℕ) : ℝ) + 1) * ((k : ℝ) + 1)) *
        (Rsq m * (Rsq m) ^ k) = _
    have hpow : Rsq m * (Rsq m) ^ k = (Rsq m) ^ (k + 1) := by ring
    rw [hpow]
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, map_natCast, map_ofNat]
    ring

private lemma gaussInt_Rsq_pow (m k : ℕ) :
    gaussInt ((Rsq m) ^ k) = ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * (j : ℝ)) := by
  induction k with
  | zero =>
    simpa [pow_zero] using gaussInt_C (m := m) 1
  | succ k ih =>
    have hhom : ((Rsq m) ^ (k + 1)).IsHomogeneous (2 * (k + 1)) := by
      simpa using (isHomogeneous_Rsq m).pow (k + 1)
    have h1 := gaussInt_laplacian_of_homogeneous hhom
    rw [laplacian_Rsq_pow, gaussInt_smul] at h1
    have h2 : gaussInt ((Rsq m) ^ (k + 1)) = ((m : ℝ) + 2 * (k : ℝ)) * gaussInt ((Rsq m) ^ k) := by
      have hcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rw [hcast] at h1
      have hne : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      linarith
    rw [h2, ih, Finset.prod_range_succ, mul_comm]

private lemma gaussInt_Rsq_pow_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 < gaussInt ((Rsq m) ^ k) := by
  rw [gaussInt_Rsq_pow]
  refine Finset.prod_pos fun j _ => ?_
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  positivity

private lemma eval_homogeneous_smul {m d : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p.IsHomogeneous d) (r : ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval (r • x) p = r ^ d * MvPolynomial.eval x p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i : Fin m, s i = d := isHomogeneous_sum_eq hp hs
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
  have hprod : (s.prod fun i k => (r * x i) ^ k) = r ^ d * (s.prod fun i k => x i ^ k) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

/-- Polar factorization of Gaussian integral for homogeneous polynomials of even degree. -/
private lemma gaussInt_polar_even {m k : ℕ} (hm : 1 ≤ m) {p : MvPolynomial (Fin m) ℝ}
    (hp : p.IsHomogeneous (2 * k)) :
    gaussInt p = gaussInt ((Rsq m) ^ k) *
      ∫ u : Sphere m, MvPolynomial.eval u.1.ofLp p ∂sphereProb m := by
  have := nontrivial_euclidean m hm
  have := sphereProb_isProbabilityMeasure hm
  let wRad : ℝ → ℝ := fun r =>
    (Real.sqrt (2 * Real.pi))⁻¹ ^ m * Real.exp (-(r ^ 2) / 2)
  have hgauss_to_sphere : ∀ q : MvPolynomial (Fin m) ℝ, q.IsHomogeneous (2 * k) →
      gaussInt q = ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ *
        ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (2 * k) * wRad r.1 ∂Measure.volumeIoiPow (m - 1)) *
        ∫ u : Sphere m, MvPolynomial.eval u.1.ofLp q ∂sphereProb m := by
    intro q hq
    have hE : gaussInt q = ∫ x : EuclideanSpace ℝ (Fin m),
        MvPolynomial.eval x.ofLp q * gaussWeight x.ofLp := by
      unfold gaussInt
      have hmpE : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (volume : Measure (Fin m → ℝ)) :=
        PiLp.volume_preserving_ofLp (Fin m)
      exact (hmpE.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableEmbedding
        (fun x : Fin m → ℝ => MvPolynomial.eval x q * gaussWeight x)).symm
    rw [hE]
    have hmp := (volume : Measure (EuclideanSpace ℝ (Fin m))).measurePreserving_homeomorphUnitSphereProd
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m by simp] at hmp
    have hcompl : ∫ x : EuclideanSpace ℝ (Fin m),
          MvPolynomial.eval x.ofLp q * gaussWeight x.ofLp =
        ∫ x : ({(0 : EuclideanSpace ℝ (Fin m))}ᶜ : Set _),
          MvPolynomial.eval x.1.ofLp q * gaussWeight x.1.ofLp ∂(volume.comap Subtype.val) := by
      symm
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun x : EuclideanSpace ℝ (Fin m) => MvPolynomial.eval x.ofLp q * gaussWeight x.ofLp),
        restrict_compl_singleton]
    rw [hcompl]
    let g : Sphere m × Set.Ioi (0 : ℝ) → ℝ := fun p =>
      MvPolynomial.eval p.1.1.ofLp q * (p.2.1 ^ (2 * k) * wRad p.2.1)
    have hcomp_eq : ∀ x : ({(0 : EuclideanSpace ℝ (Fin m))}ᶜ : Set _),
        MvPolynomial.eval x.1.ofLp q * gaussWeight x.1.ofLp =
        g (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m)) x) := by
      intro ⟨x, hx⟩
      have hx0 : x ≠ 0 := hx
      set u : Sphere m := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩
      have hxu : x.ofLp = ‖x‖ • u.1.ofLp := by
        ext i; simp [u, hx0]
      have hpair : homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin m)) ⟨x, hx⟩ =
          (u, ⟨‖x‖, norm_pos_iff.mpr hx0⟩) := by
        ext1
        · ext1; simp [u, homeomorphUnitSphereProd]
        · ext1; simp [homeomorphUnitSphereProd]
      rw [hpair]
      dsimp only [g, wRad]
      rw [hxu, eval_homogeneous_smul hq, gaussWeight_eq_radial]
      have hsq : ∑ i : Fin m, (‖x‖ • u.1.ofLp) i ^ 2 = ‖x‖ ^ 2 := by
        have h1 : ∑ i : Fin m, u.1.ofLp i ^ 2 = 1 := by
          have := eval_Rsq_sphere u
          rwa [eval_Rsq] at this
        calc
          ∑ i : Fin m, (‖x‖ • u.1.ofLp) i ^ 2 = ∑ i : Fin m, ‖x‖ ^ 2 * u.1.ofLp i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by simp [mul_pow]
          _ = ‖x‖ ^ 2 * ∑ i : Fin m, u.1.ofLp i ^ 2 := (Finset.mul_sum ..).symm
          _ = ‖x‖ ^ 2 := by rw [h1, mul_one]
      rw [hsq]; ring
    simp_rw [hcomp_eq]
    rw [hmp.integral_comp (homeomorphUnitSphereProd _).measurableEmbedding g]
    dsimp only [g]
    rw [integral_prod_mul (f := fun u : Sphere m => MvPolynomial.eval u.1.ofLp q)
      (g := fun r : Set.Ioi (0 : ℝ) => r.1 ^ (2 * k) * wRad r.1)]
    have hprob_int : ∫ u : Sphere m, MvPolynomial.eval u.1.ofLp q ∂volume.toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ *
          ∫ u : Sphere m, MvPolynomial.eval u.1.ofLp q ∂sphereProb m := by
      rw [sphereProb, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, Measure.real]
      have hne0 : ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere
          (Set.univ : Set (Sphere m))).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨by
          rw [Measure.measure_univ_eq_zero.ne]
          exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))),
          measure_ne_top _ _⟩
      field_simp [hne0]
    rw [hprob_int]; ring
  have h1 := hgauss_to_sphere p hp
  have h2 := hgauss_to_sphere ((Rsq m) ^ k) (by simpa using (isHomogeneous_Rsq m).pow k)
  have hRsq_sphere : (∫ u : Sphere m, MvPolynomial.eval u.1.ofLp ((Rsq m) ^ k) ∂sphereProb m) = 1 := by
    have : (fun u : Sphere m => MvPolynomial.eval u.1.ofLp ((Rsq m) ^ k)) = fun _ => 1 := by
      ext u; simp [eval_Rsq_sphere]
    rw [this]; simp
  rw [hRsq_sphere, mul_one] at h2
  rw [h1, ← h2]

private lemma integral_sphere_odd_homogeneous {m d : ℕ} (hm : 1 ≤ m) (hd : d % 2 = 1)
    {p : MvPolynomial (Fin m) ℝ} (hp : p.IsHomogeneous d) :
    ∫ u : Sphere m, MvPolynomial.eval u.1.ofLp p ∂sphereProb m = 0 := by
  have hmp := sphereProb_map_neg hm
  have h1 := hmp.integral_comp (sphereEquivOfIsometry (LinearIsometryEquiv.neg ℝ)).measurableEmbedding
    (fun u : Sphere m => MvPolynomial.eval u.1.ofLp p)
  have h2 : (fun u : Sphere m =>
      MvPolynomial.eval (sphereEquivOfIsometry (LinearIsometryEquiv.neg ℝ) u).1.ofLp p) =
      fun u => -(MvPolynomial.eval u.1.ofLp p) := by
    ext u
    have hneg : (sphereEquivOfIsometry (LinearIsometryEquiv.neg ℝ) u).1.ofLp =
        (-1 : ℝ) • u.1.ofLp := by
      ext i; simp [sphereEquivOfIsometry]
    rw [hneg, eval_homogeneous_smul hp]
    have hpow : (-1 : ℝ) ^ d = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hd)
    rw [hpow]; ring
  rw [h2, integral_neg] at h1
  linarith

/-- Orthogonality of homogeneous harmonic polynomials of distinct degrees on `S^{n-1}`. -/
private lemma spherical_harmonic_orth {n d e : ℕ} (hn : 1 ≤ n)
    {p q : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e)
    (hlap_p : laplacian n p = 0) (hlap_q : laplacian n q = 0)
    (hne : d ≠ e) :
    ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp p * MvPolynomial.eval θ.1.ofLp q ∂sphereProb n = 0 := by
  by_cases hpar : (d + e) % 2 = 1
  · have hmul : (p * q).IsHomogeneous (d + e) := hp.mul hq
    simpa [map_mul] using integral_sphere_odd_homogeneous hn hpar hmul
  · have heven : ∃ k, d + e = 2 * k := ⟨(d + e) / 2, by omega⟩
    obtain ⟨k, hk⟩ := heven
    have hmul : (p * q).IsHomogeneous (2 * k) := by rw [← hk]; exact hp.mul hq
    have hpol := gaussInt_polar_even hn hmul
    have hdir : ∀ (a b : MvPolynomial (Fin n) ℝ) (deg_b : ℕ),
        b.IsHomogeneous deg_b → laplacian n b = 0 →
        ∑ i : Fin n, gaussInt (MvPolynomial.pderiv i a * MvPolynomial.pderiv i b) =
          (deg_b : ℝ) * gaussInt (a * b) := by
      intro a b deg_b hb hlap_b
      have hterm : ∀ i : Fin n,
          gaussInt (MvPolynomial.pderiv i a * MvPolynomial.pderiv i b) =
            gaussInt (a * (MvPolynomial.X i * MvPolynomial.pderiv i b -
              MvPolynomial.pderiv i (MvPolynomial.pderiv i b))) := by
        intro i
        have h1 := gaussInt_X_mul i (a * MvPolynomial.pderiv i b)
        rw [MvPolynomial.pderiv_mul, gaussInt_add] at h1
        have h2 : MvPolynomial.X i * (a * MvPolynomial.pderiv i b) =
            a * (MvPolynomial.X i * MvPolynomial.pderiv i b) := by ring
        have h3 : a * (MvPolynomial.X i * MvPolynomial.pderiv i b -
              MvPolynomial.pderiv i (MvPolynomial.pderiv i b)) =
            a * (MvPolynomial.X i * MvPolynomial.pderiv i b) +
              -(a * MvPolynomial.pderiv i (MvPolynomial.pderiv i b)) := by ring
        rw [h3, gaussInt_add, gaussInt_neg, ← h2, h1]
        ring
      simp_rw [hterm, ← gaussInt_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        euler_identity hb, ← laplacian_apply, hlap_b, sub_zero, mul_smul_comm, gaussInt_smul]
    have hdir1 := hdir p q e hq hlap_q
    have hdir2 := hdir q p d hp hlap_p
    have hsym : ∑ i : Fin n, gaussInt (MvPolynomial.pderiv i p * MvPolynomial.pderiv i q) =
        ∑ i : Fin n, gaussInt (MvPolynomial.pderiv i q * MvPolynomial.pderiv i p) := by
      refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    have hcomm : gaussInt (p * q) = gaussInt (q * p) := by rw [mul_comm]
    rw [← hcomm] at hdir2
    have hzero : gaussInt (p * q) = 0 := by
      have hdiff : ((d : ℝ) - (e : ℝ)) * gaussInt (p * q) = 0 := by
        linarith [hdir1, hdir2, hsym]
      have hne_r : (d : ℝ) - (e : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
      exact (mul_eq_zero.mp hdiff).resolve_left hne_r
    rw [hzero] at hpol
    have hpos := gaussInt_Rsq_pow_pos hn k
    have hint0 : ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp (p * q) ∂sphereProb n = 0 :=
      (mul_eq_zero.mp hpol.symm).resolve_left hpos.ne'
    simpa [map_mul] using hint0

/-- Evaluation map setting variable `0` to `0` and shifting `j.succ ↦ j`. -/
private def ev0 {m : ℕ} :
    MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (Fin.cases 0 MvPolynomial.X)

private lemma eval_ev0 {m : ℕ} (y : Fin m → ℝ) (q : MvPolynomial (Fin (m + 1)) ℝ) :
    MvPolynomial.eval y (ev0 q) = MvPolynomial.eval (Fin.cons 0 y) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [ev0]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [ev0]
    · intro j; simp [ev0]

private lemma ev0_isHomogeneous {m d : ℕ} {q : MvPolynomial (Fin (m + 1)) ℝ}
    (hq : q.IsHomogeneous d) : (ev0 q).IsHomogeneous d := by
  rw [q.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hdeg : ∑ i : Fin (m + 1), s i = d := isHomogeneous_sum_eq hq hs
  by_cases hs0 : s 0 = 0
  · rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    have hC : (ev0 (m := m) (MvPolynomial.C (q.coeff s))).IsHomogeneous 0 := by
      simp only [ev0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      exact MvPolynomial.isHomogeneous_C (Fin m) (q.coeff s)
    have hprod_eq : (s.prod fun i k => ev0 (m := m) (MvPolynomial.X i ^ k)) =
        ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℝ) ^ (s j.succ) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
        Fin.prod_univ_succ]
      simp [hs0, ev0]
    rw [hprod_eq]
    have hsum_succ : ∑ j : Fin m, s j.succ = d := by
      rw [Fin.sum_univ_succ, hs0, zero_add] at hdeg
      exact hdeg
    have hprod : (∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℝ) ^ (s j.succ)).IsHomogeneous d := by
      rw [← hsum_succ]
      exact isHomogeneous_finset_prod Finset.univ
        (fun j : Fin m => (MvPolynomial.X j : MvPolynomial (Fin m) ℝ) ^ (s j.succ))
        (fun j : Fin m => s j.succ) fun j _ => by
        simpa using (MvPolynomial.isHomogeneous_X ℝ j).pow (s j.succ)
    simpa using hC.mul hprod
  · have hzero : ev0 (m := m) (MvPolynomial.monomial s (q.coeff s)) = 0 := by
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      have h0mem : (0 : Fin (m + 1)) ∈ s.support := Finsupp.mem_support_iff.mpr hs0
      have : s.prod (fun i k => ev0 (m := m) (MvPolynomial.X i ^ k)) = 0 := by
        unfold Finsupp.prod
        refine Finset.prod_eq_zero h0mem ?_
        simp [ev0, zero_pow hs0]
      rw [this, mul_zero]
    rw [hzero]
    exact MvPolynomial.isHomogeneous_zero (Fin m) ℝ d

private lemma ev0_pderiv_succ {m : ℕ} (j : Fin m) (q : MvPolynomial (Fin (m + 1)) ℝ) :
    ev0 (MvPolynomial.pderiv j.succ q) = MvPolynomial.pderiv j (ev0 q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [ev0]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a i ih =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih, map_mul, MvPolynomial.pderiv_mul]
    refine Fin.cases ?_ ?_ i
    · simp [ev0, MvPolynomial.pderiv_X, Pi.single_apply]
    · intro l
      simp only [ev0, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.pderiv_X, Pi.single_apply,
        Fin.succ_inj]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj, Ne.symm hlj]

private lemma ev0_laplacian_of_harmonic {m : ℕ} {q : MvPolynomial (Fin (m + 1)) ℝ}
    (hq : laplacian (m + 1) q = 0) :
    laplacian m (ev0 q) = -ev0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 q)) := by
  rw [laplacian_apply] at hq ⊢
  rw [Fin.sum_univ_succ] at hq
  have hsum : ∑ j : Fin m, MvPolynomial.pderiv j.succ (MvPolynomial.pderiv j.succ q) =
      -MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 q) := eq_neg_of_add_eq_zero_right hq
  have hlhs : ∑ j : Fin m, MvPolynomial.pderiv j (MvPolynomial.pderiv j (ev0 q)) =
      ev0 (∑ j : Fin m, MvPolynomial.pderiv j.succ (MvPolynomial.pderiv j.succ q)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [ev0_pderiv_succ, ev0_pderiv_succ]
  rw [hlhs, hsum, map_neg]

private lemma pderiv_zero_iter_isHomogeneous {m : ℕ} :
    ∀ k d (q : MvPolynomial (Fin (m + 1)) ℝ), q.IsHomogeneous (d + k) →
      ((MvPolynomial.pderiv (0 : Fin (m + 1)))^[k] q).IsHomogeneous d := by
  intro k
  induction k with
  | zero => intro d q hq; simpa using hq
  | succ k ih =>
    intro d q hq
    rw [Function.iterate_succ_apply']
    have hq' : q.IsHomogeneous ((d + 1) + k) := by
      have : (d + 1) + k = d + (k + 1) := by omega
      rwa [this]
    exact pderiv_isHomogeneous_succ 0 (ih (d + 1) q hq')

private lemma pderiv_zero_iter_harmonic {m : ℕ} :
    ∀ k (q : MvPolynomial (Fin (m + 1)) ℝ), laplacian (m + 1) q = 0 →
      laplacian (m + 1) ((MvPolynomial.pderiv (0 : Fin (m + 1)))^[k] q) = 0 := by
  intro k
  induction k with
  | zero => intro q hq; simpa using hq
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    have hcomm : laplacian (m + 1) (MvPolynomial.pderiv 0 ((MvPolynomial.pderiv 0)^[k] q)) =
        MvPolynomial.pderiv 0 (laplacian (m + 1) ((MvPolynomial.pderiv 0)^[k] q)) := by
      simp only [laplacian_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [MvPolynomial.pderiv_comm i 0, MvPolynomial.pderiv_comm i 0]
    rw [hcomm, ih q hq, map_zero]

private lemma pderiv_zero_iter_full {m d : ℕ} {q : MvPolynomial (Fin (m + 1)) ℝ}
    (hq : q.IsHomogeneous d) :
    (MvPolynomial.pderiv (0 : Fin (m + 1)))^[d] q =
      MvPolynomial.C ((d.factorial : ℝ) * MvPolynomial.eval (Pi.single 0 1) q) := by
  have hmono : ∀ (s : Fin (m + 1) →₀ ℕ) (c : ℝ), (∑ i : Fin (m + 1), s i) = d →
      (MvPolynomial.pderiv (0 : Fin (m + 1)))^[d] (MvPolynomial.monomial s c) =
        MvPolynomial.C ((d.factorial : ℝ) * MvPolynomial.eval (Pi.single 0 1) (MvPolynomial.monomial s c)) := by
    intro s c hs
    have hiter : ∀ r (t : Fin (m + 1) →₀ ℕ) (a : ℝ),
        (MvPolynomial.pderiv (0 : Fin (m + 1)))^[r] (MvPolynomial.monomial t a) =
          MvPolynomial.monomial (t - Finsupp.single 0 r) (a * ((Nat.descFactorial (t 0) r : ℕ) : ℝ)) := by
      intro r
      induction r with
      | zero => intro t a; simp
      | succ r ihr =>
        intro t a
        rw [Function.iterate_succ_apply', ihr, MvPolynomial.pderiv_monomial]
        refine congrArg₂ (fun a b => MvPolynomial.monomial a b) ?_ ?_
        · ext i
          by_cases hi : i = 0
          · subst hi
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hi, Nat.sub_zero]
        · rw [Nat.descFactorial_succ]
          push_cast
          simp [mul_assoc, mul_comm, mul_left_comm]
    rw [hiter]
    by_cases hs0 : s 0 = d
    · have hsingle : s = Finsupp.single 0 d := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [hs0]
        · have hle : s 0 + s i ≤ d := by
            rw [← hs]
            have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => s k)
              (Finset.subset_univ ({0, i} : Finset (Fin (m + 1)))) (fun _ _ _ => Nat.zero_le _)
            simpa [Finset.sum_pair (Ne.symm hi)] using hle2
          have hsi : s i = 0 := by omega
          simp [Finsupp.single_apply, hi, Ne.symm hi, hsi]
      subst hsingle
      simp [Nat.descFactorial_self, MvPolynomial.eval_monomial, mul_comm]
    · have hlt : s 0 < d := by
        have hle : s 0 ≤ ∑ i : Fin (m + 1), s i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        omega
      have hdesc : Nat.descFactorial (s 0) d = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have heval : MvPolynomial.eval (Pi.single 0 (1 : ℝ)) (MvPolynomial.monomial s c) = 0 := by
        have hex : ∃ j : Fin (m + 1), j ≠ 0 ∧ s j ≠ 0 := by
          by_contra hall
          push_neg at hall
          have hsum_eq : ∑ i : Fin (m + 1), s i = s 0 :=
            Finset.sum_eq_single 0 (fun j _ hj => hall j hj) (by simp)
          omega
        obtain ⟨j, hj0, hjs⟩ := hex
        rw [MvPolynomial.eval_monomial]
        have h0 : s.prod (fun i k => ((Pi.single (M := fun _ => ℝ) 0 (1 : ℝ)) i) ^ k) = 0 := by
          unfold Finsupp.prod
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hjs) ?_
          simp [Pi.single_eq_of_ne hj0, zero_pow hjs]
        rw [h0, mul_zero]
      simp [hdesc, heval]
  have hlin : ∀ r (f : Finset (Fin (m + 1) →₀ ℕ)) (g : (Fin (m + 1) →₀ ℕ) → MvPolynomial (Fin (m + 1)) ℝ),
      (MvPolynomial.pderiv (0 : Fin (m + 1)))^[r] (∑ s ∈ f, g s) =
        ∑ s ∈ f, (MvPolynomial.pderiv (0 : Fin (m + 1)))^[r] (g s) := by
    intro r f g
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Function.iterate_succ_apply', ihr, map_sum]
      refine Finset.sum_congr rfl fun s _ => (Function.iterate_succ_apply' _ _ _).symm
  rw [q.as_sum, hlin, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => hmono s (q.coeff s) (isHomogeneous_sum_eq hq hs)

private def oddDoubleFact : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 * (k : ℝ) + 1) * oddDoubleFact k

private lemma oddDoubleFact_eq_prod (i : ℕ) :
    oddDoubleFact i = ∏ k ∈ Finset.range i, (2 * (k : ℝ) + 1) := by
  induction i with
  | zero => simp [oddDoubleFact]
  | succ i ih => rw [oddDoubleFact, ih, Finset.prod_range_succ, mul_comm]

private lemma gaussInt_ev0_harmonic_even {m : ℕ} :
    ∀ i (q : MvPolynomial (Fin (m + 1)) ℝ),
      q.IsHomogeneous (2 * i) → laplacian (m + 1) q = 0 →
      gaussInt (ev0 q) =
        (-1 : ℝ) ^ i * oddDoubleFact i * MvPolynomial.eval (Pi.single 0 1) q := by
  intro i
  induction i with
  | zero =>
    intro q hq _
    have hfull := pderiv_zero_iter_full hq
    simp only [mul_zero, Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one,
      one_mul] at hfull
    rw [hfull]
    simp [ev0, oddDoubleFact, gaussInt_C]
  | succ i ih =>
    intro q hq hlap
    have h1 : ((2 * (i + 1) : ℕ) : ℝ) * gaussInt (ev0 q) =
        gaussInt (laplacian m (ev0 q)) :=
      gaussInt_laplacian_of_homogeneous (ev0_isHomogeneous hq)
    rw [ev0_laplacian_of_harmonic hlap, gaussInt_neg] at h1
    let q' := (MvPolynomial.pderiv (0 : Fin (m + 1)))^[2] q
    have hq'_hom : q'.IsHomogeneous (2 * i) :=
      pderiv_zero_iter_isHomogeneous 2 (2 * i) q (by simpa [mul_add] using hq)
    have hq'_lap : laplacian (m + 1) q' = 0 := pderiv_zero_iter_harmonic 2 q hlap
    have hih := ih q' hq'_hom hq'_lap
    have hq'_val : MvPolynomial.eval (Pi.single 0 1) q' =
        ((2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 1)) * MvPolynomial.eval (Pi.single 0 1) q := by
      have hfull1 := pderiv_zero_iter_full hq
      have hfull2 := pderiv_zero_iter_full hq'_hom
      have hcomp : (MvPolynomial.pderiv (0 : Fin (m + 1)))^[2 * i] q' =
          (MvPolynomial.pderiv (0 : Fin (m + 1)))^[2 * (i + 1)] q := by
        dsimp only [q']
        rw [← Function.iterate_add_apply]
        congr 1
      rw [hcomp, hfull1] at hfull2
      have hC := congrArg (MvPolynomial.eval (0 : Fin (m + 1) → ℝ)) hfull2
      simp only [MvPolynomial.eval_C] at hC
      have hfac : ((2 * (i + 1)).factorial : ℝ) =
          (2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 1) * ((2 * i).factorial : ℝ) := by
        have h2 : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
        rw [h2, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hfac] at hC
      have hne : ((2 * i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hne
      linarith
    have hq'_eq : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 q) = q' := rfl
    rw [hq'_eq, hih, hq'_val] at h1
    rw [oddDoubleFact, pow_succ]
    have hcast : ((2 * (i + 1) : ℕ) : ℝ) = 2 * (i : ℝ) + 2 := by push_cast; ring
    rw [hcast] at h1
    have hne : (2 * (i : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linarith

/-- Eigenvalue `μ_d` of the equatorial averaging operator `eqAvg` on degree-`d` harmonics in `ℝ^n`. -/
private def eqEig (n d : ℕ) : ℝ :=
  if d % 2 = 1 then 0
  else (-1 : ℝ) ^ (d / 2) *
    ∏ k ∈ Finset.range (d / 2), ((2 * (k : ℝ) + 1) / (((n : ℝ) - 1) + 2 * (k : ℝ)))

private def sphereOrthCols {n : ℕ} (v : Sphere n) :
    Fin (Module.finrank ℝ (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ + 1) →
      EuclideanSpace ℝ (Fin n) :=
  let W := (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  Fin.cases v.1 (fun j => (stdOrthonormalBasis ℝ W j : EuclideanSpace ℝ (Fin n)))

private lemma orthonormal_sphereOrthCols {n : ℕ} (v : Sphere n) :
    Orthonormal ℝ (sphereOrthCols v) := by
  let W := (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  rw [orthonormal_iff_ite]
  intro a b
  refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
  · simp [sphereOrthCols]
  · intro j
    simp only [sphereOrthCols, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte]
    have hj : (stdOrthonormalBasis ℝ W j : EuclideanSpace ℝ (Fin n)) ∈ W :=
      (stdOrthonormalBasis ℝ W j).2
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hj
  · intro i
    simp only [sphereOrthCols, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
    have hi : (stdOrthonormalBasis ℝ W i : EuclideanSpace ℝ (Fin n)) ∈ W :=
      (stdOrthonormalBasis ℝ W i).2
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hi
  · intro i j
    simp only [sphereOrthCols, Fin.cases_succ, Fin.succ_inj]
    exact (orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ W).orthonormal) j i

private lemma eqAvg_harmonic {n d : ℕ} (hn : 2 ≤ n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hlap : laplacian n p = 0) (v : Sphere n) :
    eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v =
      eqEig n d * MvPolynomial.eval v.1.ofLp p := by
  let W := (Submodule.span ℝ ({v.1} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
  let m := Module.finrank ℝ W
  have hm : m = n - 1 := finrank_orth_span_eq v
  have hm1 : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  let eFin : Fin (m + 1) ≃ Fin n := finCongr hmn
  let cols := sphereOrthCols v
  have hcols_orth : Orthonormal ℝ cols := orthonormal_sphereOrthCols v
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (cols (eFin.symm j)).ofLp i
  have hQ_orth : Qᵀ * Q = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ k : Fin n, (cols (eFin.symm a)).ofLp k * (cols (eFin.symm b)).ofLp k =
        inner ℝ (cols (eFin.symm a)) (cols (eFin.symm b)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hinner, (orthonormal_iff_ite.mp hcols_orth) (eFin.symm a) (eFin.symm b)]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : eFin.symm a ≠ eFin.symm b := fun h => hab (eFin.symm.injective h)
      simp [hab, hne]
  have hQ_orth' : Q * Qᵀ = 1 := mul_eq_one_comm.mpr hQ_orth
  let pRot : MvPolynomial (Fin n) ℝ := rotPoly Q p
  have hpRot_hom : pRot.IsHomogeneous d := rotPoly_isHomogeneous Q hp
  have hpRot_lap : laplacian n pRot = 0 := by
    rw [laplacian_rotPoly Q hQ_orth', hlap, map_zero]
  let q : MvPolynomial (Fin (m + 1)) ℝ := MvPolynomial.rename eFin.symm pRot
  have hq_eval : ∀ x : Fin (m + 1) → ℝ,
      MvPolynomial.eval x q = MvPolynomial.eval (Q.mulVec (x ∘ eFin.symm)) p := by
    intro x
    rw [MvPolynomial.eval_rename, eval_rotPoly]
  have hq_hom : q.IsHomogeneous d := by
    dsimp only [q]
    rw [pRot.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
    rw [MvPolynomial.rename_monomial]
    refine isHomogeneous_monomial_of_sum _ ?_
    have hdeg : ∑ i : Fin n, s i = d := isHomogeneous_sum_eq hpRot_hom hs
    rw [← hdeg]
    have hmap : ∀ j : Fin (m + 1), Finsupp.mapDomain eFin.symm s j = s (eFin j) := fun j => by
      simpa using Finsupp.mapDomain_equiv_apply eFin.symm s j
    simp_rw [hmap]
    exact Equiv.sum_comp eFin (fun i => s i)
  have hq_lap : laplacian (m + 1) q = 0 := by
    have hpd : ∀ i : Fin (m + 1),
        MvPolynomial.pderiv i q = MvPolynomial.rename eFin.symm (MvPolynomial.pderiv (eFin i) pRot) := by
      intro i
      have h := MvPolynomial.pderiv_rename eFin.symm.injective (eFin i) pRot
      simpa [q] using h
    rw [laplacian_apply]
    have hpd2 : ∀ i : Fin (m + 1),
        MvPolynomial.pderiv i (MvPolynomial.pderiv i q) =
          MvPolynomial.rename eFin.symm (MvPolynomial.pderiv (eFin i) (MvPolynomial.pderiv (eFin i) pRot)) := by
      intro i
      rw [hpd i]
      have h := MvPolynomial.pderiv_rename eFin.symm.injective (eFin i)
        (MvPolynomial.pderiv (eFin i) pRot)
      simpa using h
    simp_rw [hpd2, ← map_sum]
    have hsum : ∑ i : Fin (m + 1), MvPolynomial.pderiv (eFin i) (MvPolynomial.pderiv (eFin i) pRot) =
        laplacian n pRot := by
      rw [laplacian_apply]
      exact Equiv.sum_comp eFin (fun j => MvPolynomial.pderiv j (MvPolynomial.pderiv j pRot))
    rw [hsum, hpRot_lap, map_zero]
  have hq_pole : MvPolynomial.eval (Pi.single 0 1) q = MvPolynomial.eval v.1.ofLp p := by
    rw [hq_eval]
    refine congrArg (fun x => MvPolynomial.eval x p) ?_
    ext i
    simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Function.comp_apply,
      Pi.single_apply]
    rw [Finset.sum_eq_single (eFin 0)]
    · simp [cols, sphereOrthCols]
    · intro j _ hj
      have hne : eFin.symm j ≠ 0 := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    · intro h0; exact absurd (Finset.mem_univ (eFin 0)) h0
  have heq_eqAvg : eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v =
      ∫ u : Sphere m, MvPolynomial.eval u.1.ofLp (ev0 q) ∂sphereProb m := by
    unfold eqAvg
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [eval_ev0, hq_eval]
    refine congrArg (fun x => MvPolynomial.eval x p) ?_
    ext i
    rw [orthIso_apply]
    simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Function.comp_apply]
    rw [← Equiv.sum_comp eFin]
    simp only [Equiv.symm_apply_apply, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add,
      Fin.cons_succ, cols, sphereOrthCols, Fin.cases_succ]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq_eqAvg, ← hq_pole]
  by_cases hodd : d % 2 = 1
  · simp only [eqEig, hodd, ↓reduceIte, zero_mul]
    exact integral_sphere_odd_homogeneous hm1 hodd (ev0_isHomogeneous hq_hom)
  · have hd_eq : d = 2 * (d / 2) := by omega
    set i := d / 2
    have hq_hom' : q.IsHomogeneous (2 * i) := hd_eq ▸ hq_hom
    have hpol := gaussInt_polar_even hm1 (ev0_isHomogeneous hq_hom')
    have hval := gaussInt_ev0_harmonic_even i q hq_hom' hq_lap
    rw [hval] at hpol
    have hRsq := gaussInt_Rsq_pow m i
    have hpos := gaussInt_Rsq_pow_pos hm1 i
    have hdiv : (∫ u : Sphere m, MvPolynomial.eval u.1.ofLp (ev0 q) ∂sphereProb m) =
        ((-1 : ℝ) ^ i * oddDoubleFact i / gaussInt ((Rsq m) ^ i)) *
          MvPolynomial.eval (Pi.single 0 1) q := by
      have : gaussInt ((Rsq m) ^ i) *
          (∫ u : Sphere m, MvPolynomial.eval u.1.ofLp (ev0 q) ∂sphereProb m) =
          (-1 : ℝ) ^ i * oddDoubleFact i * MvPolynomial.eval (Pi.single 0 1) q := hpol.symm
      field_simp [hpos.ne']
      linarith
    rw [hdiv]
    congr 1
    simp only [eqEig, hodd, ↓reduceIte]
    rw [oddDoubleFact_eq_prod, hRsq, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    have hmc : (m : ℝ) = (n : ℝ) - 1 := by rw [hm, Nat.cast_sub (by omega)]; simp
    rw [hmc]

private lemma eqEig_zero (n : ℕ) : eqEig n 0 = 1 := by
  simp [eqEig]

private lemma eqEig_two (n : ℕ) : eqEig n 2 = -(1 / ((n : ℝ) - 1)) := by
  simp [eqEig]

private lemma abs_eqEig_le_lam4 {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d) :
    |eqEig n d| ≤ 3 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hodd : d % 2 = 1
  · simp only [eqEig, hodd, ↓reduceIte, abs_zero]
    positivity
  · set i := d / 2
    have hi2 : 2 ≤ i := by omega
    have hprod_le : ∀ j, 2 ≤ j →
        (∏ k ∈ Finset.range j, ((2 * (k : ℝ) + 1) / (((n : ℝ) - 1) + 2 * (k : ℝ)))) ≤
          3 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
          Nat.cast_one, mul_zero, zero_add, add_zero, mul_one]
        apply le_of_eq
        field_simp [hn1.ne', hn2.ne']
        ring
      | succ j hj ih =>
        rw [Finset.prod_range_succ]
        have hstep_le : (2 * (j : ℝ) + 1) / (((n : ℝ) - 1) + 2 * (j : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range j,
            ((2 * (k : ℝ) + 1) / (((n : ℝ) - 1) + 2 * (k : ℝ))) :=
          Finset.prod_nonneg fun k _ => by positivity
        calc
          (∏ k ∈ Finset.range j, ((2 * (k : ℝ) + 1) / (((n : ℝ) - 1) + 2 * (k : ℝ)))) *
              ((2 * (j : ℝ) + 1) / (((n : ℝ) - 1) + 2 * (j : ℝ)))
            ≤ (∏ k ∈ Finset.range j, ((2 * (k : ℝ) + 1) / (((n : ℝ) - 1) + 2 * (k : ℝ)))) * 1 :=
              mul_le_mul_of_nonneg_left hstep_le hprod_nonneg
          _ = ∏ k ∈ Finset.range j, ((2 * (k : ℝ) + 1) / (((n : ℝ) - 1) + 2 * (k : ℝ))) := mul_one _
          _ ≤ 3 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) := ih
    simp only [eqEig, hodd, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => by positivity)]
    exact hprod_le i hi2

/-! ## Section 5: Stone-Weierstrass on `S^{n-1}`, Mean Preservation, and Spectral Variance Bound -/

private lemma exists_poly_approx {n : ℕ} (f : C(Sphere n, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ θ : Sphere n, |f θ - MvPolynomial.eval θ.1.ofLp p| < ε := by
  let evalAlg : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Sphere n, ℝ) :=
    MvPolynomial.aeval (fun i : Fin n =>
      ⟨fun θ : Sphere n => θ.1.ofLp i,
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))).comp
          continuous_subtypeVal⟩)
  have heval_apply : ∀ (p : MvPolynomial (Fin n) ℝ) (θ : Sphere n),
      evalAlg p θ = MvPolynomial.eval θ.1.ofLp p := by
    intro p θ
    induction p using MvPolynomial.induction_on with
    | C a => simp [evalAlg]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih => simp [evalAlg, map_mul, ih]
  have hsep : evalAlg.range.SeparatesPoints := by
    intro θ₁ θ₂ hne
    have hne_vec : θ₁.1.ofLp ≠ θ₂.1.ofLp := fun h =>
      hne (by ext1; exact (WithLp.ofLp_injective 2) h)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, θ₁.1.ofLp i ≠ θ₂.1.ofLp i := Function.ne_iff.mp hne_vec
    refine ⟨_, ⟨evalAlg (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    simpa [heval_apply] using hi
  have hdense : evalAlg.range.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints evalAlg.range hsep
  have hf_mem : f ∈ closure (evalAlg.range : Set C(Sphere n, ℝ)) := by
    change f ∈ evalAlg.range.topologicalClosure
    rw [hdense]; trivial
  rw [Metric.mem_closure_iff] at hf_mem
  obtain ⟨g, ⟨p, rfl⟩, hdist⟩ := hf_mem ε hε
  refine ⟨p, fun θ => ?_⟩
  rw [← heval_apply p θ]
  have h1 := ContinuousMap.dist_apply_le_dist θ (f := f) (g := evalAlg p)
  rw [Real.dist_eq] at h1
  exact lt_of_le_of_lt h1 hdist

private lemma continuous_eval_sphere {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun θ : Sphere n => MvPolynomial.eval θ.1.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q ihp ihq =>
    have heq : (fun θ : Sphere n => MvPolynomial.eval θ.1.ofLp (p + q)) =
        fun θ => MvPolynomial.eval θ.1.ofLp p + MvPolynomial.eval θ.1.ofLp q :=
      funext fun θ => map_add _ _ _
    rw [heq]; exact ihp.add ihq
  | mul_X p i ih =>
    have heq : (fun θ : Sphere n => MvPolynomial.eval θ.1.ofLp (p * MvPolynomial.X i)) =
        fun θ => MvPolynomial.eval θ.1.ofLp p * θ.1.ofLp i :=
      funext fun θ => by simp [map_mul]
    rw [heq]
    exact ih.mul (((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))).comp
      continuous_subtypeVal)

private lemma integral_eqAvg {n : ℕ} (hn : 2 ≤ n) {f : Sphere n → ℝ} (hf : Continuous f) :
    ∫ v : Sphere n, eqAvg f v ∂sphereProb n = ∫ θ : Sphere n, f θ ∂sphereProb n := by
  have := sphereProb_isProbabilityMeasure (n := n) (by omega)
  suffices h : ∀ ε > 0, |∫ v, eqAvg f v ∂sphereProb n - ∫ θ, f θ ∂sphereProb n| ≤ 2 * ε by
    by_contra hne
    have hpos : 0 < |∫ v, eqAvg f v ∂sphereProb n - ∫ θ, f θ ∂sphereProb n| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have := h (|∫ v, eqAvg f v ∂sphereProb n - ∫ θ, f θ ∂sphereProb n| / 4) (by linarith)
    linarith
  intro ε hε
  obtain ⟨p, hp⟩ := exists_poly_approx ⟨f, hf⟩ hε
  obtain ⟨D, h, hh_harm, hh_eval⟩ := harmonic_decomp_on_sphere (by omega) p
  have hp_int : ∫ v : Sphere n, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v ∂sphereProb n =
      ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp p ∂sphereProb n := by
    have heq1 : (fun θ : Sphere n => MvPolynomial.eval θ.1.ofLp p) =
        fun θ => ∑ d ∈ Finset.range (D + 1), MvPolynomial.eval θ.1.ofLp (h d) := funext hh_eval
    rw [heq1]
    have heq2 : (fun v : Sphere n => eqAvg (fun θ => ∑ d ∈ Finset.range (D + 1),
          MvPolynomial.eval θ.1.ofLp (h d)) v) =
        fun v => ∑ d ∈ Finset.range (D + 1), eqEig n d * MvPolynomial.eval v.1.ofLp (h d) := by
      ext v
      rw [eqAvg_finset_sum hn _ _ (fun d _ => continuous_eval_sphere (h d))]
      refine Finset.sum_congr rfl fun d _ => eqAvg_harmonic hn (hh_harm d).1 (hh_harm d).2 v
    rw [heq2,
      int_finset_sum_eq _ _ (fun d _ => cont_integrable (by omega)
        (cont_const_mul (eqEig n d) (continuous_eval_sphere (h d)))),
      int_finset_sum_eq _ _ (fun d _ => cont_integrable (by omega) (continuous_eval_sphere (h d)))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul]
    cases d with
    | zero => rw [eqEig_zero, one_mul]
    | succ d =>
      have h0 : ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp (h (d + 1)) ∂sphereProb n = 0 := by
        have horth := spherical_harmonic_orth (n := n) (d := d + 1) (e := 0) (by omega)
          (hh_harm (d + 1)).1 (MvPolynomial.isHomogeneous_one (Fin n) ℝ)
          (hh_harm (d + 1)).2 (laplacian_isHomogeneous_zero (MvPolynomial.isHomogeneous_one (Fin n) ℝ))
          (Nat.succ_ne_zero d)
        simpa using horth
      rw [h0, mul_zero]
  have hp_cont : Continuous (fun θ : Sphere n => MvPolynomial.eval θ.1.ofLp p) :=
    continuous_eval_sphere p
  have hdiff1 : |∫ v, eqAvg f v ∂sphereProb n -
      ∫ v, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v ∂sphereProb n| ≤ ε := by
    rw [← int_sub_cont (by omega) (eqAvg_continuous hn hf) (eqAvg_continuous hn hp_cont)]
    calc
      |∫ v, (eqAvg f v - eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v) ∂sphereProb n|
          ≤ ∫ v, |eqAvg f v - eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v| ∂sphereProb n :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _v, ε ∂sphereProb n := by
            refine integral_mono
              (cont_integrable (by omega) ((eqAvg_continuous hn hf).sub (eqAvg_continuous hn hp_cont)).abs)
              (integrable_const ε) fun v => ?_
            rw [← eqAvg_sub hn hf hp_cont v]
            exact abs_eqAvg_le hn (hf.sub hp_cont) (fun θ => (hp θ).le) v
      _ = ε := by simp
  have hdiff2 : |∫ θ, f θ ∂sphereProb n -
      ∫ θ, MvPolynomial.eval θ.1.ofLp p ∂sphereProb n| ≤ ε := by
    rw [← int_sub_cont (by omega) hf hp_cont]
    calc
      |∫ θ, (f θ - MvPolynomial.eval θ.1.ofLp p) ∂sphereProb n|
          ≤ ∫ θ, |f θ - MvPolynomial.eval θ.1.ofLp p| ∂sphereProb n :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _θ, ε ∂sphereProb n :=
            integral_mono (cont_integrable (by omega) (hf.sub hp_cont).abs)
              (integrable_const ε) fun θ => (hp θ).le
      _ = ε := by simp
  have htri : |∫ v, eqAvg f v ∂sphereProb n - ∫ θ, f θ ∂sphereProb n| ≤
      |∫ v, eqAvg f v ∂sphereProb n - ∫ v, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v ∂sphereProb n| +
      |∫ θ, f θ ∂sphereProb n - ∫ θ, MvPolynomial.eval θ.1.ofLp p ∂sphereProb n| := by
    rw [hp_int]
    have : (∫ v, eqAvg f v ∂sphereProb n) - (∫ θ, f θ ∂sphereProb n) =
        ((∫ v, eqAvg f v ∂sphereProb n) - ∫ θ, MvPolynomial.eval θ.1.ofLp p ∂sphereProb n) -
        ((∫ θ, f θ ∂sphereProb n) - ∫ θ, MvPolynomial.eval θ.1.ofLp p ∂sphereProb n) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

private lemma cauchy_schwarz_sphere {n : ℕ} (hn : 1 ≤ n) {f g : Sphere n → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ θ, f θ * g θ ∂sphereProb n) ^ 2 ≤
      (∫ θ, (f θ) ^ 2 ∂sphereProb n) * (∫ θ, (g θ) ^ 2 ∂sphereProb n) := by
  have := sphereProb_isProbabilityMeasure hn
  have hnonneg : ∀ t : ℝ, 0 ≤ ∫ θ, (t * f θ + g θ) ^ 2 ∂sphereProb n :=
    fun t => integral_nonneg fun θ => sq_nonneg _
  have hexpand : ∀ t : ℝ,
      ∫ θ, (t * f θ + g θ) ^ 2 ∂sphereProb n =
        t ^ 2 * (∫ θ, (f θ) ^ 2 ∂sphereProb n) +
        2 * t * (∫ θ, f θ * g θ ∂sphereProb n) +
        (∫ θ, (g θ) ^ 2 ∂sphereProb n) := by
    intro t
    have h1 : (fun θ : Sphere n => (t * f θ + g θ) ^ 2) =
        fun θ => (t ^ 2 * (f θ) ^ 2 + (2 * t) * (f θ * g θ)) + (g θ) ^ 2 := by ext θ; ring
    rw [h1,
      int_add_cont hn
        (cont_add (cont_const_mul (t ^ 2) (cont_pow hf 2))
          (cont_const_mul (2 * t) (cont_mul hf hg)))
        (cont_pow hg 2),
      int_add_cont hn (cont_const_mul (t ^ 2) (cont_pow hf 2))
        (cont_const_mul (2 * t) (cont_mul hf hg)),
      integral_const_mul, integral_const_mul]
  set A := ∫ θ, (f θ) ^ 2 ∂sphereProb n
  set B := ∫ θ, f θ * g θ ∂sphereProb n
  set C := ∫ θ, (g θ) ^ 2 ∂sphereProb n
  have hA : 0 ≤ A := integral_nonneg fun θ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * B + C := fun t => by
      have := hnonneg t; rw [hexpand t, hA0] at this; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have := hlin (-(C + 1) / (2 * B))
      have hmul : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    rw [hA0, hB0]; simp
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have := hnonneg (-B / A)
    rw [hexpand (-B / A)] at this
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc, div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- Spectral variance bound for `eqAvg` on continuous functions `f : S^{n-1} → ℝ`. -/
private lemma var_eqAvg_le {n : ℕ} (hn : 3 ≤ n) {f g : Sphere n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (b : ℝ)
    (hg_orth : ∀ h : MvPolynomial (Fin n) ℝ,
      h.IsHomogeneous 2 → laplacian n h = 0 →
      ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp h * g θ ∂sphereProb n = 0) :
    let lam2 : ℝ := 1 / ((n : ℝ) - 1)
    let lam4 : ℝ := 3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))
    (∫ v : Sphere n, (eqAvg f v - ∫ u : Sphere n, eqAvg f u ∂sphereProb n) ^ 2 ∂sphereProb n) ≤
      lam4 ^ 2 * (∫ θ : Sphere n, (f θ - b) ^ 2 ∂sphereProb n) +
      (lam2 ^ 2 - lam4 ^ 2) * (∫ θ : Sphere n, (f θ - g θ) ^ 2 ∂sphereProb n) := by
  intro lam2 lam4
  have := sphereProb_isProbabilityMeasure (n := n) (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlam4_le_lam2 : lam4 ≤ lam2 := by
    dsimp only [lam2, lam4]
    rw [div_le_div_iff₀ (mul_pos hn1 hn2) hn1]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlam4_nonneg : 0 ≤ lam4 := by
    dsimp only [lam4]
    positivity
  have hlam_diff_nonneg : 0 ≤ lam2 ^ 2 - lam4 ^ 2 := by nlinarith
  have hpoly : ∀ p : MvPolynomial (Fin n) ℝ,
      (∫ v : Sphere n, (eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v -
        ∫ u : Sphere n, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n) ^ 2
        ∂sphereProb n) ≤
      lam4 ^ 2 * (∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp p - b) ^ 2 ∂sphereProb n) +
      (lam2 ^ 2 - lam4 ^ 2) * (∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp p - g θ) ^ 2 ∂sphereProb n) := by
    intro p
    obtain ⟨D₀, h, hh_harm, hh_eval⟩ := harmonic_decomp_on_sphere (by omega) p
    let D := max D₀ 2
    let h' : ℕ → MvPolynomial (Fin n) ℝ := fun d => if d ≤ D₀ then h d else 0
    have hh'_harm : ∀ d, (h' d).IsHomogeneous d ∧ laplacian n (h' d) = 0 := fun d => by
      dsimp only [h']; split_ifs
      · exact hh_harm d
      · exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
    have hh'_eval : ∀ θ : Sphere n, MvPolynomial.eval θ.1.ofLp p =
        ∑ d ∈ Finset.range (D + 1), MvPolynomial.eval θ.1.ofLp (h' d) := fun θ => by
      rw [hh_eval θ]
      calc
        ∑ d ∈ Finset.range (D₀ + 1), MvPolynomial.eval θ.1.ofLp (h d)
          = ∑ d ∈ Finset.range (D₀ + 1), MvPolynomial.eval θ.1.ofLp (h' d) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              have hle : d ≤ D₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              dsimp only [h']; rw [if_pos hle]
        _ = ∑ d ∈ Finset.range (D + 1), MvPolynomial.eval θ.1.ofLp (h' d) := by
              refine Finset.sum_subset (Finset.range_mono (by omega : D₀ + 1 ≤ D + 1)) ?_
              intro d _ hd
              rw [Finset.mem_range] at hd
              dsimp only [h']; rw [if_neg (by omega), map_zero]
    have horth : ∀ d e, d ≠ e →
        ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp (h' d) *
          MvPolynomial.eval θ.1.ofLp (h' e) ∂sphereProb n = 0 := fun d e hne =>
      spherical_harmonic_orth (by omega) (hh'_harm d).1 (hh'_harm e).1
        (hh'_harm d).2 (hh'_harm e).2 hne
    have hint_sq_sum : ∀ (c : ℕ → ℝ),
        ∫ θ : Sphere n, (∑ d ∈ Finset.range (D + 1), c d * MvPolynomial.eval θ.1.ofLp (h' d)) ^ 2
          ∂sphereProb n =
        ∑ d ∈ Finset.range (D + 1), c d ^ 2 *
          ∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp (h' d)) ^ 2 ∂sphereProb n := by
      intro c
      have hexp : ∀ θ : Sphere n,
          (∑ d ∈ Finset.range (D + 1), c d * MvPolynomial.eval θ.1.ofLp (h' d)) ^ 2 =
          ∑ d ∈ Finset.range (D + 1), ∑ e ∈ Finset.range (D + 1),
            (c d * c e) * (MvPolynomial.eval θ.1.ofLp (h' d) * MvPolynomial.eval θ.1.ofLp (h' e)) := by
        intro θ
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
      simp_rw [hexp]
      rw [int_finset_sum_eq (Finset.range (D + 1))
        (fun d θ => ∑ e ∈ Finset.range (D + 1),
          (c d * c e) * (MvPolynomial.eval θ.1.ofLp (h' d) * MvPolynomial.eval θ.1.ofLp (h' e)))
        (fun d _ => cont_integrable (by omega)
          (cont_finset_sum _ _ fun e _ =>
            cont_const_mul (c d * c e) (cont_mul (continuous_eval_sphere (h' d)) (continuous_eval_sphere (h' e)))))]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [int_finset_sum_eq (Finset.range (D + 1))
        (fun e θ => (c d * c e) * (MvPolynomial.eval θ.1.ofLp (h' d) * MvPolynomial.eval θ.1.ofLp (h' e)))
        (fun e _ => cont_integrable (by omega)
          (cont_const_mul (c d * c e) (cont_mul (continuous_eval_sphere (h' d)) (continuous_eval_sphere (h' e)))))]
      rw [Finset.sum_eq_single d]
      · rw [integral_const_mul, ← sq]
        congr 1; refine integral_congr_ae (ae_of_all _ fun θ => by ring)
      · intro e _ hed
        rw [integral_const_mul, horth d e hed.symm, mul_zero]
      · intro hnd; exact absurd hd hnd
    have h0_const : ∃ a0 : ℝ, ∀ θ : Sphere n, MvPolynomial.eval θ.1.ofLp (h' 0) = a0 := by
      have h0 := (hh'_harm 0).1
      refine ⟨(h' 0).coeff 0, fun θ => ?_⟩
      conv_lhs => rw [(h' 0).as_sum]
      rw [map_sum]
      by_cases hmem : (0 : Fin n →₀ ℕ) ∈ (h' 0).support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro s hs hs0
          have hdeg : ∑ i : Fin n, s i = 0 := isHomogeneous_sum_eq h0 hs
          have : s = 0 := by
            ext i
            have hle : s i ≤ ∑ j : Fin n, s j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have : s i = 0 := by omega
            simp [this]
          exact absurd this hs0
        · intro hnm; exact absurd hmem hnm
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hdeg : ∑ i : Fin n, s i = 0 := isHomogeneous_sum_eq h0 hs
        have : s = 0 := by
          ext i
          have hle : s i ≤ ∑ j : Fin n, s j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have : s i = 0 := by omega
          simp [this]
        exact absurd (this ▸ hs) hmem
    obtain ⟨a0, ha0⟩ := h0_const
    have hmean_p : ∫ u : Sphere n, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n = a0 := by
      rw [integral_eqAvg (by omega) (continuous_eval_sphere p)]
      simp_rw [hh'_eval]
      rw [int_finset_sum_eq _ _ (fun d _ => cont_integrable (by omega) (continuous_eval_sphere _))]
      rw [Finset.sum_eq_single 0]
      · simp [ha0]
      · intro d _ hd0
        have horth0 := spherical_harmonic_orth (n := n) (d := d) (e := 0) (by omega)
          (hh'_harm d).1 (MvPolynomial.isHomogeneous_one (Fin n) ℝ)
          (hh'_harm d).2 (laplacian_isHomogeneous_zero (MvPolynomial.isHomogeneous_one (Fin n) ℝ)) hd0
        simpa using horth0
      · simp
    have heqAvg_sub : ∀ v : Sphere n,
        eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v -
          ∫ u : Sphere n, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n =
        ∑ d ∈ Finset.range (D + 1),
          (if d = 0 then 0 else eqEig n d) * MvPolynomial.eval v.1.ofLp (h' d) := by
      intro v
      rw [hmean_p]
      have h1 : eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v =
          ∑ d ∈ Finset.range (D + 1), eqEig n d * MvPolynomial.eval v.1.ofLp (h' d) := by
        have : (fun θ : Sphere n => MvPolynomial.eval θ.1.ofLp p) =
            fun θ => ∑ d ∈ Finset.range (D + 1), MvPolynomial.eval θ.1.ofLp (h' d) := funext hh'_eval
        rw [this, eqAvg_finset_sum (by omega) _ _ (fun d _ => continuous_eval_sphere _)]
        exact Finset.sum_congr rfl fun d _ => eqAvg_harmonic (by omega) (hh'_harm d).1 (hh'_harm d).2 v
      rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
      simp [eqEig_zero, ha0]
    simp_rw [heqAvg_sub]
    rw [hint_sq_sum]
    set E2 := fun d => ∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp (h' d)) ^ 2 ∂sphereProb n
    have hE2_nonneg : ∀ d, 0 ≤ E2 d := fun d => integral_nonneg fun θ => sq_nonneg _
    have hterm_le : ∀ d ∈ Finset.range (D + 1),
        (if d = 0 then 0 else eqEig n d) ^ 2 * E2 d ≤
          (if d = 0 then 0 else lam4 ^ 2) * E2 d +
          (if d = 2 then lam2 ^ 2 - lam4 ^ 2 else 0) * E2 d := by
      intro d _
      match d with
      | 0 => simp
      | 1 =>
        simp only [Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide, zero_mul, add_zero]
        have h1 : eqEig n 1 = 0 := by simp [eqEig]
        rw [h1, zero_pow two_ne_zero, zero_mul]
        exact mul_nonneg (sq_nonneg _) (hE2_nonneg 1)
      | 2 =>
        simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [eqEig_two]
        have : (-(1 / ((n : ℝ) - 1))) ^ 2 = lam2 ^ 2 := by dsimp only [lam2]; ring
        rw [this]; linarith
      | k + 3 =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 3 ≠ 2 by omega, zero_mul, add_zero]
        have habs := abs_eqEig_le_lam4 hn (d := k + 3) (by omega)
        have hsq : (eqEig n (k + 3)) ^ 2 ≤ lam4 ^ 2 := by
          rw [← sq_abs (eqEig n (k + 3))]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        exact mul_le_mul_of_nonneg_right hsq (hE2_nonneg _)
    have hsum1 : ∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else eqEig n d) ^ 2 * E2 d ≤
        lam4 ^ 2 * (∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else 1) * E2 d) +
        (lam2 ^ 2 - lam4 ^ 2) * E2 2 := by
      calc
        ∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else eqEig n d) ^ 2 * E2 d
          ≤ ∑ d ∈ Finset.range (D + 1),
              ((if d = 0 then 0 else lam4 ^ 2) * E2 d +
               (if d = 2 then lam2 ^ 2 - lam4 ^ 2 else 0) * E2 d) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else lam4 ^ 2) * E2 d) +
            (∑ d ∈ Finset.range (D + 1), (if d = 2 then lam2 ^ 2 - lam4 ^ 2 else 0) * E2 d) :=
            Finset.sum_add_distrib
        _ = lam4 ^ 2 * (∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else 1) * E2 d) +
            (lam2 ^ 2 - lam4 ^ 2) * E2 2 := by
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
            · rw [Finset.sum_eq_single 2]
              · simp
              · intro d _ hd2; simp [hd2]
              · intro h2; exfalso; apply h2; rw [Finset.mem_range]; omega
    have hbound_b : ∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else 1) * E2 d ≤
        ∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp p - b) ^ 2 ∂sphereProb n := by
      have hpb : ∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp p - b) ^ 2 ∂sphereProb n =
          (a0 - b) ^ 2 + ∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else 1) * E2 d := by
        let qSum : Sphere n → ℝ := fun θ =>
          ∑ d ∈ Finset.range (D + 1),
            (if d = 0 then 0 else 1 : ℝ) * MvPolynomial.eval θ.1.ofLp (h' d)
        have hc1 : Continuous qSum :=
          cont_finset_sum _ _ fun d _ => continuous_const.mul (continuous_eval_sphere _)
        have hdecomp : ∀ θ : Sphere n,
            (MvPolynomial.eval θ.1.ofLp p - b) ^ 2 =
            ((a0 - b) ^ 2 + 2 * (a0 - b) * qSum θ) + (qSum θ) ^ 2 := by
          intro θ
          have hlin : MvPolynomial.eval θ.1.ofLp p - b = (a0 - b) + qSum θ := by
            dsimp only [qSum]
            rw [hh'_eval θ, Finset.sum_range_succ', Finset.sum_range_succ']
            simp [ha0]; ring
          rw [hlin]; ring
        simp_rw [hdecomp]
        rw [int_add_cont (by omega)
          (cont_add continuous_const (cont_const_mul (2 * (a0 - b)) hc1)) (cont_pow hc1 2),
          int_add_cont (by omega) continuous_const (cont_const_mul (2 * (a0 - b)) hc1),
          integral_const, probReal_univ, one_smul,
          integral_const_mul]
        have hqSum_sq : ∫ θ : Sphere n, (qSum θ) ^ 2 ∂sphereProb n =
            ∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else 1 : ℝ) ^ 2 * E2 d :=
          hint_sq_sum (fun d => if d = 0 then 0 else 1)
        have hcross0 : ∫ θ : Sphere n, qSum θ ∂sphereProb n = 0 := by
          dsimp only [qSum]
          rw [int_finset_sum_eq _ _ (fun d _ => cont_integrable (by omega)
            (cont_const_mul _ (continuous_eval_sphere _)))]
          refine Finset.sum_eq_zero fun d _ => ?_
          split_ifs with hd0
          · simp
          · simp only [one_mul]
            have := spherical_harmonic_orth (n := n) (d := d) (e := 0) (by omega)
              (hh'_harm d).1 (MvPolynomial.isHomogeneous_one (Fin n) ℝ)
              (hh'_harm d).2 (laplacian_isHomogeneous_zero (MvPolynomial.isHomogeneous_one (Fin n) ℝ)) hd0
            simpa using this
        rw [hcross0, mul_zero, add_zero, hqSum_sq]
        congr 1
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
      rw [hpb]; linarith [sq_nonneg (a0 - b)]
    have hbound_g : E2 2 ≤ ∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp p - g θ) ^ 2 ∂sphereProb n := by
      have hinner : E2 2 = ∫ θ : Sphere n,
          MvPolynomial.eval θ.1.ofLp (h' 2) * (MvPolynomial.eval θ.1.ofLp p - g θ) ∂sphereProb n := by
        have hsub : (fun θ : Sphere n =>
            MvPolynomial.eval θ.1.ofLp (h' 2) * (MvPolynomial.eval θ.1.ofLp p - g θ)) =
            fun θ => MvPolynomial.eval θ.1.ofLp (h' 2) * MvPolynomial.eval θ.1.ofLp p -
              MvPolynomial.eval θ.1.ofLp (h' 2) * g θ := by ext θ; ring
        rw [hsub,
          int_sub_cont (by omega)
            (cont_mul (continuous_eval_sphere (h' 2)) (continuous_eval_sphere p))
            (cont_mul (continuous_eval_sphere (h' 2)) hg),
          hg_orth (h' 2) (hh'_harm 2).1 (hh'_harm 2).2, sub_zero]
        simp_rw [hh'_eval, Finset.mul_sum]
        rw [int_finset_sum_eq _ _ (fun d _ => cont_integrable (by omega)
          (cont_mul (continuous_eval_sphere (h' 2)) (continuous_eval_sphere (h' d))))]
        rw [Finset.sum_eq_single 2]
        · dsimp only [E2]; refine integral_congr_ae (ae_of_all _ fun θ => by ring)
        · intro d _ hd2; exact horth 2 d hd2.symm
        · intro h2; exfalso; apply h2; rw [Finset.mem_range]; omega
      have hcs := cauchy_schwarz_sphere (by omega)
        (continuous_eval_sphere (h' 2)) (cont_sub (continuous_eval_sphere p) hg)
      rw [← hinner] at hcs
      by_cases hE0 : E2 2 = 0
      · rw [hE0]; exact integral_nonneg fun θ => sq_nonneg _
      · have hEpos : 0 < E2 2 := lt_of_le_of_ne (hE2_nonneg 2) (Ne.symm hE0)
        nlinarith
    calc
      ∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else eqEig n d) ^ 2 * E2 d
        ≤ lam4 ^ 2 * (∑ d ∈ Finset.range (D + 1), (if d = 0 then 0 else 1) * E2 d) +
          (lam2 ^ 2 - lam4 ^ 2) * E2 2 := hsum1
      _ ≤ lam4 ^ 2 * (∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp p - b) ^ 2 ∂sphereProb n) +
          (lam2 ^ 2 - lam4 ^ 2) *
            (∫ θ : Sphere n, (MvPolynomial.eval θ.1.ofLp p - g θ) ^ 2 ∂sphereProb n) :=
          add_le_add (mul_le_mul_of_nonneg_left hbound_b (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hbound_g hlam_diff_nonneg)
  set LHS := ∫ v : Sphere n, (eqAvg f v - ∫ u : Sphere n, eqAvg f u ∂sphereProb n) ^ 2 ∂sphereProb n
  set RHS := lam4 ^ 2 * (∫ θ : Sphere n, (f θ - b) ^ 2 ∂sphereProb n) +
    (lam2 ^ 2 - lam4 ^ 2) * (∫ θ : Sphere n, (f θ - g θ) ^ 2 ∂sphereProb n)
  suffices hδ : ∀ δ > 0, LHS ≤ RHS + δ by
    by_contra hlt
    push_neg at hlt
    have := hδ ((LHS - RHS) / 2) (by linarith)
    linarith
  intro δ hδ
  obtain ⟨M, hM1, hMf, hMg, hMb⟩ : ∃ M : ℝ, 1 ≤ M ∧ (∀ θ, |f θ| ≤ M) ∧ (∀ θ, |g θ| ≤ M) ∧ |b| ≤ M := by
    have hcomp1 := (isCompact_univ (X := Sphere n)).image hf.norm
    obtain ⟨M1, hM1⟩ := hcomp1.isBounded.subset_closedBall 0
    have hcomp2 := (isCompact_univ (X := Sphere n)).image hg.norm
    obtain ⟨M2, hM2⟩ := hcomp2.isBounded.subset_closedBall 0
    refine ⟨max (max (max M1 M2) |b|) 1, le_max_right _ _, fun θ => ?_, fun θ => ?_, ?_⟩
    · have h := hM1 ⟨θ, Set.mem_univ _, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h
      exact h.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · have h := hM2 ⟨θ, Set.mem_univ _, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h
      exact h.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (le_max_right _ _).trans (le_max_left _ _)
  let Ctot := 100 * M * (1 + lam2 ^ 2)
  have hCtot : 0 < Ctot := by positivity
  let ε := min 1 (δ / Ctot)
  have hε : 0 < ε := lt_min one_pos (div_pos hδ hCtot)
  have hε1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨p, hp⟩ := exists_poly_approx ⟨f, hf⟩ hε
  have hp_cont := continuous_eval_sphere p
  have hp_bound : ∀ θ : Sphere n, |MvPolynomial.eval θ.1.ofLp p| ≤ M + 1 := fun θ => by
    have h1 : |f θ - MvPolynomial.eval θ.1.ofLp p| < ε := hp θ
    have h2 := hMf θ
    have h3 : |MvPolynomial.eval θ.1.ofLp p| - |f θ| ≤ |f θ - MvPolynomial.eval θ.1.ofLp p| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith [h1, h2, h3, hε1]
  have hsq_diff : ∀ {u v : Sphere n → ℝ}, Continuous u → Continuous v →
      ∀ {K1 K2 : ℝ}, (∀ θ, |u θ + v θ| ≤ K1) → (∀ θ, |u θ - v θ| ≤ K2) →
      |∫ θ, (u θ) ^ 2 ∂sphereProb n - ∫ θ, (v θ) ^ 2 ∂sphereProb n| ≤ K1 * K2 := by
    intro u v hu hv K1 K2 hK1 hK2
    rw [← int_sub_cont (by omega) (cont_pow hu 2) (cont_pow hv 2)]
    calc
      |∫ θ, ((u θ) ^ 2 - (v θ) ^ 2) ∂sphereProb n|
          ≤ ∫ θ, |(u θ) ^ 2 - (v θ) ^ 2| ∂sphereProb n := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, K1 * K2 ∂sphereProb n := by
            refine integral_mono
              (cont_integrable (by omega) ((hu.pow 2).sub (hv.pow 2)).abs)
              (integrable_const _) fun θ => ?_
            have : (u θ) ^ 2 - (v θ) ^ 2 = (u θ + v θ) * (u θ - v θ) := by ring
            rw [this, abs_mul]
            exact mul_le_mul (hK1 θ) (hK2 θ) (abs_nonneg _)
              (le_trans (abs_nonneg _) (hK1 θ))
      _ = K1 * K2 := by simp
  have hmean_diff : |∫ u, eqAvg f u ∂sphereProb n -
      ∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n| ≤ ε := by
    rw [integral_eqAvg (by omega) hf, integral_eqAvg (by omega) hp_cont,
      ← int_sub_cont (by omega) hf hp_cont]
    calc
      |∫ θ, (f θ - MvPolynomial.eval θ.1.ofLp p) ∂sphereProb n|
          ≤ ∫ θ, |f θ - MvPolynomial.eval θ.1.ofLp p| ∂sphereProb n := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, ε ∂sphereProb n :=
            integral_mono (cont_integrable (by omega) (hf.sub hp_cont).abs)
              (integrable_const _) fun θ => (hp θ).le
      _ = ε := by simp
  have hL : |LHS -
      ∫ v, (eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v -
        ∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n) ^ 2 ∂sphereProb n| ≤
      (8 * M + 4) * (2 * ε) := by
    dsimp only [LHS]
    refine hsq_diff (u := fun v => eqAvg f v - ∫ u, eqAvg f u ∂sphereProb n)
      (v := fun v => eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v -
        ∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n)
      ((eqAvg_continuous (by omega) hf).sub continuous_const)
      ((eqAvg_continuous (by omega) hp_cont).sub continuous_const) ?_ ?_
    · intro v
      have h1 := abs_eqAvg_le (by omega) hf hMf v
      have h2 := abs_eqAvg_le (by omega) hp_cont hp_bound v
      have h3 : |∫ u, eqAvg f u ∂sphereProb n| ≤ M := by
        calc
          |∫ u, eqAvg f u ∂sphereProb n| ≤ ∫ u, |eqAvg f u| ∂sphereProb n :=
            abs_integral_le_integral_abs
          _ ≤ ∫ _u, M ∂sphereProb n :=
            integral_mono (cont_integrable (by omega) (eqAvg_continuous (by omega) hf).abs)
              (integrable_const _) (fun u => abs_eqAvg_le (by omega) hf hMf u)
          _ = M := by simp
      have h4 : |∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n| ≤ M + 1 := by
        calc
          |∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n|
              ≤ ∫ u, |eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u| ∂sphereProb n :=
            abs_integral_le_integral_abs
          _ ≤ ∫ _u, M + 1 ∂sphereProb n :=
            integral_mono (cont_integrable (by omega) (eqAvg_continuous (by omega) hp_cont).abs)
              (integrable_const _) (fun u => abs_eqAvg_le (by omega) hp_cont hp_bound u)
          _ = M + 1 := by simp
      have htri : |(eqAvg f v - ∫ u, eqAvg f u ∂sphereProb n) +
          (eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v -
            ∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n)| ≤
          |eqAvg f v| + |∫ u, eqAvg f u ∂sphereProb n| +
          |eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v| +
          |∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n| := by
        linarith [abs_add_le (eqAvg f v - ∫ u, eqAvg f u ∂sphereProb n)
          (eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v -
            ∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n),
          abs_sub (eqAvg f v) (∫ u, eqAvg f u ∂sphereProb n),
          abs_sub (eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v)
            (∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n)]
      linarith
    · intro v
      dsimp only
      have h1 : |eqAvg f v - eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v| ≤ ε := by
        rw [← eqAvg_sub (by omega) hf hp_cont v]
        exact abs_eqAvg_le (by omega) (hf.sub hp_cont) (fun θ => (hp θ).le) v
      have hrew : (eqAvg f v - ∫ u, eqAvg f u ∂sphereProb n) -
          (eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v -
            ∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n) =
          (eqAvg f v - eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v) -
          (∫ u, eqAvg f u ∂sphereProb n -
            ∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n) := by ring
      rw [hrew]
      linarith [abs_sub (eqAvg f v - eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) v)
        (∫ u, eqAvg f u ∂sphereProb n -
          ∫ u, eqAvg (fun θ => MvPolynomial.eval θ.1.ofLp p) u ∂sphereProb n)]
  have hRb : |∫ θ, (MvPolynomial.eval θ.1.ofLp p - b) ^ 2 ∂sphereProb n -
      ∫ θ, (f θ - b) ^ 2 ∂sphereProb n| ≤ (4 * M + 1) * ε := by
    refine hsq_diff (u := fun θ => MvPolynomial.eval θ.1.ofLp p - b) (v := fun θ => f θ - b)
      (hp_cont.sub continuous_const) (hf.sub continuous_const) ?_ ?_
    · intro θ
      dsimp only
      have h1 := hp_bound θ; have h2 := hMf θ
      linarith [abs_add_le (MvPolynomial.eval θ.1.ofLp p - b) (f θ - b),
        abs_sub (MvPolynomial.eval θ.1.ofLp p) b, abs_sub (f θ) b]
    · intro θ
      dsimp only
      have : (MvPolynomial.eval θ.1.ofLp p - b) - (f θ - b) = -(f θ - MvPolynomial.eval θ.1.ofLp p) := by ring
      rw [this, abs_neg]; exact (hp θ).le
  have hRg : |∫ θ, (MvPolynomial.eval θ.1.ofLp p - g θ) ^ 2 ∂sphereProb n -
      ∫ θ, (f θ - g θ) ^ 2 ∂sphereProb n| ≤ (4 * M + 1) * ε := by
    refine hsq_diff (u := fun θ => MvPolynomial.eval θ.1.ofLp p - g θ) (v := fun θ => f θ - g θ)
      (hp_cont.sub hg) (hf.sub hg) ?_ ?_
    · intro θ
      dsimp only
      have h1 := hp_bound θ; have h2 := hMf θ; have h3 := hMg θ
      linarith [abs_add_le (MvPolynomial.eval θ.1.ofLp p - g θ) (f θ - g θ),
        abs_sub (MvPolynomial.eval θ.1.ofLp p) (g θ), abs_sub (f θ) (g θ)]
    · intro θ
      dsimp only
      have : (MvPolynomial.eval θ.1.ofLp p - g θ) - (f θ - g θ) = -(f θ - MvPolynomial.eval θ.1.ofLp p) := by ring
      rw [this, abs_neg]; exact (hp θ).le
  have hmain := hpoly p
  have hL1 := (abs_le.mp hL).2
  have hRb1 := (abs_le.mp hRb).2
  have hRg1 := (abs_le.mp hRg).2
  have hε_le : ε ≤ δ / Ctot := min_le_right _ _
  have herr : (8 * M + 4) * (2 * ε) + lam4 ^ 2 * ((4 * M + 1) * ε) +
      (lam2 ^ 2 - lam4 ^ 2) * ((4 * M + 1) * ε) ≤ δ := by
    have hsimp : (8 * M + 4) * (2 * ε) + lam4 ^ 2 * ((4 * M + 1) * ε) +
        (lam2 ^ 2 - lam4 ^ 2) * ((4 * M + 1) * ε) =
        (16 * M + 8 + (4 * M + 1) * lam2 ^ 2) * ε := by ring
    rw [hsimp]
    have hcoef : 16 * M + 8 + (4 * M + 1) * lam2 ^ 2 ≤ Ctot := by
      dsimp only [Ctot]; nlinarith [sq_nonneg lam2]
    have hmul : (16 * M + 8 + (4 * M + 1) * lam2 ^ 2) * ε ≤ Ctot * (δ / Ctot) :=
      mul_le_mul hcoef hε_le hε.le hCtot.le
    rwa [mul_div_cancel₀ _ hCtot.ne'] at hmul
  dsimp only [RHS]
  nlinarith

/-! ## Section 6 & 7: Main Theorems -/

theorem centralVal_integrable {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K) :
    Integrable (ParallelSections.centralVal K) (sphereProb n) ∧
    Integrable (fun v => (ParallelSections.centralVal K v) ^ 2) (sphereProb n) := by
  have hcont : Continuous (ParallelSections.centralVal K) := by
    have : ParallelSections.centralVal K = fun v => (QVal K)⁻¹ * eqAvg (WFn K) v :=
      funext (centralVal_eq_eqAvg hn hK)
    rw [this]
    exact continuous_const.mul (eqAvg_continuous (by omega) (continuous_WFn hn hK))
  exact ⟨cont_integrable (by omega) hcont, cont_integrable (by omega) (hcont.pow 2)⟩

theorem eq_funk_mean {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (hmean : meanGauge K ≤ AConst n) :
    (∫ v, ParallelSections.centralVal K v ∂sphereProb n) =
      (QVal K)⁻¹ * ∫ θ, ParallelSections.cConst n * (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n ∧
    ParallelSections.cConst n / aConst n ≤
      (∫ v, ParallelSections.centralVal K v ∂sphereProb n) ∧
    (∫ v, ParallelSections.centralVal K v ∂sphereProb n) ≤
      ParallelSections.cConst n * AConst n / aConst n := by
  have := sphereProb_isProbabilityMeasure (n := n) (by omega)
  have hQpos : 0 < QVal K := Spherical.eq_iso_pos (by omega) hK
  have hcpos : 0 < ParallelSections.cConst n := cConst_pos n
  have hapos : 0 < aConst n := aConst_pos n
  have hXcont := continuous_scaledGauge hK.body
  have hXpos : ∀ θ : Sphere n, 0 < scaledGauge K θ := fun θ =>
    lt_of_lt_of_le hapos (Spherical.scaledGauge_bounds hn hK θ).1
  have hmean_eq : (∫ v, ParallelSections.centralVal K v ∂sphereProb n) =
      (QVal K)⁻¹ * ∫ θ, ParallelSections.cConst n * (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n := by
    have hfun : ParallelSections.centralVal K = fun v => (QVal K)⁻¹ * eqAvg (WFn K) v :=
      funext (centralVal_eq_eqAvg hn hK)
    rw [hfun, integral_const_mul, integral_eqAvg (by omega) (continuous_WFn hn hK)]
    rfl
  have hfactor : ∫ θ, ParallelSections.cConst n * (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n =
      (ParallelSections.cConst n / aConst n) *
        ∫ θ, scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => by ring)
  have hXn_cont : Continuous (fun θ : Sphere n => (scaledGauge K θ) ^ (-(n : ℝ))) :=
    hXcont.rpow_const fun θ => Or.inl (hXpos θ).ne'
  have hXn2_cont : Continuous (fun θ : Sphere n => (scaledGauge K θ) ^ (-((n : ℝ) + 2))) :=
    hXcont.rpow_const fun θ => Or.inl (hXpos θ).ne'
  have hXXn_cont : Continuous (fun θ : Sphere n => scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ))) :=
    hXcont.mul hXn_cont
  have hlower_int : QVal K ≤
      ∫ θ, scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n := by
    have hpt : ∀ θ : Sphere n,
        (scaledGauge K θ) ^ (-(n : ℝ)) ≤
          (1 / 3 : ℝ) * (scaledGauge K θ) ^ (-((n : ℝ) + 2)) +
          (2 / 3 : ℝ) * (scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ))) := by
      intro θ
      set t := scaledGauge K θ
      have ht : 0 < t := hXpos θ
      have hrel : t ^ (-((n : ℝ) + 2)) = t ^ (-2 : ℝ) * t ^ (-(n : ℝ)) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have ht2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrel, ht2]
      have hpos_tn : 0 < t ^ (-(n : ℝ)) := Real.rpow_pos_of_pos ht _
      have hineq : (1 : ℝ) ≤ (1 / 3 : ℝ) * (t ^ 2)⁻¹ + (2 / 3 : ℝ) * t := by
        have hsq : 0 ≤ (t - 1) ^ 2 * (2 * t + 1) := by positivity
        have ht2pos : 0 < t ^ 2 := sq_pos_of_pos ht
        rw [show (1 / 3 : ℝ) * (t ^ 2)⁻¹ + (2 / 3 : ℝ) * t =
          (1 + 2 * t ^ 3) / (3 * t ^ 2) by field_simp [ht2pos.ne']]
        rw [one_le_div (by positivity)]
        nlinarith
      nlinarith
    have hint_le : ∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n ≤
        (1 / 3 : ℝ) * (∫ θ, (scaledGauge K θ) ^ (-((n : ℝ) + 2)) ∂sphereProb n) +
        (2 / 3 : ℝ) * (∫ θ, scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n) := by
      calc
        ∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n
          ≤ ∫ θ, ((1 / 3 : ℝ) * (scaledGauge K θ) ^ (-((n : ℝ) + 2)) +
              (2 / 3 : ℝ) * (scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)))) ∂sphereProb n :=
            integral_mono (cont_integrable (by omega) hXn_cont)
              (cont_integrable (by omega) (cont_add (cont_const_mul _ hXn2_cont) (cont_const_mul _ hXXn_cont))) hpt
        _ = _ := by
            rw [int_add_cont (by omega) (cont_const_mul (1 / 3 : ℝ) hXn2_cont)
              (cont_const_mul (2 / 3 : ℝ) hXXn_cont),
              integral_const_mul, integral_const_mul]
    have htrace := Spherical.eq_iso_trace (by omega) hK
    change QVal K ≤ _ at hint_le
    rw [htrace] at hint_le
    linarith
  have hupper_int : ∫ θ, scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n ≤
      AConst n * QVal K := by
    have hcheb : ∫ θ, scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n ≤
        meanGauge K * QVal K := by
      have hpt : ∀ θ φ : Sphere n,
          (scaledGauge K θ - scaledGauge K φ) *
            ((scaledGauge K θ) ^ (-(n : ℝ)) - (scaledGauge K φ) ^ (-(n : ℝ))) ≤ 0 := by
        intro θ φ
        have h1 := hXpos θ; have h2 := hXpos φ
        have hn0 : (-(n : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
        rcases le_total (scaledGauge K θ) (scaledGauge K φ) with hle | hle
        · have hpow : (scaledGauge K φ) ^ (-(n : ℝ)) ≤ (scaledGauge K θ) ^ (-(n : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos h1 hle hn0
          nlinarith
        · have hpow : (scaledGauge K θ) ^ (-(n : ℝ)) ≤ (scaledGauge K φ) ^ (-(n : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos h2 hle hn0
          nlinarith
      have hinner : ∀ θ : Sphere n,
          ∫ φ, (scaledGauge K θ - scaledGauge K φ) *
            ((scaledGauge K θ) ^ (-(n : ℝ)) - (scaledGauge K φ) ^ (-(n : ℝ))) ∂sphereProb n =
          scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) -
          scaledGauge K θ * QVal K -
          meanGauge K * (scaledGauge K θ) ^ (-(n : ℝ)) +
          ∫ φ, scaledGauge K φ * (scaledGauge K φ) ^ (-(n : ℝ)) ∂sphereProb n := by
        intro θ
        have hexp : ∀ φ : Sphere n,
            (scaledGauge K θ - scaledGauge K φ) *
              ((scaledGauge K θ) ^ (-(n : ℝ)) - (scaledGauge K φ) ^ (-(n : ℝ))) =
            ((scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) -
              scaledGauge K θ * (scaledGauge K φ) ^ (-(n : ℝ))) -
              scaledGauge K φ * (scaledGauge K θ) ^ (-(n : ℝ))) +
            scaledGauge K φ * (scaledGauge K φ) ^ (-(n : ℝ)) := by intro φ; ring
        simp_rw [hexp]
        rw [int_add_cont (by omega)
            (cont_sub (cont_sub continuous_const (cont_const_mul (scaledGauge K θ) hXn_cont))
              (cont_mul_const ((scaledGauge K θ) ^ (-(n : ℝ))) hXcont))
            hXXn_cont,
          int_sub_cont (by omega)
            (cont_sub continuous_const (cont_const_mul (scaledGauge K θ) hXn_cont))
            (cont_mul_const ((scaledGauge K θ) ^ (-(n : ℝ))) hXcont),
          int_sub_cont (by omega) continuous_const (cont_const_mul (scaledGauge K θ) hXn_cont),
          integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_mul_const]
        rfl
      have houter : ∫ θ, (((scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) -
          scaledGauge K θ * QVal K) -
          meanGauge K * (scaledGauge K θ) ^ (-(n : ℝ))) +
          ∫ φ, scaledGauge K φ * (scaledGauge K φ) ^ (-(n : ℝ)) ∂sphereProb n) ∂sphereProb n ≤ 0 := by
        refine integral_nonpos fun θ => ?_
        rw [← hinner θ]
        exact integral_nonpos fun φ => hpt θ φ
      rw [int_add_cont (by omega)
          (cont_sub (cont_sub hXXn_cont (cont_mul_const (QVal K) hXcont))
            (cont_const_mul (meanGauge K) hXn_cont))
          continuous_const,
        int_sub_cont (by omega) (cont_sub hXXn_cont (cont_mul_const (QVal K) hXcont))
          (cont_const_mul (meanGauge K) hXn_cont),
        int_sub_cont (by omega) hXXn_cont (cont_mul_const (QVal K) hXcont),
        integral_mul_const, integral_const_mul,
        integral_const, probReal_univ, one_smul] at houter
      change (∫ θ, scaledGauge K θ * (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n) -
        meanGauge K * QVal K - meanGauge K * QVal K +
        (∫ φ, scaledGauge K φ * (scaledGauge K φ) ^ (-(n : ℝ)) ∂sphereProb n) ≤ 0 at houter
      linarith
    exact hcheb.trans (mul_le_mul_of_nonneg_right hmean hQpos.le)
  refine ⟨hmean_eq, ?_, ?_⟩
  · rw [hmean_eq, hfactor]
    have hca : 0 < ParallelSections.cConst n / aConst n := div_pos hcpos hapos
    have hrew : ParallelSections.cConst n / aConst n =
        (QVal K)⁻¹ * ((ParallelSections.cConst n / aConst n) * QVal K) := by
      field_simp [hQpos.ne']
    conv_lhs => rw [hrew]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlower_int hca.le)
      (inv_nonneg.mpr hQpos.le)
  · rw [hmean_eq, hfactor]
    have hca : 0 < ParallelSections.cConst n / aConst n := div_pos hcpos hapos
    have hrew : ParallelSections.cConst n * AConst n / aConst n =
        (QVal K)⁻¹ * ((ParallelSections.cConst n / aConst n) * (AConst n * QVal K)) := by
      field_simp [hQpos.ne']
    conv_rhs => rw [hrew]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hupper_int hca.le)
      (inv_nonneg.mpr hQpos.le)

theorem eq_variance {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (hmean : meanGauge K ≤ AConst n)
    {b s r m η : ℝ} (hη : 0 ≤ η)
    (hlo : m - η ≤ ParallelSections.cConst n / aConst n)
    (hhi : ParallelSections.cConst n * AConst n / aConst n ≤ m + η) :
    (∫ v, (ParallelSections.centralVal K v - m) ^ 2 ∂sphereProb n) ≤
      (QVal K)⁻¹ * ∫ θ, RFn n b s r (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n + η ^ 2 := by
  have := sphereProb_isProbabilityMeasure (n := n) (by omega)
  have hQpos : 0 < QVal K := Spherical.eq_iso_pos (by omega) hK
  have hapos : 0 < aConst n := aConst_pos n
  have hXpos : ∀ θ : Sphere n, 0 < scaledGauge K θ := fun θ =>
    lt_of_lt_of_le hapos (Spherical.scaledGauge_bounds hn hK θ).1
  have hC_cont : Continuous (ParallelSections.centralVal K) := by
    have : ParallelSections.centralVal K = fun v => (QVal K)⁻¹ * eqAvg (WFn K) v :=
      funext (centralVal_eq_eqAvg hn hK)
    rw [this]
    exact continuous_const.mul (eqAvg_continuous (by omega) (continuous_WFn hn hK))
  set μC := ∫ v, ParallelSections.centralVal K v ∂sphereProb n
  have hdecomp : (∫ v, (ParallelSections.centralVal K v - m) ^ 2 ∂sphereProb n) =
      (∫ v, (ParallelSections.centralVal K v - μC) ^ 2 ∂sphereProb n) + (μC - m) ^ 2 := by
    have hexp : ∀ v : Sphere n, (ParallelSections.centralVal K v - m) ^ 2 =
        ((ParallelSections.centralVal K v - μC) ^ 2 +
        2 * (μC - m) * (ParallelSections.centralVal K v - μC)) + (μC - m) ^ 2 := by
      intro v; ring
    simp_rw [hexp]
    rw [int_add_cont (by omega)
        (cont_add (cont_pow (cont_sub hC_cont continuous_const) 2)
          (cont_const_mul (2 * (μC - m)) (cont_sub hC_cont continuous_const)))
        continuous_const,
      int_add_cont (by omega)
        (cont_pow (cont_sub hC_cont continuous_const) 2)
        (cont_const_mul (2 * (μC - m)) (cont_sub hC_cont continuous_const)),
      integral_const_mul,
      int_sub_cont (by omega) hC_cont continuous_const,
      integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul]
    simp [μC]
  have ⟨_, hC_lo, hC_hi⟩ := eq_funk_mean hn hK hmean
  have hbias : (μC - m) ^ 2 ≤ η ^ 2 := by
    have habs : |μC - m| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sq_abs (μC - m)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  let g : Sphere n → ℝ := fun θ => b + s * (JFn K θ - r)
  have hg_cont : Continuous g := continuous_const.add (continuous_const.mul ((continuous_JFn hn hK).sub continuous_const))
  have hg_orth : ∀ h : MvPolynomial (Fin n) ℝ,
      h.IsHomogeneous 2 → laplacian n h = 0 →
      ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp h * g θ ∂sphereProb n = 0 := by
    intro h hh hlap
    have hconst0 : ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp h ∂sphereProb n = 0 := by
      have := spherical_harmonic_orth (n := n) (d := 2) (e := 0) (by omega)
        hh (MvPolynomial.isHomogeneous_one (Fin n) ℝ) hlap
        (laplacian_isHomogeneous_zero (MvPolynomial.isHomogeneous_one (Fin n) ℝ)) (by decide)
      simpa using this
    have hJ0 : ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp h * JFn K θ ∂sphereProb n = 0 := by
      have hdeg2 : ∀ s ∈ h.support,
          (∃ i : Fin n, s = Finsupp.single i 2) ∨
          (∃ i j : Fin n, i ≠ j ∧ s = Finsupp.single i 1 + Finsupp.single j 1) := by
        intro s hs
        have hsum : ∑ i : Fin n, s i = 2 := isHomogeneous_sum_eq hh hs
        by_cases hdiag : ∃ i : Fin n, s i = 2
        · left
          obtain ⟨i, hi⟩ := hdiag
          refine ⟨i, ?_⟩
          ext j
          by_cases hji : j = i
          · subst hji; simp [hi]
          · have hle : s i + s j ≤ ∑ k : Fin n, s k := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => s k)
                (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun _ _ _ => Nat.zero_le _)
              simpa [Finset.sum_pair (Ne.symm hji)] using this
            have hsj : s j = 0 := by omega
            simp [Finsupp.single_apply, hji, Ne.symm hji, hsj]
        · right
          push_neg at hdiag
          have hex1 : ∃ i : Fin n, 0 < s i := by
            by_contra hall; push_neg at hall
            have : ∑ i : Fin n, s i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hall i)
            omega
          obtain ⟨i, hi_pos⟩ := hex1
          have hi_le : s i ≤ 2 := by
            rw [← hsum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hi1 : s i = 1 := by have := hdiag i; omega
          have hex2 : ∃ j : Fin n, j ≠ i ∧ 0 < s j := by
            by_contra hall; push_neg at hall
            have : ∑ k : Fin n, s k = s i :=
              Finset.sum_eq_single i (fun k _ hki => Nat.le_zero.mp (hall k hki)) (by simp)
            omega
          obtain ⟨j, hji, hj_pos⟩ := hex2
          have hj_le : s i + s j ≤ 2 := by
            rw [← hsum]
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => s k)
              (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun _ _ _ => Nat.zero_le _)
            simpa [Finset.sum_pair (Ne.symm hji)] using this
          have hj1 : s j = 1 := by omega
          refine ⟨i, j, hji.symm, ?_⟩
          ext k
          by_cases hki : k = i
          · subst hki; simp [hi1, Finsupp.single_apply, hji, Ne.symm hji]
          · by_cases hkj : k = j
            · subst hkj; simp [hj1, Finsupp.single_apply, hji, Ne.symm hji]
            · have hle3 : s i + s j + s k ≤ 2 := by
                rw [← hsum]
                have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => s l)
                  (Finset.subset_univ ({i, j, k} : Finset (Fin n))) (fun _ _ _ => Nat.zero_le _)
                rw [Finset.sum_insert (by simp [Ne.symm hji, Ne.symm hki]),
                  Finset.sum_pair (Ne.symm hkj)] at h1
                omega
              have hsk : s k = 0 := by omega
              simp [Finsupp.single_apply, hki, Ne.symm hki, hkj, Ne.symm hkj, hsk]
      have htrace_zero : ∑ i : Fin n, h.coeff (Finsupp.single i 2) = 0 := by
        have hlap0 := congrArg (MvPolynomial.eval (0 : Fin n → ℝ)) hlap
        rw [map_zero, h.as_sum, map_sum, map_sum] at hlap0
        have hmono_lap : ∀ s ∈ h.support,
            MvPolynomial.eval (0 : Fin n → ℝ) (laplacian n (MvPolynomial.monomial s (h.coeff s))) =
            ∑ i : Fin n, if s = Finsupp.single i 2 then 2 * h.coeff s else 0 := by
          intro s hs
          rw [laplacian_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
          rcases hdeg2 s hs with ⟨k, rfl⟩ | ⟨k, l, hkl, rfl⟩
          · by_cases hki : k = i
            · subst hki
              have hsub : Finsupp.single k 2 - Finsupp.single k 1 - Finsupp.single k 1 = 0 := by
                ext j; by_cases hj : j = k
                · subst hj; simp
                · simp [Finsupp.single_apply, hj, Ne.symm hj]
              simp [hsub, mul_comm, mul_left_comm]
            · have hne : Finsupp.single k 2 ≠ Finsupp.single i 2 := fun heq => by
                have := congrArg (fun f : Fin n →₀ ℕ => f k) heq
                simp [Finsupp.single_apply, hki, Ne.symm hki] at this
              simp [Finsupp.single_apply, hki, Ne.symm hki, hne]
          · have hne_diag : Finsupp.single k 1 + Finsupp.single l 1 ≠ Finsupp.single i 2 := by
              intro heq
              have := congrArg (fun f : Fin n →₀ ℕ => f k) heq
              by_cases hki : k = i
              · subst hki; simp [Finsupp.single_apply, hkl, hkl.symm] at this
              · simp [Finsupp.single_apply, hkl, hkl.symm, hki, Ne.symm hki] at this
            rw [if_neg hne_diag]
            by_cases hki : i = k
            · subst hki; simp [Finsupp.single_apply, hkl, hkl.symm]
            · by_cases hli : i = l
              · subst hli; simp [Finsupp.single_apply, hkl, hkl.symm]
              · simp [Finsupp.single_apply, hki, Ne.symm hki, hli, Ne.symm hli]
        rw [Finset.sum_congr rfl hmono_lap, Finset.sum_comm] at hlap0
        have hcol : ∀ i : Fin n,
            (∑ s ∈ h.support, if s = Finsupp.single i 2 then 2 * h.coeff s else 0) =
            2 * h.coeff (Finsupp.single i 2) := by
          intro i
          by_cases hmem : Finsupp.single i 2 ∈ h.support
          · rw [Finset.sum_eq_single (Finsupp.single i 2)]
            · simp
            · intro s _ hs; simp [hs]
            · intro hnm; exact absurd hmem hnm
          · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
            refine Finset.sum_eq_zero fun s hs => ?_
            rw [if_neg fun (heq : s = Finsupp.single i 2) => hmem (heq ▸ hs)]
        simp_rw [hcol, ← Finset.mul_sum] at hlap0
        linarith
      have hexp : ∀ θ : Sphere n, MvPolynomial.eval θ.1.ofLp h * JFn K θ =
          ∑ s ∈ h.support, MvPolynomial.eval θ.1.ofLp (MvPolynomial.monomial s (h.coeff s)) * JFn K θ := by
        intro θ
        conv_lhs => rw [h.as_sum]
        rw [map_sum, Finset.sum_mul]
      simp_rw [hexp]
      rw [int_finset_sum_eq _ _ (fun s _ => cont_integrable (by omega)
        (cont_mul (continuous_eval_sphere _) (continuous_JFn hn hK)))]
      have hterm : ∀ s ∈ h.support,
          ∫ θ : Sphere n, MvPolynomial.eval θ.1.ofLp (MvPolynomial.monomial s (h.coeff s)) *
            JFn K θ ∂sphereProb n =
          ∑ i : Fin n, if s = Finsupp.single i 2 then h.coeff s * (QVal K / (n : ℝ)) else 0 := by
        intro s hs
        rcases hdeg2 s hs with ⟨k, rfl⟩ | ⟨k, l, hkl, rfl⟩
        · have hev : ∀ θ : Sphere n,
              MvPolynomial.eval θ.1.ofLp (MvPolynomial.monomial (Finsupp.single k 2)
                (h.coeff (Finsupp.single k 2))) * JFn K θ =
              h.coeff (Finsupp.single k 2) *
                ((scaledGauge K θ) ^ (-((n : ℝ) + 2)) * θ.1.ofLp k * θ.1.ofLp k) := by
            intro θ; simp [MvPolynomial.eval_monomial, JFn, sq]; ring
          simp_rw [hev]
          rw [integral_const_mul, Spherical.eq_iso_cov (by omega) hK k k]
          simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            rw [if_neg]
            intro heq
            have := congrArg (fun f : Fin n →₀ ℕ => f k) heq
            simp [Finsupp.single_apply, hik, Ne.symm hik] at this
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · have hne_diag : ∀ i : Fin n, Finsupp.single k 1 + Finsupp.single l 1 ≠ Finsupp.single i 2 := by
            intro i heq
            have := congrArg (fun f : Fin n →₀ ℕ => f k) heq
            by_cases hki : k = i
            · subst hki; simp [Finsupp.single_apply, hkl, hkl.symm] at this
            · simp [Finsupp.single_apply, hkl, hkl.symm, hki, Ne.symm hki] at this
          simp only [hne_diag, ↓reduceIte, Finset.sum_const_zero]
          have hev : ∀ θ : Sphere n,
              MvPolynomial.eval θ.1.ofLp (MvPolynomial.monomial (Finsupp.single k 1 + Finsupp.single l 1)
                (h.coeff (Finsupp.single k 1 + Finsupp.single l 1))) * JFn K θ =
              h.coeff (Finsupp.single k 1 + Finsupp.single l 1) *
                ((scaledGauge K θ) ^ (-((n : ℝ) + 2)) * θ.1.ofLp k * θ.1.ofLp l) := by
            intro θ
            rw [MvPolynomial.eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
              (fun _ _ _ => pow_add _ _ _)]
            simp [JFn]; ring
          simp_rw [hev]
          rw [integral_const_mul, Spherical.eq_iso_cov (by omega) hK k l, if_neg hkl, mul_zero,
            mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hcol : ∀ i : Fin n,
          (∑ s ∈ h.support, if s = Finsupp.single i 2 then h.coeff s * (QVal K / (n : ℝ)) else 0) =
          h.coeff (Finsupp.single i 2) * (QVal K / (n : ℝ)) := by
        intro i
        by_cases hmem : Finsupp.single i 2 ∈ h.support
        · rw [Finset.sum_eq_single (Finsupp.single i 2)]
          · simp
          · intro s _ hs; simp [hs]
          · intro hnm; exact absurd hmem hnm
        · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
          refine Finset.sum_eq_zero fun s hs => ?_
          rw [if_neg fun (heq : s = Finsupp.single i 2) => hmem (heq ▸ hs)]
      simp_rw [hcol, ← Finset.sum_mul, htrace_zero, zero_mul]
    have hsplit : (fun θ : Sphere n => MvPolynomial.eval θ.1.ofLp h * g θ) =
        fun θ => (b - s * r) * MvPolynomial.eval θ.1.ofLp h +
          s * (MvPolynomial.eval θ.1.ofLp h * JFn K θ) := by
      ext θ; dsimp only [g]; ring
    rw [hsplit,
      int_add_cont (by omega)
        (cont_const_mul (b - s * r) (continuous_eval_sphere h))
        (cont_const_mul s (cont_mul (continuous_eval_sphere h) (continuous_JFn hn hK))),
      integral_const_mul, integral_const_mul, hconst0, hJ0, mul_zero, mul_zero, add_zero]
  have hvar := var_eqAvg_le hn (continuous_WFn hn hK) hg_cont b hg_orth
  have hvarC : (∫ v, (ParallelSections.centralVal K v - μC) ^ 2 ∂sphereProb n) =
      (QVal K)⁻¹ ^ 2 *
        (∫ v, (eqAvg (WFn K) v - ∫ u, eqAvg (WFn K) u ∂sphereProb n) ^ 2 ∂sphereProb n) := by
    have hfun : ParallelSections.centralVal K = fun v => (QVal K)⁻¹ * eqAvg (WFn K) v :=
      funext (centralVal_eq_eqAvg hn hK)
    have hμ : μC = (QVal K)⁻¹ * ∫ u, eqAvg (WFn K) u ∂sphereProb n := by
      dsimp only [μC]; rw [hfun, integral_const_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    rw [hfun, hμ]; ring
  have hinvQ_le : (QVal K)⁻¹ ≤ (AConst n) ^ n := by
    have hmean_pos : 0 < meanGauge K := by
      unfold meanGauge
      calc
        0 < aConst n := hapos
        _ = ∫ _θ : Sphere n, aConst n ∂sphereProb n := by simp
        _ ≤ ∫ θ : Sphere n, scaledGauge K θ ∂sphereProb n :=
          integral_mono (integrable_const _) (cont_integrable (by omega) (continuous_scaledGauge hK.body))
            (fun θ => (Spherical.scaledGauge_bounds hn hK θ).1)
    have hA_pos : 0 < AConst n := lt_of_lt_of_le hmean_pos hmean
    have hjensen := Spherical.jensen_Q_meanGauge hn hK
    have hrpow_le : (AConst n) ^ (-(n : ℝ)) ≤ (meanGauge K) ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hmean_pos hmean (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hle : ((AConst n) ^ n)⁻¹ ≤ QVal K := by
      have : ((AConst n) ^ n)⁻¹ = (AConst n) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg hA_pos.le, Real.rpow_natCast]
      rw [this]
      exact hrpow_le.trans hjensen
    have hAn_pos : 0 < (AConst n) ^ n := pow_pos hA_pos n
    calc
      (QVal K)⁻¹ ≤ (((AConst n) ^ n)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hAn_pos) hle
      _ = (AConst n) ^ n := inv_inv _
  have hRFn_eq : ∀ θ : Sphere n,
      RFn n b s r (scaledGauge K θ / aConst n) * (scaledGauge K θ) ^ (-(n : ℝ)) =
      (AConst n) ^ n *
        ((3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 * (WFn K θ - b) ^ 2 +
         ((1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2) *
           (WFn K θ - g θ) ^ 2) := by
    intro θ
    dsimp only [g]
    unfold RFn WFn JFn
    have hax : aConst n * (scaledGauge K θ / aConst n) = scaledGauge K θ :=
      mul_div_cancel₀ _ hapos.ne'
    have hxx : (scaledGauge K θ) ^ n * (scaledGauge K θ) ^ (-(n : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hXpos θ), add_neg_cancel, Real.rpow_zero]
    rw [hax]
    have h1 : ∀ A B : ℝ, (AConst n) ^ n * scaledGauge K θ ^ n * A * B =
        (AConst n) ^ n * (scaledGauge K θ ^ n * B) * A := fun A B => by ring
    rw [h1, hxx, mul_one]
    congr 1; ring
  have hRHS_eq :
      (QVal K)⁻¹ * ∫ θ, RFn n b s r (scaledGauge K θ / aConst n) *
        (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n =
      (QVal K)⁻¹ * (AConst n) ^ n *
        ((3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 *
            (∫ θ, (WFn K θ - b) ^ 2 ∂sphereProb n) +
         ((1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2) *
            (∫ θ, (WFn K θ - g θ) ^ 2 ∂sphereProb n)) := by
    simp_rw [hRFn_eq]
    rw [integral_const_mul,
      int_add_cont (by omega)
        (cont_const_mul _ (cont_pow (cont_sub (continuous_WFn hn hK) continuous_const) 2))
        (cont_const_mul _ (cont_pow (cont_sub (continuous_WFn hn hK) hg_cont) 2)),
      integral_const_mul, integral_const_mul, mul_assoc]
  have hnonneg_quad : 0 ≤
      (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 *
          (∫ θ, (WFn K θ - b) ^ 2 ∂sphereProb n) +
      ((1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2) *
          (∫ θ, (WFn K θ - g θ) ^ 2 ∂sphereProb n) := by
    have hlam_diff : 0 ≤ (1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 := by
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hn2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : 3 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) - 1) := by
        rw [div_le_div_iff₀ (mul_pos hn1 hn2) hn1]
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have h0 : 0 ≤ 3 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) := by positivity
      nlinarith
    exact add_nonneg
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun θ => sq_nonneg _))
      (mul_nonneg hlam_diff (integral_nonneg fun θ => sq_nonneg _))
  rw [hdecomp, hvarC, hRHS_eq]
  have hvar_le : (QVal K)⁻¹ ^ 2 *
      (∫ v, (eqAvg (WFn K) v - ∫ u, eqAvg (WFn K) u ∂sphereProb n) ^ 2 ∂sphereProb n) ≤
      (QVal K)⁻¹ * (AConst n) ^ n *
        ((3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 *
            (∫ θ, (WFn K θ - b) ^ 2 ∂sphereProb n) +
         ((1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2) *
            (∫ θ, (WFn K θ - g θ) ^ 2 ∂sphereProb n)) := by
    calc
      (QVal K)⁻¹ ^ 2 *
          (∫ v, (eqAvg (WFn K) v - ∫ u, eqAvg (WFn K) u ∂sphereProb n) ^ 2 ∂sphereProb n)
        ≤ (QVal K)⁻¹ ^ 2 *
            ((3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 *
                (∫ θ, (WFn K θ - b) ^ 2 ∂sphereProb n) +
             ((1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2) *
                (∫ θ, (WFn K θ - g θ) ^ 2 ∂sphereProb n)) :=
          mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
      _ = (QVal K)⁻¹ * (QVal K)⁻¹ * _ := by rw [sq]
      _ ≤ (QVal K)⁻¹ * (AConst n) ^ n * _ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinvQ_le (inv_nonneg.mpr hQpos.le))
            hnonneg_quad
  linarith

end PowersSlicing.Proofs.EquatorialVar
