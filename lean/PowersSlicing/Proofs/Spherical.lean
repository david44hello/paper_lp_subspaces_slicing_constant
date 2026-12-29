-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
public import PowersSlicing.Proofs.Potential
public import PowersSlicing.Proofs.Moments
public import PowersSlicing.Proofs.Scalar
public import PowersSlicing.Proofs.Cert.Constants

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Pointwise

namespace PowersSlicing.Proofs.Spherical

/-! # Spherical Comparison (Proposition 3.1) and High Dimensions (`n ≥ 13`)

Proves:
1. `eq_iso_vol`, `eq_iso_cov`, `eq_iso_trace` (equation (3.1)):
   - `QVal K = volume.real K / (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n)`
   - `∫ θ, (scaledGauge K θ) ^ (-(n + 2 : ℝ)) * θ.1.ofLp i * θ.1.ofLp j ∂sphereProb n = (QVal K / n) * (if i = j then 1 else 0)`
   - `∫ θ, (scaledGauge K θ) ^ (-(n + 2 : ℝ)) ∂sphereProb n = QVal K`
   - `0 < QVal K`, `∀ θ, aConst n ≤ scaledGauge K θ ∧ scaledGauge K θ ≤ HConst n / Real.sqrt 3 * aConst n`
   - `QVal K ≥ (meanGauge K) ^ (-(n : ℝ))` (Jensen's inequality)
2. `prop_3_1_upper_small_proof` (`3 ≤ n ≤ 12`): `QVal K ≤ TConst n → meanGauge K ≤ AConst n`.
3. `prop_3_1_upper_large_proof` (`n ≥ 13`): `(max (AConst n) (BConst n)) ^ (-(n : ℝ)) ≤ QVal K`.
4. `thm_1_1_body_large_proof` (`n ≥ 13`): `isotropicConstant (sublevelBody ρ) < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12`.
-/

/-! ## Section 1: Basic Geometry of Symmetric Convex Bodies, Gauges, and Orthogonal Maps -/

private theorem innerVec_comm {n : ℕ} (x y : Vec n) : innerVec x y = innerVec y x := by
  unfold innerVec
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem innerVec_smul_right {n : ℕ} (c : ℝ) (x y : Vec n) :
    innerVec x (c • y) = c * innerVec x y := by
  unfold innerVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring

private theorem innerVec_smul_left {n : ℕ} (c : ℝ) (x y : Vec n) :
    innerVec (c • x) y = c * innerVec x y := by
  rw [innerVec_comm, innerVec_smul_right, innerVec_comm]

private theorem innerVec_add_right {n : ℕ} (x y z : Vec n) :
    innerVec x (y + z) = innerVec x y + innerVec x z := by
  unfold innerVec
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, mul_add]

private theorem innerVec_eq_euclidean_inner {n : ℕ} (x y : Vec n) :
    innerVec x y = @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  simp only [innerVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem sqNormVec_eq_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    sqNormVec x.ofLp = ‖x‖ ^ 2 := by
  rw [sqNormVec, innerVec_eq_euclidean_inner, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq]

private theorem normVec_eq_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    normVec x.ofLp = ‖x‖ := by
  rw [normVec, sqNormVec_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]

private theorem sqNormVec_sphere {n : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sqNormVec θ.1.ofLp = 1 := by
  rw [sqNormVec_eq_norm_sq]
  have h : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  rw [h, one_pow]

private theorem abs_innerVec_le_normVec_mul {n : ℕ} (x y : Vec n) :
    |innerVec x y| ≤ normVec x * normVec y := by
  have h1 := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [← innerVec_eq_euclidean_inner] at h1
  simpa only [← normVec_eq_norm, WithLp.ofLp_toLp] using h1

private theorem symConvexBody_zero_mem_interior {n : ℕ} {K : Set (Vec n)}
    (hK : SymConvexBody K) : (0 : Vec n) ∈ interior K := by
  obtain ⟨x, hx⟩ := hK.interiorNonempty
  have hneg : -x ∈ interior K := by
    have hpre : (fun y : Vec n => -y) ⁻¹' K = K := by
      ext y
      simp only [mem_preimage]
      exact ⟨fun h => by simpa using hK.symm (-y) h, fun h => hK.symm y h⟩
    have h1 : (fun y : Vec n => -y) ⁻¹' interior K = interior ((fun y : Vec n => -y) ⁻¹' K) :=
      (Homeomorph.neg (Vec n)).preimage_interior K
    rw [hpre] at h1
    have : -x ∈ (fun y : Vec n => -y) ⁻¹' interior K := by simpa using hx
    rwa [h1] at this
  have hconv : Convex ℝ (interior K) := hK.convex.interior
  have hmid := hconv hx hneg (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rwa [hz] at hmid

private theorem symConvexBody_nhds_zero {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    K ∈ 𝓝 (0 : Vec n) :=
  mem_interior_iff_mem_nhds.mp (symConvexBody_zero_mem_interior hK)

private theorem symConvexBody_absorbent {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    Absorbent ℝ K :=
  absorbent_nhds_zero (symConvexBody_nhds_zero hK)

private theorem symConvexBody_balanced {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    Balanced ℝ K := by
  rintro a ha _ ⟨x, hx, rfl⟩
  have h0 : (0 : Vec n) ∈ K := interior_subset (symConvexBody_zero_mem_interior hK)
  rw [Real.norm_eq_abs] at ha
  by_cases ha0 : 0 ≤ a
  · have ha1 : a ≤ 1 := by rwa [abs_of_nonneg ha0] at ha
    have := hK.convex hx h0 ha0 (sub_nonneg.mpr ha1) (by ring)
    simpa using this
  · push Not at ha0
    have ha1 : -a ≤ 1 := by rwa [abs_of_neg ha0] at ha
    have hnx : -x ∈ K := hK.symm x hx
    have := hK.convex hnx h0 (neg_nonneg.mpr ha0.le) (sub_nonneg.mpr ha1) (by ring)
    simpa [smul_neg] using this

private theorem symConvexBody_isVonNBounded {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    Bornology.IsVonNBounded ℝ K := by
  rw [Bornology.isVonNBounded_iff]
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨R, hR⟩ := hK.compact.isBounded.subset_closedBall (0 : Vec n)
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  rw [absorbs_iff_norm]
  refine ⟨(max R 0 + 1) / ε, fun c hc => ?_⟩
  have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hc
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
  intro x hx
  have hnx : ‖x‖ ≤ max R 0 := le_trans (mem_closedBall_zero_iff.mp (hR hx)) (le_max_left R 0)
  refine ⟨c⁻¹ • x, hball ?_, smul_inv_smul₀ hc_ne x⟩
  rw [mem_ball_zero_iff, norm_smul, norm_inv]
  have hmul : (max R 0 + 1) ≤ ‖c‖ * ε := (div_le_iff₀ hε).mp hc
  rw [inv_mul_lt_iff₀ hc_pos]
  linarith

private theorem symConvexBody_mem_iff_gauge_le_one {n : ℕ} {K : Set (Vec n)}
    (hK : SymConvexBody K) (x : Vec n) :
    x ∈ K ↔ gauge K x ≤ 1 := by
  have h := gauge_le_one_iff_mem_closure hK.convex (symConvexBody_nhds_zero hK) (x := x)
  rw [hK.compact.isClosed.closure_eq] at h
  exact h.symm

private theorem symConvexBody_gauge_pos {n : ℕ} {K : Set (Vec n)}
    (hK : SymConvexBody K) {x : Vec n} (hx : x ≠ 0) :
    0 < gauge K x :=
  (gauge_pos (symConvexBody_absorbent hK) (symConvexBody_isVonNBounded hK)).mpr hx

private theorem symConvexBody_gauge_continuous {n : ℕ} {K : Set (Vec n)}
    (hK : SymConvexBody K) : Continuous (gauge K) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (symConvexBody_nhds_zero hK)
  have hlip : ∀ x : Vec n, gauge K x ≤ (2 / ε) * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ((ε / (2 * ‖x‖)) • x) ∈ ball (0 : Vec n) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp
        linarith
      have hle : gauge K ((ε / (2 * ‖x‖)) • x) ≤ 1 :=
        gauge_le_one_of_mem (hball hmem)
      rw [gauge_smul_of_nonneg (by positivity)] at hle
      have hpos : 0 < ε / (2 * ‖x‖) := by positivity
      calc gauge K x = (2 * ‖x‖ / ε) * ((ε / (2 * ‖x‖)) * gauge K x) := by field_simp
        _ ≤ (2 * ‖x‖ / ε) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (2 / ε) * ‖x‖ := by ring
  rw [Metric.continuous_iff]
  intro x δ hδ
  refine ⟨δ * ε / 2, by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have habs : |gauge K y - gauge K x| ≤ gauge K (y - x) := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 := gauge_add_le hK.convex (symConvexBody_absorbent hK) x (y - x)
      rw [add_sub_cancel] at h1
      linarith
    · have h1 := gauge_add_le hK.convex (symConvexBody_absorbent hK) y (x - y)
      rw [add_sub_cancel] at h1
      have h2 : gauge K (x - y) = gauge K (y - x) := by
        rw [← neg_sub y x, gauge_neg hK.symm]
      linarith
  calc |gauge K y - gauge K x|
      ≤ gauge K (y - x) := habs
    _ ≤ (2 / ε) * ‖y - x‖ := hlip (y - x)
    _ < (2 / ε) * (δ * ε / 2) := by
        rw [dist_eq_norm] at hy
        exact mul_lt_mul_of_pos_left hy (by positivity)
    _ = δ := by field_simp

private theorem symConvexBody_volume_real_pos {n : ℕ} {K : Set (Vec n)}
    (hK : SymConvexBody K) : 0 < volume.real K := by
  have h1 : 0 < volume (interior K) :=
    isOpen_interior.measure_pos volume hK.interiorNonempty
  have h2 : volume (interior K) ≤ volume K := measure_mono interior_subset
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le h1 h2)) hK.compact.measure_lt_top.ne

private theorem scaledGauge_pos {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < scaledGauge K θ := by
  unfold scaledGauge
  have hne : θ.1.ofLp ≠ 0 := by
    intro h0
    have h1 := sqNormVec_sphere θ
    rw [h0] at h1
    simp [sqNormVec, innerVec] at h1
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (symConvexBody_gauge_pos hK hne)

private def ofLpHomeo (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₜ Vec n where
  toEquiv := WithLp.equiv 2 (Vec n)
  continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)
  continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)

private theorem scaledGauge_continuous {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    Continuous (scaledGauge K) := by
  unfold scaledGauge
  have h1 : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => θ.1.ofLp) :=
    (ofLpHomeo n).continuous.comp continuous_subtypeVal
  exact continuous_const.mul ((symConvexBody_gauge_continuous hK).comp h1)

/-- For any unit vector `u` in `ℝ^n` (`1 ≤ n`), there exists a linear equivalence `U : Vec n ≃ₗ[ℝ] Vec n`
that preserves `volume`, preserves `sqNormVec`, and maps `u · x` to `(U x) 0`. -/
private theorem exists_ortho_first_coord {n : ℕ} (hn : 1 ≤ n) (u : UnitSphere n) :
    ∃ U : Vec n ≃ₗ[ℝ] Vec n,
      MeasurePreserving U volume volume ∧
      (∀ x, sqNormVec (U x) = sqNormVec x) ∧
      (∀ x, (U x) ⟨0, hn⟩ = innerVec u.1 x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e0 : Fin n := ⟨0, hn⟩
  let uE : E := WithLp.toLp 2 u.1
  have huE : ‖uE‖ = 1 := by
    have hsq : ‖uE‖ ^ 2 = 1 := by
      rw [← sqNormVec_eq_norm_sq, WithLp.ofLp_toLp, sqNormVec, u.2]
    nlinarith [norm_nonneg uE]
  have horth : Orthonormal ℝ (({e0} : Set (Fin n)).domRestrict (fun _ : Fin n => uE)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by
      ext
      have hi := i.2
      have hj := j.2
      simp only [mem_singleton_iff] at hi hj
      rw [hi, hj]
    subst hij
    simp [huE]
  have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b e0 = uE := hb e0 rfl
  let Φ : E ≃ₗᵢ[ℝ] E := b.repr
  let toE : Vec n ≃ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (Vec n)).symm
  let U : Vec n ≃ₗ[ℝ] Vec n := (toE.trans Φ.toLinearEquiv).trans toE.symm
  refine ⟨U, ?_, ?_, ?_⟩
  · have hmp1 : MeasurePreserving (⇑toE) volume volume := PiLp.volume_preserving_toLp (Fin n)
    have hmp2 : MeasurePreserving (⇑Φ) volume volume := Φ.measurePreserving
    have hmp3 : MeasurePreserving (⇑toE.symm) volume volume := PiLp.volume_preserving_ofLp (Fin n)
    exact (hmp3.comp (hmp2.comp hmp1))
  · intro x
    change sqNormVec (Φ (WithLp.toLp 2 x)).ofLp = sqNormVec x
    rw [sqNormVec_eq_norm_sq, Φ.norm_map, ← sqNormVec_eq_norm_sq, WithLp.ofLp_toLp]
  · intro x
    change (Φ (WithLp.toLp 2 x)).ofLp e0 = innerVec u.1 x
    rw [show (Φ (WithLp.toLp 2 x)).ofLp e0 = b.repr (WithLp.toLp 2 x) e0 from rfl,
      OrthonormalBasis.repr_apply_apply, hb0, innerVec_eq_euclidean_inner]

/-! ## Section 2: Polar Integration and Equation (3.1) -/

private theorem volume_unitBall_euclidean {n : ℕ} (hn : 1 ≤ n) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal (kappa n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  congr 1
  unfold kappa
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

private theorem volume_toSphere_univ {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ =
      ENNReal.ofReal ((n : ℝ) * kappa n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, volume_unitBall_euclidean hn,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

private theorem volume_toSphere_real_univ {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ =
      (n : ℝ) * kappa n := by
  rw [measureReal_def, volume_toSphere_univ hn,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) (Cert.kappa_pos n).le)]

private theorem isProbabilityMeasure_sphereProb {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (sphereProb n) := by
  refine ⟨?_⟩
  unfold sphereProb
  have hpos : (0 : ℝ) < (n : ℝ) * kappa n :=
    mul_pos (by exact_mod_cast hn) (Cert.kappa_pos n)
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, volume_toSphere_univ hn,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

private theorem integral_toSphere_eq_mul_sphereProb {n : ℕ} (hn : 1 ≤ n)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    (∫ θ, g θ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ((n : ℝ) * kappa n) * ∫ θ, g θ ∂sphereProb n := by
  unfold sphereProb
  rw [integral_smul_measure, volume_toSphere_univ hn]
  have hpos : (0 : ℝ) < (n : ℝ) * kappa n :=
    mul_pos (by exact_mod_cast hn) (Cert.kappa_pos n)
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Polar integration formula on `Vec n` (`1 ≤ n`) for any integrable function `F : Vec n → ℝ`. -/
private theorem polar_integral_vec {n : ℕ} (hn : 1 ≤ n) {F : Vec n → ℝ}
    (hF : Integrable F volume) :
    (∫ x : Vec n, F x) =
      ((n : ℝ) * kappa n) *
        ∫ θ, (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • θ.1.ofLp)) ∂sphereProb n := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial E := inferInstance
  have hofLp_mp : MeasurePreserving (⇑(ofLpHomeo n)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have h1 : (∫ x : Vec n, F x) = ∫ y : E, F y.ofLp :=
    (hofLp_mp.integral_comp (ofLpHomeo n).measurableEmbedding F).symm
  have hF_E : Integrable (fun y : E => F y.ofLp) volume :=
    (hofLp_mp.integrable_comp_emb (ofLpHomeo n).measurableEmbedding).mpr hF
  have h2 : (∫ y : E, F y.ofLp) =
      ∫ y : ({(0 : E)}ᶜ : Set E), F y.1.ofLp ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl (fun y : E => F y.ofLp),
      restrict_compl_singleton]
  have hmp_sph := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  let G : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p => F (p.2.1 • p.1.1.ofLp)
  have hG_comp : (fun y : ({(0 : E)}ᶜ : Set E) => G (homeomorphUnitSphereProd E y)) =
      fun y : ({(0 : E)}ᶜ : Set E) => F y.1.ofLp := by
    funext y
    simp only [G]
    congr 1
    have := homeomorphUnitSphereProd_symm_apply_coe (E := E) (homeomorphUnitSphereProd E y)
    have h2' : ((homeomorphUnitSphereProd E).symm (homeomorphUnitSphereProd E y)).1 = y.1 := by
      simp
    rw [h2'] at this
    have h3 := congrArg WithLp.ofLp this
    rw [WithLp.ofLp_smul] at h3
    exact h3.symm
  have hG_int : Integrable G (volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← hmp_sph.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    change Integrable (fun y : ({(0 : E)}ᶜ : Set E) => G (homeomorphUnitSphereProd E y))
      (volume.comap Subtype.val)
    rw [hG_comp]
    change Integrable ((fun y : E => F y.ofLp) ∘ Subtype.val) (volume.comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF_E.integrableOn
  have h3 : (∫ y : ({(0 : E)}ᶜ : Set E), F y.1.ofLp ∂(volume.comap Subtype.val)) =
      ∫ p, G p ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← hG_comp]
    exact hmp_sph.integral_comp (Homeomorph.measurableEmbedding _) G
  have h4 : (∫ p, G p ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)))) =
      ∫ θ, (∫ r, G (θ, r) ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1))
        ∂(volume : Measure E).toSphere :=
    integral_prod G hG_int
  have h5 : ∀ θ : Metric.sphere (0 : E) 1,
      (∫ r, G (θ, r) ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) =
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • θ.1.ofLp) := by
    intro θ
    rw [hdim, Measure.volumeIoiPow]
    rw [integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hsub : (fun r : Ioi (0 : ℝ) => (ENNReal.ofReal (r.1 ^ (n - 1))).toReal • G (θ, r)) =
        fun r : Ioi (0 : ℝ) => (fun t : ℝ => (ENNReal.ofReal (t ^ (n - 1))).toReal * F (t • θ.1.ofLp)) r.1 := by
      funext r; simp [G, smul_eq_mul]
    rw [hsub, integral_subtype_comap measurableSet_Ioi
      (fun t : ℝ => (ENNReal.ofReal (t ^ (n - 1))).toReal * F (t • θ.1.ofLp))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]
  rw [h1, h2, h3, h4]
  simp_rw [h5]
  rw [integral_toSphere_eq_mul_sphereProb hn]

/-- Radial integral of `r ^ k` over `(0, R]` for `R ≥ 0`. -/
private theorem setIntegral_Ioc_pow {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    (∫ r in Ioc (0 : ℝ) R, r ^ k) = R ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [← intervalIntegral.integral_of_le hR, integral_pow]
  simp

private theorem setIntegral_Ioi_indicator_pow {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    (∫ r in Ioi (0 : ℝ), r ^ k * (Ioc (0 : ℝ) R).indicator (fun _ => (1 : ℝ)) r) =
      R ^ (k + 1) / ((k : ℝ) + 1) := by
  have heq : EqOn (fun r : ℝ => r ^ k * (Ioc (0 : ℝ) R).indicator (fun _ => (1 : ℝ)) r)
      ((Ioc (0 : ℝ) R).indicator (fun r : ℝ => r ^ k)) (Ioi (0 : ℝ)) := by
    intro r _
    by_cases hr : r ∈ Ioc (0 : ℝ) R <;> simp [hr]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Ioc_subset_Ioi_self,
    setIntegral_Ioc_pow hR k]

private theorem mem_symConvexBody_smul_iff {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : 0 < r) :
    r • θ.1.ofLp ∈ K ↔ r ≤ Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ := by
  rw [symConvexBody_mem_iff_gauge_le_one hK, gauge_smul_of_nonneg hr.le]
  have hX : 0 < scaledGauge K θ := scaledGauge_pos hK θ
  have hsq : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hg : gauge K θ.1.ofLp = scaledGauge K θ / Real.sqrt ((n : ℝ) + 2) := by
    unfold scaledGauge
    field_simp [hsq.ne']
  rw [hg]
  constructor
  · intro h
    rw [le_div_iff₀ hX]
    have h1 := mul_le_mul_of_nonneg_right h hsq.le
    calc r * scaledGauge K θ = r * (scaledGauge K θ / Real.sqrt ((n : ℝ) + 2)) * Real.sqrt ((n : ℝ) + 2) := by
          field_simp [hsq.ne']
      _ ≤ 1 * Real.sqrt ((n : ℝ) + 2) := h1
      _ = Real.sqrt ((n : ℝ) + 2) := one_mul _
  · intro h
    rw [le_div_iff₀ hX] at h
    calc r * (scaledGauge K θ / Real.sqrt ((n : ℝ) + 2))
        = (r * scaledGauge K θ) / Real.sqrt ((n : ℝ) + 2) := by ring
      _ ≤ Real.sqrt ((n : ℝ) + 2) / Real.sqrt ((n : ℝ) + 2) :=
          div_le_div_of_nonneg_right h hsq.le
      _ = 1 := div_self hsq.ne'

private theorem sqrt_rpow_nat (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    (Real.sqrt a) ^ m = a ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  ring_nf

theorem eq_iso_vol {n : ℕ} (hn : 1 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K) :
    QVal K = volume.real K / (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) := by
  have hKbody := hK.body
  have hKmeas : MeasurableSet K := hKbody.compact.isClosed.measurableSet
  have hvol_eq : volume.real K = ∫ x : Vec n, K.indicator (fun _ => (1 : ℝ)) x := by
    rw [integral_indicator_const _ hKmeas, smul_eq_mul, mul_one]
  have hint' : Integrable (K.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const hKbody.compact.measure_lt_top.ne).integrable_indicator hKmeas
  have hpol := polar_integral_vec hn hint'
  rw [← hvol_eq] at hpol
  have hrad : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * K.indicator (fun _ => (1 : ℝ)) (r • θ.1.ofLp)) =
        (((n : ℝ) + 2) ^ ((n : ℝ) / 2) / (n : ℝ)) * (scaledGauge K θ) ^ (-(n : ℝ)) := by
    intro θ
    set R := Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ
    have hX : 0 < scaledGauge K θ := scaledGauge_pos hKbody θ
    have hR : 0 < R := div_pos (Real.sqrt_pos.mpr (by positivity)) hX
    have heq : EqOn (fun r : ℝ => r ^ (n - 1) * K.indicator (fun _ => (1 : ℝ)) (r • θ.1.ofLp))
        (fun r : ℝ => r ^ (n - 1) * (Ioc (0 : ℝ) R).indicator (fun _ => (1 : ℝ)) r) (Ioi (0 : ℝ)) := by
      intro r hr
      simp only [Set.mem_Ioi] at hr
      by_cases hmem : r ≤ R
      · have h1 : r • θ.1.ofLp ∈ K := (mem_symConvexBody_smul_iff hKbody θ hr).mpr hmem
        have h2 : r ∈ Ioc (0 : ℝ) R := ⟨hr, hmem⟩
        simp only [indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : r • θ.1.ofLp ∉ K := fun hm => hmem ((mem_symConvexBody_smul_iff hKbody θ hr).mp hm)
        have h2 : r ∉ Ioc (0 : ℝ) R := fun hm => hmem hm.2
        simp only [indicator_of_notMem h1, indicator_of_notMem h2]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_Ioi_indicator_pow hR.le (n - 1)]
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by rw [hn1]
      simpa using this
    rw [hn1, hcast]
    simp only [R, div_pow, sqrt_rpow_nat _ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2),
      Real.rpow_neg hX.le, Real.rpow_natCast]
    ring
  simp_rw [hrad] at hpol
  rw [integral_const_mul] at hpol
  have hQ : volume.real K = (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) * QVal K := by
    unfold QVal
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc volume.real K = ((n : ℝ) * kappa n) *
          ((((n : ℝ) + 2) ^ ((n : ℝ) / 2) / (n : ℝ)) *
            ∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n) := hpol
      _ = (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) *
            ∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n := by
          field_simp [hn0]
  have hden : (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Cert.kappa_pos n)).ne'
  rw [hQ, mul_div_cancel_left₀ _ hden]

theorem eq_iso_pos {n : ℕ} (hn : 1 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K) :
    0 < QVal K := by
  rw [eq_iso_vol hn hK]
  exact div_pos (symConvexBody_volume_real_pos hK.body)
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Cert.kappa_pos n))

theorem eq_iso_cov {n : ℕ} (hn : 1 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (i j : Fin n) :
    (∫ θ, (scaledGauge K θ) ^ (-((n : ℝ) + 2)) * θ.1.ofLp i * θ.1.ofLp j ∂sphereProb n) =
      (QVal K / (n : ℝ)) * (if i = j then 1 else 0) := by
  have hKbody := hK.body
  have hKmeas : MeasurableSet K := hKbody.compact.isClosed.measurableSet
  have hcov_ij : (∫ x : Vec n, x i * x j * unifDensity K x) = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hK.cov_one i) j
    simp only [Entropy.Affine.cov, Matrix.of_apply, hK.mean_zero, sub_zero, Matrix.one_apply] at h
    exact h
  have hint : Integrable (fun x : Vec n => x i * x j * unifDensity K x) volume := by
    have heq : (fun x : Vec n => x i * x j * unifDensity K x) =
        K.indicator (fun x : Vec n => x i * x j * (volume.real K)⁻¹) := by
      funext x
      by_cases hx : x ∈ K <;> simp [unifDensity, hx]
    rw [heq]
    have hcont : Continuous (fun x : Vec n => x i * x j * (volume.real K)⁻¹) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact hKbody.compact).integrable_indicator hKmeas
  have hpol := polar_integral_vec hn hint
  rw [hcov_ij] at hpol
  have hrad : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
          ((r • θ.1.ofLp) i * (r • θ.1.ofLp) j * unifDensity K (r • θ.1.ofLp))) =
        ((volume.real K)⁻¹ * ((n : ℝ) + 2) ^ ((n : ℝ) / 2)) *
          ((scaledGauge K θ) ^ (-((n : ℝ) + 2)) * θ.1.ofLp i * θ.1.ofLp j) := by
    intro θ
    set R := Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ
    have hX : 0 < scaledGauge K θ := scaledGauge_pos hKbody θ
    have hR : 0 < R := div_pos (Real.sqrt_pos.mpr (by positivity)) hX
    have heq : EqOn (fun r : ℝ => r ^ (n - 1) *
          ((r • θ.1.ofLp) i * (r • θ.1.ofLp) j * unifDensity K (r • θ.1.ofLp)))
        (fun r : ℝ => ((volume.real K)⁻¹ * θ.1.ofLp i * θ.1.ofLp j) *
          (r ^ (n + 1) * (Ioc (0 : ℝ) R).indicator (fun _ => (1 : ℝ)) r)) (Ioi (0 : ℝ)) := by
      intro r hr
      simp only [Set.mem_Ioi] at hr
      have hpow : r ^ (n - 1) * r * r = r ^ (n + 1) := by
        rw [← pow_succ, ← pow_succ]
        congr 1
        omega
      by_cases hmem : r ≤ R
      · have h1 : r • θ.1.ofLp ∈ K := (mem_symConvexBody_smul_iff hKbody θ hr).mpr hmem
        have h2 : r ∈ Ioc (0 : ℝ) R := ⟨hr, hmem⟩
        simp only [unifDensity, indicator_of_mem h1, indicator_of_mem h2, Pi.smul_apply, smul_eq_mul]
        calc r ^ (n - 1) * (r * θ.1.ofLp i * (r * θ.1.ofLp j) * (volume.real K)⁻¹)
            = (volume.real K)⁻¹ * θ.1.ofLp i * θ.1.ofLp j * ((r ^ (n - 1) * r * r) * 1) := by ring
          _ = _ := by rw [hpow]
      · have h1 : r • θ.1.ofLp ∉ K := fun hm => hmem ((mem_symConvexBody_smul_iff hKbody θ hr).mp hm)
        have h2 : r ∉ Ioc (0 : ℝ) R := fun hm => hmem hm.2
        simp only [unifDensity, indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      setIntegral_Ioi_indicator_pow hR.le (n + 1)]
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hRpow : R ^ (n + 1 + 1) =
        ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) * (scaledGauge K θ) ^ (-((n : ℝ) + 2)) := by
      have hsq : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
      simp only [R, div_pow]
      have h1 : Real.sqrt ((n : ℝ) + 2) ^ (n + 1 + 1) =
          ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * ((n : ℝ) + 2) := by
        rw [show n + 1 + 1 = n + 2 from rfl, pow_add, sqrt_rpow_nat _ (by positivity), hsq]
      have h2 : (scaledGauge K θ) ^ (n + 1 + 1) = ((scaledGauge K θ) ^ (-((n : ℝ) + 2)))⁻¹ := by
        rw [Real.rpow_neg hX.le, inv_inv, show ((n : ℝ) + 2) = ((n + 1 + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [h1, h2, div_inv_eq_mul]
    rw [hRpow]
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hn2]
  simp_rw [hrad] at hpol
  rw [integral_const_mul] at hpol
  have hvol_pos : 0 < volume.real K := symConvexBody_volume_real_pos hKbody
  have hQvol := eq_iso_vol hn hK
  have hcoeff : ((n : ℝ) * kappa n) * ((volume.real K)⁻¹ * ((n : ℝ) + 2) ^ ((n : ℝ) / 2)) =
      (n : ℝ) / QVal K := by
    rw [hQvol]
    have hden : (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Cert.kappa_pos n)).ne'
    field_simp [hvol_pos.ne', hden]
  rw [← mul_assoc, hcoeff] at hpol
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ0 : QVal K ≠ 0 := (eq_iso_pos hn hK).ne'
  have hfinal := congrArg (fun t => (QVal K / (n : ℝ)) * t) hpol
  rw [← mul_assoc] at hfinal
  have hcancel : QVal K / (n : ℝ) * ((n : ℝ) / QVal K) = 1 := by field_simp [hn0, hQ0]
  rw [hcancel, one_mul] at hfinal
  exact hfinal.symm

theorem eq_iso_trace {n : ℕ} (hn : 1 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K) :
    (∫ θ, (scaledGauge K θ) ^ (-((n : ℝ) + 2)) ∂sphereProb n) = QVal K := by
  have : IsProbabilityMeasure (sphereProb n) := isProbabilityMeasure_sphereProb hn
  have hcont_pow : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (scaledGauge K θ) ^ (-((n : ℝ) + 2))) :=
    (scaledGauge_continuous hK.body).rpow_const fun θ => Or.inl (scaledGauge_pos hK.body θ).ne'
  have hint_i : ∀ i : Fin n,
      Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (scaledGauge K θ) ^ (-((n : ℝ) + 2)) * θ.1.ofLp i * θ.1.ofLp i) (sphereProb n) := by
    intro i
    have hc : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (scaledGauge K θ) ^ (-((n : ℝ) + 2)) * θ.1.ofLp i * θ.1.ofLp i) := by
      have hcoord : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => θ.1.ofLp i) :=
        (continuous_apply i).comp ((ofLpHomeo n).continuous.comp continuous_subtypeVal)
      exact (hcont_pow.mul hcoord).mul hcoord
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∑ i : Fin n, ∫ θ, (scaledGauge K θ) ^ (-((n : ℝ) + 2)) * θ.1.ofLp i * θ.1.ofLp i ∂sphereProb n) =
      ∫ θ, (scaledGauge K θ) ^ (-((n : ℝ) + 2)) ∂sphereProb n := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hint_i i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have hsq : ∑ i : Fin n, θ.1.ofLp i * θ.1.ofLp i = 1 := sqNormVec_sphere θ
    calc ∑ i : Fin n, (scaledGauge K θ) ^ (-((n : ℝ) + 2)) * θ.1.ofLp i * θ.1.ofLp i
        = (scaledGauge K θ) ^ (-((n : ℝ) + 2)) * ∑ i : Fin n, θ.1.ofLp i * θ.1.ofLp i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = (scaledGauge K θ) ^ (-((n : ℝ) + 2)) := by rw [hsq, mul_one]
  rw [← hsum]
  simp_rw [eq_iso_cov hn hK]
  simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-! ## Section 3: 1D Marginal Support Bounds via Brunn–Minkowski, `scaledGauge_bounds`, Jensen, and `Q > T` -/

private theorem supportFn_props {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) (u : UnitSphere n) :
    0 < supportFn K u.1 ∧
    (∀ x ∈ K, innerVec u.1 x ≤ supportFn K u.1) ∧
    (∃ p ∈ K, innerVec u.1 p = supportFn K u.1) := by
  let S : Set ℝ := {r : ℝ | ∃ x ∈ K, r = innerVec u.1 x}
  have hcont : Continuous (fun x : Vec n => innerVec u.1 x) := by
    unfold innerVec; fun_prop
  have hS_eq : S = (fun x => innerVec u.1 x) '' K := by
    ext r; simp only [S, mem_ofPred_eq, mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have hne : K.Nonempty := hK.interiorNonempty.mono interior_subset
  have hS_comp : IsCompact S := hS_eq ▸ hK.compact.image hcont
  have hS_ne : S.Nonempty := hS_eq ▸ hne.image _
  have hsup_mem : sSup S ∈ S := hS_comp.sSup_mem hS_ne
  obtain ⟨p, hpK, hp_eq⟩ := hsup_mem
  have hle : ∀ x ∈ K, innerVec u.1 x ≤ supportFn K u.1 := fun x hx =>
    le_csSup hS_comp.bddAbove ⟨x, hx, rfl⟩
  have hpos : 0 < supportFn K u.1 := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (symConvexBody_nhds_zero hK)
    have hmem : ((ε / 2) • u.1) ∈ K := by
      apply hball
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hnu : ‖u.1‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have h1 : (u.1 i) ^ 2 ≤ innerVec u.1 u.1 := by
          unfold innerVec
          have hsingle := Finset.single_le_sum (f := fun j => u.1 j * u.1 j)
            (fun j _ => mul_self_nonneg (u.1 j)) (Finset.mem_univ i)
          simpa [sq] using hsingle
        rw [u.2] at h1
        rw [Real.norm_eq_abs]
        nlinarith [sq_abs (u.1 i), abs_nonneg (u.1 i)]
      nlinarith
    have hval := hle _ hmem
    rw [innerVec_smul_right, u.2, mul_one] at hval
    linarith
  exact ⟨hpos, hle, ⟨p, hpK, hp_eq.symm⟩⟩

/-- 1D marginal support bounds for an isotropic symmetric convex body:
for every unit direction `u`, `√3 ≤ supportFn K u.1 ≤ HConst n`. -/
private theorem supportFn_isotropic_bounds {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)}
    (hK : IsIsotropicBody K) (u : UnitSphere n) :
    Real.sqrt 3 ≤ supportFn K u.1 ∧ supportFn K u.1 ≤ HConst n := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨U, hU_mp, _, hU0⟩ := exists_ortho_first_coord hn1 u
  let K' : Set (Vec n) := U '' K
  let hU_homeo : Vec n ≃ₜ Vec n := U.toContinuousLinearEquiv.toHomeomorph
  have hK'body : SymConvexBody K' := {
    compact := hK.body.compact.image hU_homeo.continuous
    convex := hK.body.convex.linear_image (U : Vec n →ₗ[ℝ] Vec n)
    interiorNonempty := by
      obtain ⟨x, hx⟩ := hK.body.interiorNonempty
      refine ⟨U x, ?_⟩
      have h1 : U '' interior K = interior (U '' K) := hU_homeo.image_interior K
      change U x ∈ interior (U '' K)
      rw [← h1]
      exact ⟨x, hx, rfl⟩
    symm := by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨-x, hK.body.symm x hx, map_neg U x⟩
  }
  have hK'meas : MeasurableSet K' := hK'body.compact.isClosed.measurableSet
  have hKmeas : MeasurableSet K := hK.body.compact.isClosed.measurableSet
  have hvol_eq : volume.real K' = volume.real K := by
    have h1 : volume K' = volume K := by
      have hpre : U ⁻¹' K' = K := Set.preimage_image_eq K U.injective
      rw [← hU_mp.measure_preimage hK'meas.nullMeasurableSet, hpre]
    simp [measureReal_def, h1]
  have hvol_pos : 0 < volume.real K' := symConvexBody_volume_real_pos hK'body
  -- Second moment of first coordinate on K' is 1
  have hmom2_K' : (∫ x : Vec n, (x ⟨0, hn1⟩) ^ 2 * unifDensity K' x) = 1 := by
    have h1 : (∫ x : Vec n, (x ⟨0, hn1⟩) ^ 2 * unifDensity K' x) =
        ∫ x : Vec n, (innerVec u.1 x) ^ 2 * unifDensity K x := by
      have hcomp := hU_mp.integral_comp hU_homeo.measurableEmbedding
        (fun y : Vec n => (y ⟨0, hn1⟩) ^ 2 * unifDensity K' y)
      rw [← hcomp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hU0 x]
      congr 1
      by_cases hx : x ∈ K
      · have hUx : U x ∈ K' := ⟨x, hx, rfl⟩
        simp [unifDensity, hx, hUx, hvol_eq]
      · have hUx : U x ∉ K' := by
          rintro ⟨y, hy, hyx⟩
          exact hx (U.injective hyx ▸ hy)
        simp [unifDensity, hx, hUx]
    rw [h1]
    have h_int_ij : ∀ i j : Fin n,
        Integrable (fun x : Vec n => u.1 i * u.1 j * (x i * x j * unifDensity K x)) volume := by
      intro i j
      have heq : (fun x : Vec n => u.1 i * u.1 j * (x i * x j * unifDensity K x)) =
          K.indicator (fun x : Vec n => u.1 i * u.1 j * (x i * x j * (volume.real K)⁻¹)) := by
        funext x; by_cases hx : x ∈ K <;> simp [unifDensity, hx]
      rw [heq]
      have hcont : Continuous (fun x : Vec n => u.1 i * u.1 j * (x i * x j * (volume.real K)⁻¹)) := by
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact hK.body.compact).integrable_indicator hKmeas
    have hexpand : (fun x : Vec n => (innerVec u.1 x) ^ 2 * unifDensity K x) =
        fun x => ∑ i : Fin n, ∑ j : Fin n, u.1 i * u.1 j * (x i * x j * unifDensity K x) := by
      funext x
      unfold innerVec
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexpand, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => h_int_ij i j]
    simp_rw [integral_finsetSum _ fun j _ => h_int_ij _ j, integral_const_mul]
    have hcov : ∀ i j : Fin n, (∫ x : Vec n, x i * x j * unifDensity K x) = if i = j then 1 else 0 := by
      intro i j
      have h := congrFun (congrFun hK.cov_one i) j
      simp only [Entropy.Affine.cov, Matrix.of_apply, hK.mean_zero, sub_zero, Matrix.one_apply] at h
      exact h
    simp_rw [hcov]
    calc ∑ i : Fin n, ∑ j : Fin n, u.1 i * u.1 j * (if i = j then (1 : ℝ) else 0)
        = ∑ i : Fin n, u.1 i * u.1 i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = 1 := u.2
  -- Now work in dimension m + 1 = n (so m = n - 1 ≥ 2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  subst hm
  have hm2 : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  obtain ⟨hH_pos, hH_le, ⟨p0, hp0K, hp0_eq⟩⟩ := supportFn_props hK.body u
  set H := supportFn K u.1
  have hK'_bound : ∀ x ∈ K', |x 0| ≤ H := by
    rintro y ⟨x, hx, rfl⟩
    rw [abs_le]
    have hpos_x : U x 0 ≤ H := by rw [show (0 : Fin (m + 1)) = ⟨0, hn1⟩ from rfl, hU0]; exact hH_le x hx
    have hneg_x : -(U x 0) ≤ H := by
      have hnx := hH_le (-x) (hK.body.symm x hx)
      rw [show (0 : Fin (m + 1)) = ⟨0, hn1⟩ from rfl, hU0]
      have : innerVec u.1 (-x) = -innerVec u.1 x := by
        simpa [neg_one_smul] using innerVec_smul_right (-1 : ℝ) u.1 x
      linarith
    exact ⟨by linarith, hpos_x⟩
  -- Define slices S(t) ⊆ Vec m and 1D marginal density g(t)
  let eSplit : Vec (m + 1) ≃ᵐ ℝ × Vec m :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have heSplit_symm : ∀ (t : ℝ) (y : Vec m), eSplit.symm (t, y) = Fin.cons (α := fun _ => ℝ) t y := by
    intro t y
    ext i
    refine Fin.cases ?_ ?_ i
    · change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) 0 t y 0 = Fin.cons (α := fun _ => ℝ) t y 0
      rw [Fin.insertNth_apply_same, Fin.cons_zero]
    · intro j
      change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) 0 t y j.succ = Fin.cons (α := fun _ => ℝ) t y j.succ
      have hs : (0 : Fin (m + 1)).succAbove j = j.succ := rfl
      rw [← hs, Fin.insertNth_apply_succAbove, hs, Fin.cons_succ]
  have hsplit_mp : MeasurePreserving eSplit volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let S : ℝ → Set (Vec m) := fun t => {y : Vec m | eSplit.symm (t, y) ∈ K'}
  let g : ℝ → ℝ := fun t => (volume.real K')⁻¹ * volume.real (S t)
  have hvol_neg : ∀ A : Set (Vec m), volume (-A) = volume A := by
    intro A
    have hsm : -A = (-1 : ℝ) • A := by
      ext x; simp [Set.mem_neg]
    rw [hsm, Measure.addHaar_smul, Module.finrank_fin_fun]
    simp
  have hS_symm : ∀ t, S (-t) = -S t := by
    intro t; ext y
    simp only [S, mem_ofPred_eq, Set.mem_neg]
    have hneg : eSplit.symm (-t, y) = -(eSplit.symm (t, -y)) := by
      rw [heSplit_symm, heSplit_symm]
      ext i
      refine Fin.cases ?_ ?_ i <;> simp
    rw [hneg]
    exact ⟨fun h => by simpa using hK'body.symm _ h, fun h => hK'body.symm _ h⟩
  have hg_even : ∀ t, g (-t) = g t := by
    intro t
    simp only [g, hS_symm t, measureReal_def, hvol_neg]
  have hS_compact : ∀ t, IsCompact (S t) := by
    intro t
    have hcont : Continuous (fun y : Vec m => eSplit.symm (t, y)) := by
      refine continuous_pi fun i => Fin.cases ?_ ?_ i
      · simp_rw [heSplit_symm, Fin.cons_zero]; exact continuous_const
      · intro j; simp_rw [heSplit_symm, Fin.cons_succ]; exact continuous_apply j
    have hclosed : IsClosed (S t) := hK'body.compact.isClosed.preimage hcont
    obtain ⟨R, hR⟩ := hK'body.compact.isBounded.subset_closedBall 0
    have hsub : S t ⊆ closedBall (0 : Vec m) R := by
      intro y hy
      have h1 := hR hy
      rw [mem_closedBall_zero_iff] at h1 ⊢
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _ |>.trans h1)]
      intro j
      have hj := (norm_le_pi_norm (eSplit.symm (t, y)) j.succ).trans h1
      rwa [heSplit_symm, Fin.cons_succ] at hj
    exact (isCompact_closedBall (0 : Vec m) R).of_isClosed_subset hclosed hsub
  have hS_empty : ∀ t, H < |t| → S t = ∅ := by
    intro t ht
    ext y
    simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hy
    have h1 := hK'_bound _ hy
    rw [heSplit_symm, Fin.cons_zero] at h1
    linarith
  have hg_zero : ∀ t, H < |t| → g t = 0 := by
    intro t ht; simp [g, hS_empty t ht]
  -- Positivity of volume (S t) for |t| < H
  have hS_pos : ∀ t, |t| < H → 0 < volume (S t) := by
    intro t ht
    have hpos_nonneg : ∀ s, 0 ≤ s → s < H → 0 < volume (S s) := by
      intro s hs0 hsH
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (symConvexBody_nhds_zero hK'body)
      let q : Vec (m + 1) := U p0
      have hqK' : q ∈ K' := ⟨p0, hp0K, rfl⟩
      have hq0 : q 0 = H := by
        change U p0 ⟨0, hn1⟩ = H
        rw [hU0, hp0_eq]
      let lam := s / H
      have hlam0 : 0 ≤ lam := div_nonneg hs0 hH_pos.le
      have hlam1 : lam < 1 := (div_lt_one hH_pos).mpr hsH
      have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
      let c : Vec m := lam • (eSplit q).2
      have hsub_ball : ball c ((1 - lam) * r) ⊆ S s := by
        intro y hy
        rw [mem_ball, dist_eq_norm] at hy
        let w : Vec (m + 1) := eSplit.symm (0, (1 - lam)⁻¹ • (y - c))
        have hw : w ∈ K' := by
          apply hball
          rw [mem_ball_zero_iff]
          rw [pi_norm_lt_iff hr]
          intro i
          refine Fin.cases ?_ ?_ i
          · simp [w, heSplit_symm, hr]
          · intro j
            simp only [w, heSplit_symm, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, norm_mul,
              Real.norm_of_nonneg (inv_nonneg.mpr h1lam.le)]
            have hj := (norm_le_pi_norm (y - c) j).trans_lt hy
            calc (1 - lam)⁻¹ * ‖(y - c) j‖ < (1 - lam)⁻¹ * ((1 - lam) * r) :=
                  mul_lt_mul_of_pos_left hj (inv_pos.mpr h1lam)
              _ = r := by field_simp [h1lam.ne']
        have hconv : lam • q + (1 - lam) • w ∈ K' :=
          hK'body.convex hqK' hw hlam0 h1lam.le (by ring)
        have heq : lam • q + (1 - lam) • w = eSplit.symm (s, y) := by
          rw [heSplit_symm]
          ext i
          refine Fin.cases ?_ ?_ i
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq0, Fin.cons_zero]
            have hw0 : w 0 = 0 := by dsimp only [w]; rw [heSplit_symm, Fin.cons_zero]
            rw [hw0, mul_zero, add_zero]
            dsimp only [lam]; field_simp [hH_pos.ne']
          · intro j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
            have hwj : w j.succ = (1 - lam)⁻¹ * (y j - lam * q j.succ) := by
              dsimp only [w, c]; rw [heSplit_symm, Fin.cons_succ]; rfl
            rw [hwj]
            have : (1 - lam) * ((1 - lam)⁻¹ * (y j - lam * q j.succ)) = y j - lam * q j.succ := by
              field_simp [h1lam.ne']
            linarith
        simpa [S, heq] using hconv
      exact lt_of_lt_of_le (isOpen_ball.measure_pos volume (nonempty_ball.mpr (mul_pos h1lam hr)))
        (measure_mono hsub_ball)
    by_cases ht0 : 0 ≤ t
    · exact hpos_nonneg t ht0 (by rwa [abs_of_nonneg ht0] at ht)
    · push Not at ht0
      have hpos_neg := hpos_nonneg (-t) (by linarith) (by rwa [abs_of_neg ht0] at ht)
      rw [hS_symm t, hvol_neg] at hpos_neg
      exact hpos_neg
  -- Fubini integrals for g on (0, H)
  have hfub : ∀ (F : ℝ → ℝ), Continuous F →
      (∫ x : Vec (m + 1), F (x 0) * unifDensity K' x) = ∫ t : ℝ, F t * g t := by
    intro F hF
    have h_int_K' : Integrable (fun x : Vec (m + 1) => F (x 0) * unifDensity K' x) volume := by
      have heq : (fun x : Vec (m + 1) => F (x 0) * unifDensity K' x) =
          K'.indicator (fun x => F (x 0) * (volume.real K')⁻¹) := by
        funext x; by_cases hx : x ∈ K' <;> simp [unifDensity, hx]
      rw [heq]
      exact ((hF.comp (continuous_apply 0)).mul continuous_const).continuousOn.integrableOn_compact
        hK'body.compact |>.integrable_indicator hK'meas
    have hcomp := hsplit_mp.symm.integral_comp eSplit.symm.measurableEmbedding
      (fun x : Vec (m + 1) => F (x 0) * unifDensity K' x)
    rw [← hcomp]
    have hint_prod : Integrable (fun p : ℝ × Vec m =>
        F ((eSplit.symm p) 0) * unifDensity K' (eSplit.symm p)) (volume.prod volume) :=
      (hsplit_mp.symm.integrable_comp_emb eSplit.symm.measurableEmbedding).mpr h_int_K'
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have heq_y : (fun y : Vec m => F ((eSplit.symm (t, y)) 0) * unifDensity K' (eSplit.symm (t, y))) =
        (S t).indicator (fun _ => F t * (volume.real K')⁻¹) := by
      funext y
      have h0 : (eSplit.symm (t, y)) 0 = t := by rw [heSplit_symm, Fin.cons_zero]
      rw [h0]
      by_cases hy : y ∈ S t
      · have hy' : eSplit.symm (t, y) ∈ K' := hy
        simp [unifDensity, indicator_of_mem hy, indicator_of_mem hy']
      · have hy' : eSplit.symm (t, y) ∉ K' := hy
        simp [unifDensity, indicator_of_notMem hy, indicator_of_notMem hy']
    rw [heq_y, integral_indicator_const _ (hS_compact t).isClosed.measurableSet, smul_eq_mul]
    simp only [g]; ring
  have hg_int_total : (∫ t : ℝ, g t) = 1 := by
    have h := hfub (fun _ => 1) continuous_const
    simp only [one_mul] at h
    rw [← h]
    have heq : unifDensity K' = K'.indicator (fun _ => (volume.real K')⁻¹) := rfl
    rw [heq, integral_indicator_const _ hK'meas, smul_eq_mul, mul_inv_cancel₀ hvol_pos.ne']
  have hg_int_sq_total : (∫ t : ℝ, t ^ 2 * g t) = 1 := by
    have h := hfub (fun t => t ^ 2) (continuous_pow 2)
    rw [← h]
    exact hmom2_K'
  -- Convert integrals over ℝ to integrals over Ioo 0 H using symmetry and support [-H, H]
  have hg_integrable : Integrable g volume := by
    have h_int_K' : Integrable (unifDensity K') volume :=
      (integrableOn_const hK'body.compact.measure_lt_top.ne).integrable_indicator hK'meas
    have hint_prod : Integrable (fun p : ℝ × Vec m => unifDensity K' (eSplit.symm p))
        (volume.prod volume) :=
      (hsplit_mp.symm.integrable_comp_emb eSplit.symm.measurableEmbedding).mpr h_int_K'
    have h1 := hint_prod.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have heq_y : (fun y : Vec m => unifDensity K' (eSplit.symm (t, y))) =
        (S t).indicator (fun _ => (volume.real K')⁻¹) := by
      funext y
      by_cases hy : y ∈ S t
      · have hy' : eSplit.symm (t, y) ∈ K' := hy
        simp [unifDensity, indicator_of_mem hy, indicator_of_mem hy']
      · have hy' : eSplit.symm (t, y) ∉ K' := hy
        simp [unifDensity, indicator_of_notMem hy, indicator_of_notMem hy']
    rw [heq_y, integral_indicator_const _ (hS_compact t).isClosed.measurableSet, smul_eq_mul]
    simp only [g, mul_comm]
  have hg_sq_integrable : Integrable (fun t : ℝ => t ^ 2 * g t) volume := by
    have hbdd : ∀ t : ℝ, ‖t ^ 2 * g t‖ ≤ H ^ 2 * g t := by
      intro t
      have hgnn : 0 ≤ g t := mul_nonneg (inv_nonneg.mpr hvol_pos.le) ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) hgnn)]
      by_cases ht : |t| ≤ H
      · exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs t, abs_nonneg t]) hgnn
      · push Not at ht
        rw [hg_zero t ht, mul_zero, mul_zero]
    exact (hg_integrable.const_mul (H ^ 2)).mono'
      ((continuous_pow 2).aestronglyMeasurable.mul hg_integrable.aestronglyMeasurable)
      (Filter.Eventually.of_forall hbdd)
  have hsym_Ioo : ∀ (f : ℝ → ℝ), Integrable f volume → (∀ t, f (-t) = f t) →
      (∀ t, H < |t| → f t = 0) → (∫ t in Ioo 0 H, f t) = (∫ t : ℝ, f t) / 2 := by
    intro f hf heven hsupp
    have hsplit_0 : (∫ t : ℝ, f t) = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t := by
      rw [← integral_add_compl measurableSet_Iic hf, compl_Iic]
    have hneg_eq : (∫ t in Iic (0 : ℝ), f t) = ∫ t in Ioi (0 : ℝ), f t := by
      have h1 := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
      rw [neg_zero] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => heven t
    have hIoi_eq : (∫ t in Ioi (0 : ℝ), f t) = ∫ t in Ioo 0 H, f t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hneH : ∀ᵐ t : ℝ ∂volume, t ≠ H := by
        rw [ae_iff]; simp
      filter_upwards [hneH] with t htH
      by_cases ht0 : 0 < t
      · by_cases htH' : t < H
        · simp [ht0, htH']
        · have hgt : H < |t| := by
            rw [abs_of_pos ht0]
            exact lt_of_le_of_ne (not_lt.mp htH') htH.symm
          simp [ht0, htH', hsupp t hgt]
      · simp [ht0]
    linarith
  have hg_Ioo : (∫ t in Ioo 0 H, g t) = 1 / 2 := by
    rw [hsym_Ioo g hg_integrable hg_even hg_zero, hg_int_total]
  have hg_sq_Ioo : (∫ t in Ioo 0 H, t ^ 2 * g t) = 1 / 2 := by
    rw [hsym_Ioo (fun t => t ^ 2 * g t) hg_sq_integrable
      (fun t => by simp [hg_even t])
      (fun t ht => by simp [hg_zero t ht]), hg_int_sq_total]
  -- Concavity of h(t) = g(t)^{1/m} on (-H, H) via Brunn-Minkowski
  let h : ℝ → ℝ := fun t => (g t) ^ ((1 : ℝ) / (m : ℝ))
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hh_concave : ConcaveOn ℝ (Ioo (-H) H) h := by
    refine ⟨convex_Ioo (-H) H, ?_⟩
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simp
    by_cases hb0 : b = 0
    · subst hb0; have ha1 : a = 1 := by linarith
      subst ha1; simp
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hS1_meas : MeasurableSet (S t₁) := (hS_compact t₁).isClosed.measurableSet
    have hS2_meas : MeasurableSet (S t₂) := (hS_compact t₂).isClosed.measurableSet
    have hS3_meas : MeasurableSet (S (a * t₁ + b * t₂)) :=
      (hS_compact (a * t₁ + b * t₂)).isClosed.measurableSet
    have hS1_pos : volume (S t₁) ≠ 0 := (hS_pos t₁ (abs_lt.mpr ht₁)).ne'
    have hS2_pos : volume (S t₂) ≠ 0 := (hS_pos t₂ (abs_lt.mpr ht₂)).ne'
    have hS1_fin : volume (S t₁) ≠ ∞ := (hS_compact t₁).measure_lt_top.ne
    have hS2_fin : volume (S t₂) ≠ ∞ := (hS_compact t₂).measure_lt_top.ne
    have hA_vol : volume (a • S t₁) = ENNReal.ofReal (a ^ m) * volume (S t₁) := by
      rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos ha_pos m)]
    have hB_vol : volume (b • S t₂) = ENNReal.ofReal (b ^ m) * volume (S t₂) := by
      rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hb_pos m)]
    have hsub : a • S t₁ + b • S t₂ ⊆ S (a * t₁ + b * t₂) := by
      rintro z ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
      have hconv := hK'body.convex hy₁ hy₂ ha hb hab
      have heq : a • eSplit.symm (t₁, y₁) + b • eSplit.symm (t₂, y₂) =
          eSplit.symm (a * t₁ + b * t₂, a • y₁ + b • y₂) := by
        rw [heSplit_symm, heSplit_symm, heSplit_symm]
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      simpa [S, heq] using hconv
    have hBM := PDE.BrunnMinkowskiProof.brunn_minkowski_subset hm0
      (hS1_meas.const_smul₀ a) (hS2_meas.const_smul₀ b)
      (by rw [hA_vol]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos ha_pos m)).ne' hS1_pos)
      (by rw [hB_vol]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hb_pos m)).ne' hS2_pos)
      (by rw [hA_vol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS1_fin)
      (by rw [hB_vol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS2_fin)
      hS3_meas hsub
    rw [hA_vol, hB_vol, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (pow_pos ha_pos m),
      ENNReal.ofReal_rpow_of_pos (pow_pos hb_pos m),
      one_div, Real.pow_rpow_inv_natCast ha_pos.le hm0.ne',
      Real.pow_rpow_inv_natCast hb_pos.le hm0.ne'] at hBM
    have htoReal : a * (volume.real (S t₁)) ^ ((1 : ℝ) / m) +
        b * (volume.real (S t₂)) ^ ((1 : ℝ) / m) ≤
        (volume.real (S (a * t₁ + b * t₂))) ^ ((1 : ℝ) / m) := by
      have hS3_fin : volume (S (a * t₁ + b * t₂)) ≠ ∞ :=
        (hS_compact (a * t₁ + b * t₂)).measure_lt_top.ne
      have hLHS_lt : ENNReal.ofReal a * volume (S t₁) ^ ((m : ℝ)⁻¹) +
          ENNReal.ofReal b * volume (S t₂) ^ ((m : ℝ)⁻¹) ≠ ∞ :=
        ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS1_fin),
           ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS2_fin)⟩
      have hRHS_lt : volume (S (a * t₁ + b * t₂)) ^ ((m : ℝ)⁻¹) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hS3_fin
      have htr := ENNReal.toReal_mono hRHS_lt hBM
      rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS1_fin))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS2_fin)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_pos.le,
        ENNReal.toReal_ofReal hb_pos.le, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ← ENNReal.toReal_rpow] at htr
      simpa only [one_div, measureReal_def] using htr
    have hscale : 0 ≤ ((volume.real K')⁻¹) ^ ((1 : ℝ) / m) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htoReal hscale
    rw [mul_add] at hmul
    simp only [h, g, Real.mul_rpow (inv_nonneg.mpr hvol_pos.le) measureReal_nonneg,
      smul_eq_mul]
    linarith
  have hh_even : ∀ t, h (-t) = h t := fun t => by simp [h, hg_even t]
  have hh_nonneg : ∀ t, 0 ≤ h t := fun t =>
    Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hvol_pos.le) ENNReal.toReal_nonneg) _
  have hh_pow : ∀ t, (h t) ^ m = g t := fun t => by
    have hgnn : 0 ≤ g t := mul_nonneg (inv_nonneg.mpr hvol_pos.le) ENNReal.toReal_nonneg
    dsimp [h]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hgnn hm0.ne'
  -- Part A: √3 ≤ H (using that g is antitone on [0, H))
  have hg_anti : AntitoneOn g (Ico 0 H) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hh_le : h t₂ ≤ h t₁ := by
      by_cases ht2 : t₂ = 0
      · have : t₁ = 0 := le_antisymm (ht2 ▸ hle) ht₁.1
        rw [this, ht2]
      · have ht2_pos : 0 < t₂ := lt_of_le_of_ne ht₂.1 (Ne.symm ht2)
        let a := (t₂ + t₁) / (2 * t₂)
        let b := (t₂ - t₁) / (2 * t₂)
        have ha : 0 ≤ a := div_nonneg (by linarith [ht₁.1]) (by positivity)
        have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
        have hab : a + b = 1 := by dsimp [a, b]; field_simp [ht2_pos.ne']; ring
        have hcomb : a * t₂ + b * (-t₂) = t₁ := by dsimp [a, b]; field_simp [ht2_pos.ne']; ring
        have hconc := hh_concave.2 (x := t₂) (y := -t₂)
          ⟨by linarith [ht₂.1, hH_pos], ht₂.2⟩
          ⟨by linarith [ht₂.2], by linarith [ht₂.1, hH_pos]⟩ ha hb hab
        simp only [smul_eq_mul, hh_even t₂] at hconc
        rw [hcomb] at hconc
        linarith [show a * h t₂ + b * h t₂ = h t₂ by rw [← add_mul, hab, one_mul]]
    rw [← hh_pow t₁, ← hh_pow t₂]
    exact pow_le_pow_left₀ (hh_nonneg t₂) hh_le m
  have hsqrt3 : Real.sqrt 3 ≤ H := by
    classical
    let Aset : Set ℝ := {t ∈ Ioo 0 H | 1 / (2 * H) ≤ g t}
    let t₀ : ℝ := if Aset.Nonempty then sSup Aset else 0
    have hA_bdd : BddAbove Aset := ⟨H, fun t ht => ht.1.2.le⟩
    have ht₀_ge : 0 ≤ t₀ := by
      by_cases hne : Aset.Nonempty
      · have ht₀_eq : t₀ = sSup Aset := by simp [t₀, hne]
        rw [ht₀_eq]
        obtain ⟨s, hs⟩ := hne
        exact le_trans hs.1.1.le (le_csSup hA_bdd hs)
      · have ht₀_eq : t₀ = 0 := by simp [t₀, hne]
        rw [ht₀_eq]
    have hpt : ∀ t ∈ Ioo 0 H, (t ^ 2 - t₀ ^ 2) * (g t - 1 / (2 * H)) ≤ 0 := by
      intro t ht
      rcases lt_trichotomy t t₀ with hlt | rfl | hgt
      · have hne : Aset.Nonempty := by
          by_contra hne
          have : t₀ = 0 := by simp [t₀, hne]
          linarith [ht.1]
        have ht₀_eq : t₀ = sSup Aset := by simp [t₀, hne]
        rw [ht₀_eq] at hlt
        obtain ⟨s, hsA, hts⟩ := (lt_csSup_iff hA_bdd hne).mp hlt
        have hgt_ge : 1 / (2 * H) ≤ g t :=
          le_trans hsA.2 (hg_anti ⟨ht.1.le, ht.2⟩ ⟨hsA.1.1.le, hsA.1.2⟩ hts.le)
        have hsq_le : t ^ 2 - t₀ ^ 2 ≤ 0 := by nlinarith [ht.1, ht₀_ge]
        exact mul_nonpos_of_nonpos_of_nonneg hsq_le (sub_nonneg.mpr hgt_ge)
      · simp
      · have hnot : t ∉ Aset := by
          intro htA
          have hne : Aset.Nonempty := ⟨t, htA⟩
          have ht₀_eq : t₀ = sSup Aset := by simp [t₀, hne]
          have hle := le_csSup hA_bdd htA
          linarith
        have hlt_g : g t < 1 / (2 * H) := by
          by_contra hge; push Not at hge
          exact hnot ⟨ht, hge⟩
        have hsq_ge : 0 ≤ t ^ 2 - t₀ ^ 2 := by nlinarith [ht.1, ht₀_ge]
        exact mul_nonpos_of_nonneg_of_nonpos hsq_ge (sub_nonpos.mpr hlt_g.le)
    have hle0 : (∫ t in Ioo 0 H, (t ^ 2 - t₀ ^ 2) * (g t - 1 / (2 * H))) ≤ 0 := by
      have hnn : (∫ t in Ioo 0 H, -((t ^ 2 - t₀ ^ 2) * (g t - 1 / (2 * H)))) ≥ 0 :=
        setIntegral_nonneg measurableSet_Ioo fun t ht => neg_nonneg.mpr (hpt t ht)
      rw [integral_neg] at hnn
      linarith
    have hcalc : (∫ t in Ioo 0 H, (t ^ 2 - t₀ ^ 2) * (g t - 1 / (2 * H))) = 1 / 2 - H ^ 2 / 6 := by
      have heq : (fun t : ℝ => (t ^ 2 - t₀ ^ 2) * (g t - 1 / (2 * H))) =
          fun t => (t ^ 2 * g t - t ^ 2 * (1 / (2 * H))) -
            (t₀ ^ 2 * g t - t₀ ^ 2 * (1 / (2 * H))) := by
        funext t; ring
      rw [heq]
      have h1 : IntegrableOn (fun t : ℝ => t ^ 2 * g t) (Ioo 0 H) volume := hg_sq_integrable.integrableOn
      have h2 : IntegrableOn (fun t : ℝ => t ^ 2 * (1 / (2 * H))) (Ioo 0 H) volume :=
        ((continuous_pow 2).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h3 : IntegrableOn (fun t : ℝ => t₀ ^ 2 * g t) (Ioo 0 H) volume :=
        (hg_integrable.const_mul (t₀ ^ 2)).integrableOn
      have h4 : IntegrableOn (fun _ : ℝ => t₀ ^ 2 * (1 / (2 * H))) (Ioo 0 H) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hsub12 : IntegrableOn (fun t : ℝ => t ^ 2 * g t - t ^ 2 * (1 / (2 * H))) (Ioo 0 H) volume :=
        h1.sub h2
      have hsub34 : IntegrableOn (fun t : ℝ => t₀ ^ 2 * g t - t₀ ^ 2 * (1 / (2 * H))) (Ioo 0 H) volume :=
        h3.sub h4
      rw [integral_sub hsub12 hsub34, integral_sub h1 h2, integral_sub h3 h4,
        hg_sq_Ioo, integral_mul_const, integral_const_mul, hg_Ioo,
        setIntegral_const, Real.volume_real_Ioo_of_le hH_pos.le, sub_zero, smul_eq_mul]
      have hpow2 : (∫ t in Ioo 0 H, t ^ 2) = H ^ 3 / 3 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_Ioc_pow hH_pos.le 2]
        norm_num
      rw [hpow2]
      field_simp [hH_pos.ne']
      ring
    rw [hcalc] at hle0
    have hH2 : 3 ≤ H ^ 2 := by linarith
    exact Real.sqrt_le_iff.mpr ⟨hH_pos.le, hH2⟩
  -- Part B: H ≤ HConst (m + 1) (using cone comparison)
  have hH_le_HConst : H ≤ HConst (m + 1) := by
    classical
    let c : ℝ := (((m + 1 : ℕ) : ℝ) / (2 * H)) ^ ((1 : ℝ) / (m : ℝ))
    let h_cone : ℝ → ℝ := fun t => c * (1 - t / H)
    let g_cone : ℝ → ℝ := fun t => (((m + 1 : ℕ) : ℝ) / (2 * H)) * (1 - t / H) ^ m
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hc_pow : c ^ m = ((m + 1 : ℕ) : ℝ) / (2 * H) := by
      dsimp [c]; rw [one_div]; exact Real.rpow_inv_natCast_pow (by positivity) hm0.ne'
    have hg_cone_eq : ∀ t, (h_cone t) ^ m = g_cone t := fun t => by
      dsimp [h_cone, g_cone]; rw [mul_pow, hc_pow]
    -- Integral identities for (1 - t/H)^m on (0, H)
    have hint_cone_0 : (∫ t in Ioo 0 H, (1 - t / H) ^ m) = H / ((m + 1 : ℕ) : ℝ) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hH_pos.le]
      have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => (u / H) ^ m) H (a := (0 : ℝ)) (b := H)
      have heq : (fun x : ℝ => (1 - x / H) ^ m) = fun x => ((H - x) / H) ^ m := by
        funext x; congr 1; field_simp [hH_pos.ne']
      rw [heq, hsub, sub_self, sub_zero]
      simp_rw [div_pow]
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero]
      have hcast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hHm : H ^ m ≠ 0 := pow_ne_zero m hH_pos.ne'
      rw [hcast, pow_succ]
      field_simp [hH_pos.ne', hHm, show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    have hint_cone_2 : (∫ t in Ioo 0 H, t ^ 2 * (1 - t / H) ^ m) =
        2 * H ^ 3 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hH_pos.le]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (H - u) ^ 2 * (u / H) ^ m) H (a := (0 : ℝ)) (b := H)
      have heq : (fun x : ℝ => x ^ 2 * (1 - x / H) ^ m) =
          fun x => (H - (H - x)) ^ 2 * ((H - x) / H) ^ m := by
        funext x
        rw [sub_sub_cancel]
        congr 2
        field_simp [hH_pos.ne']
      rw [heq, hsub, sub_self, sub_zero]
      have hexp : (fun u : ℝ => (H - u) ^ 2 * (u / H) ^ m) =
          fun u => (H ^ 2 / H ^ m) * u ^ m - (2 * H / H ^ m) * u ^ (m + 1) +
            (1 / H ^ m) * u ^ (m + 2) := by
        funext u
        rw [div_pow, pow_succ, pow_succ]
        ring
      have hi0 : IntervalIntegrable (fun u : ℝ => (H ^ 2 / H ^ m) * u ^ m) volume 0 H :=
        ((continuous_pow m).intervalIntegrable 0 H).const_mul _
      have hi1 : IntervalIntegrable (fun u : ℝ => (2 * H / H ^ m) * u ^ (m + 1)) volume 0 H :=
        ((continuous_pow (m + 1)).intervalIntegrable 0 H).const_mul _
      have hi2 : IntervalIntegrable (fun u : ℝ => (1 / H ^ m) * u ^ (m + 2)) volume 0 H :=
        ((continuous_pow (m + 2)).intervalIntegrable 0 H).const_mul _
      rw [hexp, intervalIntegral.integral_add (hi0.sub hi1) hi2,
        intervalIntegral.integral_sub hi0 hi1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
      simp only [zero_pow (by omega : m + 1 ≠ 0), zero_pow (by omega : m + 1 + 1 ≠ 0),
        zero_pow (by omega : m + 2 + 1 ≠ 0), sub_zero]
      have hH_pow_ne : H ^ m ≠ 0 := pow_ne_zero m hH_pos.ne'
      push_cast
      have hp1 : H ^ (m + 1) = H ^ m * H := pow_succ H m
      have hp2 : H ^ (m + 1 + 1) = H ^ m * H ^ 2 := by rw [pow_succ, pow_succ]; ring
      have hp3 : H ^ (m + 2 + 1) = H ^ m * H ^ 3 := by rw [pow_succ, pow_succ, pow_succ]; ring
      rw [hp1, hp2, hp3]
      field_simp [hH_pow_ne, show ((m : ℝ) + 1) ≠ 0 by positivity,
        show ((m : ℝ) + 2) ≠ 0 by positivity, show ((m : ℝ) + 3) ≠ 0 by positivity]
      ring
    -- Show h(0) ≤ c
    have hh0_le : h 0 ≤ c := by
      have hpt : ∀ t ∈ Ioo 0 H, g 0 * (1 - t / H) ^ m ≤ g t := by
        intro t ht
        have hh_lb : h 0 * (1 - t / H) ≤ h t := by
          by_contra hlt
          push Not at hlt
          have hlim : Tendsto (fun s : ℝ => h 0 * (1 - t / s)) (𝓝[<] H) (𝓝 (h 0 * (1 - t / H))) := by
            have hc1 : ContinuousAt (fun s : ℝ => h 0 * (1 - t / s)) H := by
              fun_prop (disch := exact hH_pos.ne')
            exact hc1.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ s in 𝓝[<] H, h t < h 0 * (1 - t / s) :=
            hlim.eventually (Ioi_mem_nhds hlt)
          have hev_t : ∀ᶠ s in 𝓝[<] H, t < s ∧ s < H :=
            (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht.2)).and
              self_mem_nhdsWithin
          obtain ⟨s, hs_gt, hs_t, hs_H⟩ := (hev.and hev_t).exists
          have hs_pos : 0 < s := lt_trans ht.1 hs_t
          have ha : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs_pos).mpr hs_t.le)
          have hb : 0 ≤ t / s := div_nonneg ht.1.le hs_pos.le
          have hab : (1 - t / s) + t / s = 1 := by ring
          have hcomb : (1 - t / s) * 0 + (t / s) * s = t := by field_simp [hs_pos.ne']; ring
          have hconc := hh_concave.2 (x := 0) (y := s) ⟨by linarith, hH_pos⟩ ⟨by linarith, hs_H⟩ ha hb hab
          simp only [smul_eq_mul] at hconc
          rw [hcomb] at hconc
          have hpos_term : 0 ≤ (t / s) * h s := mul_nonneg hb (hh_nonneg s)
          linarith
        rw [← hh_pow 0, ← hh_pow t, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (hh_nonneg 0) (sub_nonneg.mpr ((div_le_one hH_pos).mpr ht.2.le)))
          hh_lb m
      have hint_lhs : IntegrableOn (fun t : ℝ => g 0 * (1 - t / H) ^ m) (Ioo 0 H) volume :=
        (continuous_const.mul ((continuous_const.sub (continuous_id.div_const H)).pow m)).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hle := setIntegral_mono_on hint_lhs hg_integrable.integrableOn measurableSet_Ioo hpt
      rw [integral_const_mul, hint_cone_0, hg_Ioo] at hle
      have hg0_le : g 0 ≤ ((m + 1 : ℕ) : ℝ) / (2 * H) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : g 0 * (H / ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ)) ≤
            (1 / 2) * (2 * ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        have h2 : g 0 * (H / ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ)) = g 0 * (2 * H) := by
          field_simp [show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        linarith
      rw [← hh_pow 0, ← hc_pow] at hg0_le
      exact le_of_pow_le_pow_left₀ hm0.ne' hc_pos.le hg0_le
    -- Single crossing of ψ = h - h_cone on (0, H)
    let ψ : ℝ → ℝ := fun t => h t - h_cone t
    have hψ_conc : ConcaveOn ℝ (Ico 0 H) ψ := by
      refine ⟨convex_Ico 0 H, fun x hx y hy a b ha hb hab => ?_⟩
      have h1 := hh_concave.2 (x := x) (y := y) ⟨by linarith [hx.1, hH_pos], hx.2⟩
        ⟨by linarith [hy.1, hH_pos], hy.2⟩ ha hb hab
      simp only [ψ, h_cone, smul_eq_mul] at h1 ⊢
      have hlin : c * (1 - (a * x + b * y) / H) =
          a * (c * (1 - x / H)) + b * (c * (1 - y / H)) := by
        have hmul : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        have hdiv : (a * x + b * y) / H = a * (x / H) + b * (y / H) := by ring
        rw [hdiv]
        linarith [show c * (1 - (a * (x / H) + b * (y / H))) =
          c - c * a * (x / H) - c * b * (y / H) by ring,
          show a * (c * (1 - x / H)) + b * (c * (1 - y / H)) =
          (a * c + b * c) - c * a * (x / H) - c * b * (y / H) by ring]
      linarith
    let Tset : Set ℝ := {t ∈ Ioo 0 H | 0 < ψ t}
    let t₁ : ℝ := if Tset.Nonempty then sInf Tset else H
    have hT_bdd : BddBelow Tset := ⟨0, fun t ht => ht.1.1.le⟩
    have ht₁_ge : 0 ≤ t₁ := by
      by_cases hne : Tset.Nonempty
      · have ht₁_eq : t₁ = sInf Tset := by simp [t₁, hne]
        rw [ht₁_eq]
        exact le_csInf hne fun s hs => hs.1.1.le
      · have ht₁_eq : t₁ = H := by simp [t₁, hne]
        rw [ht₁_eq]
        exact hH_pos.le
    have hpt : ∀ t ∈ Ioo 0 H, 0 ≤ (t ^ 2 - t₁ ^ 2) * (g t - g_cone t) := by
      intro t ht
      rcases lt_trichotomy t t₁ with hlt | rfl | hgt
      · have hnot : t ∉ Tset := by
          intro htT
          have hne : Tset.Nonempty := ⟨t, htT⟩
          have ht₁_eq : t₁ = sInf Tset := by simp [t₁, hne]
          have hle := csInf_le hT_bdd htT
          linarith
        have hψ_le : ψ t ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hnot ⟨ht, hpos⟩
        have hh_le : h t ≤ h_cone t := sub_nonpos.mp hψ_le
        have hg_le : g t ≤ g_cone t := by
          rw [← hh_pow t, ← hg_cone_eq t]
          exact pow_le_pow_left₀ (hh_nonneg t) hh_le m
        have hsq_le : t ^ 2 - t₁ ^ 2 ≤ 0 := by nlinarith [ht.1, ht₁_ge]
        exact mul_nonneg_of_nonpos_of_nonpos hsq_le (sub_nonpos.mpr hg_le)
      · simp
      · have hne : Tset.Nonempty := by
          by_contra hne
          have : t₁ = H := by simp [t₁, hne]
          linarith [ht.2]
        have ht₁_eq : t₁ = sInf Tset := by simp [t₁, hne]
        rw [ht₁_eq] at hgt
        obtain ⟨s, hsT, hst⟩ := (csInf_lt_iff hT_bdd hne).mp hgt
        have hψ_ge : 0 ≤ ψ t := by
          by_contra hneg; push Not at hneg
          have hlim : Tendsto (fun u : ℝ => ((u - t) / (u - s)) * ψ s -
              ((t - s) / (u - s)) * (c * (1 - u / H))) (𝓝[<] H)
              (𝓝 (((H - t) / (H - s)) * ψ s - ((t - s) / (H - s)) * (c * (1 - H / H)))) := by
            have hHs : H - s ≠ 0 := by linarith [hsT.1.2]
            have hc1 : ContinuousAt (fun u : ℝ => ((u - t) / (u - s)) * ψ s -
                ((t - s) / (u - s)) * (c * (1 - u / H))) H := by
              fun_prop (disch := assumption)
            exact hc1.tendsto.mono_left nhdsWithin_le_nhds
          have hlim_pos : 0 < ((H - t) / (H - s)) * ψ s -
              ((t - s) / (H - s)) * (c * (1 - H / H)) := by
            rw [div_self hH_pos.ne', sub_self, mul_zero, mul_zero, sub_zero]
            exact mul_pos (div_pos (by linarith [ht.2]) (by linarith [hsT.1.2])) hsT.2
          have hev1 : ∀ᶠ u in 𝓝[<] H, 0 < ((u - t) / (u - s)) * ψ s -
              ((t - s) / (u - s)) * (c * (1 - u / H)) :=
            hlim.eventually (Ioi_mem_nhds hlim_pos)
          have hev2 : ∀ᶠ u in 𝓝[<] H, t < u ∧ u < H :=
            (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht.2)).and
              self_mem_nhdsWithin
          obtain ⟨u, hu_pos, hut, huH⟩ := (hev1.and hev2).exists
          have hus : 0 < u - s := by linarith
          let a := (u - t) / (u - s)
          let b := (t - s) / (u - s)
          have ha : 0 ≤ a := div_nonneg (by linarith) hus.le
          have hb : 0 ≤ b := div_nonneg (by linarith) hus.le
          have hab : a + b = 1 := by dsimp [a, b]; field_simp [hus.ne']; ring
          have hcomb : a * s + b * u = t := by dsimp [a, b]; field_simp [hus.ne']; ring
          have hconc := hψ_conc.2 (x := s) (y := u) ⟨hsT.1.1.le, hsT.1.2⟩ ⟨by linarith [ht.1], huH⟩ ha hb hab
          simp only [smul_eq_mul] at hconc
          rw [hcomb] at hconc
          have hψu : -h_cone u ≤ ψ u := by dsimp [ψ]; linarith [hh_nonneg u]
          have hbound : a * ψ s + b * (-h_cone u) ≤ a * ψ s + b * ψ u := by
            linarith [mul_le_mul_of_nonneg_left hψu hb]
          have : a * ψ s + b * (-h_cone u) =
              ((u - t) / (u - s)) * ψ s - ((t - s) / (u - s)) * (c * (1 - u / H)) := by
            dsimp [a, b, h_cone]; ring
          linarith
        have hh_ge : h_cone t ≤ h t := sub_nonneg.mp hψ_ge
        have hg_ge : g_cone t ≤ g t := by
          rw [← hh_pow t, ← hg_cone_eq t]
          exact pow_le_pow_left₀ (mul_nonneg hc_pos.le (sub_nonneg.mpr ((div_le_one hH_pos).mpr ht.2.le)))
            hh_ge m
        have hsq_ge : 0 ≤ t ^ 2 - t₁ ^ 2 := by nlinarith [ht.1, ht₁_ge]
        exact mul_nonneg hsq_ge (sub_nonneg.mpr hg_ge)
    have hge0 : 0 ≤ ∫ t in Ioo 0 H, (t ^ 2 - t₁ ^ 2) * (g t - g_cone t) :=
      setIntegral_nonneg measurableSet_Ioo hpt
    have hcalc : (∫ t in Ioo 0 H, (t ^ 2 - t₁ ^ 2) * (g t - g_cone t)) =
        1 / 2 - H ^ 2 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
      have heq : (fun t : ℝ => (t ^ 2 - t₁ ^ 2) * (g t - g_cone t)) =
          fun t => (t ^ 2 * g t - t ^ 2 * g_cone t) - (t₁ ^ 2 * g t - t₁ ^ 2 * g_cone t) := by
        funext t; ring
      rw [heq]
      have hg_cone_cont : Continuous g_cone :=
        continuous_const.mul ((continuous_const.sub (continuous_id.div_const H)).pow m)
      have h1 : IntegrableOn (fun t : ℝ => t ^ 2 * g t) (Ioo 0 H) volume := hg_sq_integrable.integrableOn
      have h2 : IntegrableOn (fun t : ℝ => t ^ 2 * g_cone t) (Ioo 0 H) volume :=
        ((continuous_pow 2).mul hg_cone_cont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h3 : IntegrableOn (fun t : ℝ => t₁ ^ 2 * g t) (Ioo 0 H) volume :=
        (hg_integrable.const_mul (t₁ ^ 2)).integrableOn
      have h4 : IntegrableOn (fun t : ℝ => t₁ ^ 2 * g_cone t) (Ioo 0 H) volume :=
        (continuous_const.mul hg_cone_cont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hsub12 : IntegrableOn (fun t : ℝ => t ^ 2 * g t - t ^ 2 * g_cone t) (Ioo 0 H) volume :=
        h1.sub h2
      have hsub34 : IntegrableOn (fun t : ℝ => t₁ ^ 2 * g t - t₁ ^ 2 * g_cone t) (Ioo 0 H) volume :=
        h3.sub h4
      rw [integral_sub hsub12 hsub34, integral_sub h1 h2, integral_sub h3 h4,
        hg_sq_Ioo, integral_const_mul, hg_Ioo]
      have hgc_0 : (∫ t in Ioo 0 H, g_cone t) = 1 / 2 := by
        dsimp [g_cone]
        rw [integral_const_mul, hint_cone_0]
        field_simp [hH_pos.ne', show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      have hgc_2 : (∫ t in Ioo 0 H, t ^ 2 * g_cone t) =
          H ^ 2 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
        have heq2 : (fun t : ℝ => t ^ 2 * g_cone t) =
            fun t => (((m + 1 : ℕ) : ℝ) / (2 * H)) * (t ^ 2 * (1 - t / H) ^ m) := by
          funext t; dsimp [g_cone]; ring
        rw [heq2, integral_const_mul, hint_cone_2]
        field_simp [hH_pos.ne', show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          show ((m + 2 : ℕ) : ℝ) ≠ 0 by positivity, show ((m + 3 : ℕ) : ℝ) ≠ 0 by positivity]
      rw [integral_const_mul, hgc_0, hgc_2]
      ring
    rw [hcalc] at hge0
    have hH2 : H ^ 2 ≤ (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) / 2 := by
      have hden_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) := by positivity
      have h1 : H ^ 2 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) ≤ 1 / 2 := by linarith
      rw [div_le_iff₀ hden_pos] at h1
      linarith
    unfold HConst
    rw [Real.le_sqrt hH_pos.le (by positivity)]
    push_cast at hH2 ⊢
    linarith
  exact ⟨hsqrt3, hH_le_HConst⟩

theorem scaledGauge_bounds {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    aConst n ≤ scaledGauge K θ ∧
    scaledGauge K θ ≤ aConst n * (HConst n / Real.sqrt 3) := by
  have hKbody := hK.body
  have hX_pos : 0 < scaledGauge K θ := scaledGauge_pos hKbody θ
  have hsq_n2 : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have haH : aConst n * HConst n = Real.sqrt ((n : ℝ) + 2) := by
    unfold aConst HConst
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  set R := Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ
  have hR_pos : 0 < R := div_pos hsq_n2 hX_pos
  let p : Vec n := R • θ.1.ofLp
  have hp_gauge : gauge K p = 1 := by
    simp only [p, gauge_smul_of_nonneg hR_pos.le, R]
    unfold scaledGauge
    have hg_pos : 0 < gauge K θ.1.ofLp := by
      have : 0 < Real.sqrt ((n : ℝ) + 2) * gauge K θ.1.ofLp := hX_pos
      exact pos_of_mul_pos_right this hsq_n2.le
    field_simp [hsq_n2.ne', hg_pos.ne']
    rw [smul_eq_mul, one_div, inv_mul_cancel₀ hg_pos.ne']
  have hp_mem : p ∈ K := (symConvexBody_mem_iff_gauge_le_one hKbody p).mpr hp_gauge.le
  let hθ_unit : UnitSphere n := ⟨θ.1.ofLp, sqNormVec_sphere θ⟩
  -- Lower bound: aConst n ≤ scaledGauge K θ ↔ R ≤ HConst n
  have hR_le : R ≤ HConst n := by
    have h1 : R = innerVec hθ_unit.1 p := by
      simp only [p, hθ_unit, innerVec_smul_right]
      have hsq : innerVec θ.1.ofLp θ.1.ofLp = 1 := sqNormVec_sphere θ
      rw [hsq, mul_one]
    have h2 : innerVec hθ_unit.1 p ≤ supportFn K hθ_unit.1 :=
      (supportFn_props hKbody hθ_unit).2.1 p hp_mem
    have h3 : supportFn K hθ_unit.1 ≤ HConst n :=
      (supportFn_isotropic_bounds hn hK hθ_unit).2
    linarith
  -- Upper bound: scaledGauge K θ ≤ √(n+2)/√3 ↔ √3 ≤ R (via Hahn-Banach at p ∈ ∂K)
  have hsqrt3_le_R : Real.sqrt 3 ≤ R := by
    have hp_not_int : p ∉ interior K := by
      rw [← gauge_lt_one_iff_mem_interior hKbody.convex (symConvexBody_nhds_zero hKbody)]
      linarith
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hKbody.convex.interior isOpen_interior hp_not_int
    let w : Vec n := fun i => -(f (Pi.single i (1 : ℝ)))
    have hfw : ∀ x : Vec n, innerVec w x = -(f x) := by
      intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, ← Finset.sum_neg_distrib, innerVec, w]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h0_lt_p : 0 < innerVec w p := by
      have h0 := hf 0 (symConvexBody_zero_mem_interior hKbody)
      rw [map_zero] at h0
      rw [hfw p]
      linarith
    have hw_ne : w ≠ 0 := by
      intro hw0; rw [hw0] at h0_lt_p; simp [innerVec] at h0_lt_p
    have hnw_pos : 0 < normVec w := by
      rw [show normVec w = ‖WithLp.toLp 2 w‖ by rw [← normVec_eq_norm, WithLp.ofLp_toLp]]
      rw [norm_pos_iff]
      intro h; apply hw_ne; exact congrArg WithLp.ofLp h
    let v : Vec n := (normVec w)⁻¹ • w
    have hv_unit : innerVec v v = 1 := by
      simp only [v, innerVec_smul_left, innerVec_smul_right]
      have hsq : innerVec w w = (normVec w) ^ 2 := by
        rw [normVec, Real.sq_sqrt (by unfold sqNormVec innerVec; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))]
        rfl
      rw [hsq]
      field_simp [hnw_pos.ne']
    let vu : UnitSphere n := ⟨v, hv_unit⟩
    have hv_le : ∀ x ∈ K, innerVec vu.1 x ≤ innerVec vu.1 p := by
      intro x hx
      have h_int_lt : ∀ y ∈ interior K, innerVec w y < innerVec w p := by
        intro y hy
        rw [hfw y, hfw p]
        linarith [hf y hy]
      have hwx : innerVec w x ≤ innerVec w p := by
        by_contra hgt; push Not at hgt
        have ht_mem : ∀ t : ℝ, 0 < t → t < 1 → t • x ∈ interior K := by
          intro t ht0 ht1
          have h1 := hKbody.convex.add_smul_sub_mem_interior hx (symConvexBody_zero_mem_interior hKbody)
            ⟨sub_pos.mpr ht1, sub_le_self 1 ht0.le⟩
          have heq : x + (1 - t) • ((0 : Vec n) - x) = t • x := by
            rw [zero_sub, smul_neg, sub_smul, one_smul]; abel
          rwa [heq] at h1
        have hlim : Tendsto (fun t : ℝ => t * innerVec w x) (𝓝[<] (1 : ℝ)) (𝓝 (1 * innerVec w x)) :=
          (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [one_mul] at hlim
        have hev1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), innerVec w p < t * innerVec w x :=
          hlim.eventually (Ioi_mem_nhds hgt)
        have hev2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t ∧ t < 1 :=
          (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)).and self_mem_nhdsWithin
        obtain ⟨t, ht_gt, ht0, ht1⟩ := (hev1.and hev2).exists
        have hlt := h_int_lt (t • x) (ht_mem t ht0 ht1)
        rw [innerVec_smul_right] at hlt
        linarith
      simp only [vu, v, innerVec_smul_left]
      exact mul_le_mul_of_nonneg_left hwx (inv_nonneg.mpr hnw_pos.le)
    have hsup_le : supportFn K vu.1 ≤ innerVec vu.1 p := by
      obtain ⟨q, hqK, hq_eq⟩ := (supportFn_props hKbody vu).2.2
      rw [← hq_eq]
      exact hv_le q hqK
    have hp_le_R : innerVec vu.1 p ≤ R := by
      calc innerVec vu.1 p ≤ |innerVec vu.1 p| := le_abs_self _
        _ ≤ normVec vu.1 * normVec p := abs_innerVec_le_normVec_mul vu.1 p
        _ = 1 * R := by
            have h1 : normVec vu.1 = 1 := by rw [normVec, sqNormVec, vu.2, Real.sqrt_one]
            have h2 : normVec p = R := by
              rw [normVec, sqNormVec]
              simp only [p, innerVec_smul_left, innerVec_smul_right]
              have hsq : innerVec θ.1.ofLp θ.1.ofLp = 1 := sqNormVec_sphere θ
              rw [hsq, mul_one, ← sq, Real.sqrt_sq hR_pos.le]
            rw [h1, h2]
        _ = R := one_mul R
    exact le_trans (supportFn_isotropic_bounds hn hK vu).1 (le_trans hsup_le hp_le_R)
  constructor
  · have h1 : Real.sqrt ((n : ℝ) + 2) ≤ HConst n * scaledGauge K θ := by
      rwa [div_le_iff₀ hX_pos] at hR_le
    rw [← haH] at h1
    have hH_pos : 0 < HConst n := by unfold HConst; exact Real.sqrt_pos.mpr (by positivity)
    exact le_of_mul_le_mul_right (by linarith) hH_pos
  · have h1 : Real.sqrt 3 * scaledGauge K θ ≤ Real.sqrt ((n : ℝ) + 2) := by
      rwa [le_div_iff₀ hX_pos] at hsqrt3_le_R
    rw [← haH] at h1
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [mul_div_assoc', le_div_iff₀ hsq3]
    linarith

theorem scaledGauge_integrable {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K) :
    Integrable (scaledGauge K) (sphereProb n) ∧
    Integrable (fun θ => (scaledGauge K θ) ^ (-(n : ℝ))) (sphereProb n) ∧
    Integrable (fun θ => (scaledGauge K θ) ^ (-((n : ℝ) + 2))) (sphereProb n) := by
  have : IsProbabilityMeasure (sphereProb n) := isProbabilityMeasure_sphereProb (by omega)
  have hcont := scaledGauge_continuous hK.body
  have hpow : ∀ p : ℝ, Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (scaledGauge K θ) ^ p) := fun p =>
    hcont.rpow_const fun θ => Or.inl (scaledGauge_pos hK.body θ).ne'
  exact ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (hpow (-(n : ℝ))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (hpow (-((n : ℝ) + 2))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

theorem jensen_Q_meanGauge {n : ℕ} (hn : 3 ≤ n) {K : Set (Vec n)} (hK : IsIsotropicBody K) :
    (meanGauge K) ^ (-(n : ℝ)) ≤ QVal K := by
  have : IsProbabilityMeasure (sphereProb n) := isProbabilityMeasure_sphereProb (by omega)
  have ha_pos : 0 < aConst n := by unfold aConst; exact Real.sqrt_pos.mpr (by positivity)
  have hconv : ConvexOn ℝ (Set.Ici (aConst n)) (fun t : ℝ => t ^ (-(n : ℝ))) := by
    refine convexOn_of_deriv2_nonneg (convex_Ici (aConst n)) ?_ ?_ ?_ ?_
    · exact continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht).ne'
    · intro t ht
      rw [interior_Ici] at ht
      exact (Real.differentiableAt_rpow_const_of_ne _ (lt_trans ha_pos ht).ne').differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hderiv_eq : EqOn (deriv (fun s : ℝ => s ^ (-(n : ℝ))))
          (fun s : ℝ => -(n : ℝ) * s ^ (-(n : ℝ) - 1)) (Ioi (aConst n)) := by
        intro s hs
        exact (Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos hs).ne')).deriv
      have hdiff : DifferentiableAt ℝ (fun s : ℝ => -(n : ℝ) * s ^ (-(n : ℝ) - 1)) t :=
        (Real.differentiableAt_rpow_const_of_ne _ (lt_trans ha_pos ht).ne').const_mul _
      exact (hdiff.congr_of_eventuallyEq (hderiv_eq.eventuallyEq_of_mem (Ioi_mem_nhds ht))).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans ha_pos ht
      have hderiv_eq : EqOn (deriv (fun s : ℝ => s ^ (-(n : ℝ))))
          (fun s : ℝ => -(n : ℝ) * s ^ (-(n : ℝ) - 1)) (Ioi (aConst n)) := by
        intro s hs
        exact (Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos hs).ne')).deriv
      have hd2 : HasDerivAt (fun s : ℝ => -(n : ℝ) * s ^ (-(n : ℝ) - 1))
          (-(n : ℝ) * ((-(n : ℝ) - 1) * t ^ (-(n : ℝ) - 1 - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul _
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [(hd2.congr_of_eventuallyEq (hderiv_eq.eventuallyEq_of_mem (Ioi_mem_nhds ht))).deriv]
      have h1 : -(n : ℝ) * (-(n : ℝ) - 1) = (n : ℝ) * ((n : ℝ) + 1) := by ring
      rw [← mul_assoc, h1]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)
  have hint := scaledGauge_integrable hn hK
  exact hconv.map_integral_le
    (continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht).ne')
    isClosed_Ici
    (Filter.Eventually.of_forall fun θ => (scaledGauge_bounds hn hK θ).1)
    hint.1 hint.2.1

/-- Shared reduction: if `volume.real K > exp(n * 10^{-6}) * 12^{n/2}` for an isotropic body `K`,
then `isotropicConstant K < exp(-10^{-6}) / √12`. -/
private theorem isotropicConstant_lt_of_vol_gt {n : ℕ} (hn : 1 ≤ n) {K : Set (Vec n)}
    (hK : IsIsotropicBody K)
    (hvol : Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * (12 : ℝ) ^ ((n : ℝ) / 2) < volume.real K) :
    isotropicConstant K < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold isotropicConstant
  rw [hK.cov_one, Matrix.det_one, Real.one_rpow]
  have hRHS_pos : 0 < Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * (12 : ℝ) ^ ((n : ℝ) / 2) := by
    positivity
  have hvol_pos : 0 < volume.real K := lt_trans hRHS_pos hvol
  have hpow_lt : (Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * (12 : ℝ) ^ ((n : ℝ) / 2)) ^ (1 / (n : ℝ)) <
      (volume.real K) ^ (1 / (n : ℝ)) :=
    Real.rpow_lt_rpow hRHS_pos.le hvol (by positivity)
  have hLHS_simp : (Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * (12 : ℝ) ^ ((n : ℝ) / 2)) ^ (1 / (n : ℝ)) =
      Real.exp (1 / 1000000 : ℝ) * Real.sqrt 12 := by
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
      ← Real.exp_mul, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12), Real.sqrt_eq_rpow]
    congr 1
    · congr 1; field_simp [hn_pos.ne']
    · congr 1; field_simp [hn_pos.ne']
  rw [hLHS_simp] at hpow_lt
  have h1 : 1 / (volume.real K) ^ (1 / (n : ℝ)) < 1 / (Real.exp (1 / 1000000 : ℝ) * Real.sqrt 12) :=
    one_div_lt_one_div_of_lt (by positivity) hpow_lt
  have h2 : 1 / (Real.exp (1 / 1000000 : ℝ) * Real.sqrt 12) =
      Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 12)).ne']
  linarith

theorem isotropicConstant_of_Q_gt_T {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n ≤ 12)
    {K : Set (Vec n)} (hK : IsIsotropicBody K) (hQT : TConst n < QVal K) :
    isotropicConstant K < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  have hn1 : 1 ≤ n := by omega
  have hQ_eq := eq_iso_vol hn1 hK
  have hden_pos : 0 < ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Cert.kappa_pos n)
  have hvol_eq : volume.real K = (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) * QVal K := by
    rw [hQ_eq, mul_div_cancel₀ _ hden_pos.ne']
  have hvol_gt : (50001 / 50000 : ℝ) * (12 : ℝ) ^ ((n : ℝ) / 2) < volume.real K := by
    rw [hvol_eq]
    have hmul := mul_lt_mul_of_pos_left hQT hden_pos
    have hsimp : (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) * TConst n =
        (50001 / 50000 : ℝ) * (12 : ℝ) ^ ((n : ℝ) / 2) := by
      unfold TConst
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 12) (by positivity)]
      have hk : kappa n ≠ 0 := (Cert.kappa_pos n).ne'
      have hn2 : ((n : ℝ) + 2) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp [hk, hn2]
    linarith
  have hexp_le : Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) ≤ 50001 / 50000 := by
    have hn12r : (n : ℝ) ≤ 12 := by exact_mod_cast hn12
    have h1 : Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) ≤ Real.exp (12 / 1000000 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 - (12 / 1000000 : ℝ)) ≤ Real.exp (-(12 / 1000000 : ℝ)) := by
      have := Real.add_one_le_exp (-(12 / 1000000 : ℝ))
      linarith
    have h3 : Real.exp (12 / 1000000 : ℝ) ≤ (1 - (12 / 1000000 : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp (12 / 1000000 : ℝ)), ← Real.exp_neg]
      exact inv_anti₀ (by norm_num) h2
    have h4 : (1 - (12 / 1000000 : ℝ))⁻¹ ≤ (50001 / 50000 : ℝ) := by norm_num
    linarith
  exact isotropicConstant_lt_of_vol_gt hn1 hK
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hexp_le (by positivity)) hvol_gt)

/-! ## Section 4: Proposition 3.1 (Core Spherical Comparison + Small & Large Dimensions) -/

private theorem volume_real_scaledBall {n : ℕ} (hn : 1 ≤ n) :
    volume.real (scaledBall n) = ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n := by
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have heq : scaledBall n = Real.sqrt ((n : ℝ) + 2) • {x : Vec n | sqNormVec x ≤ 1} := by
    ext x
    simp only [scaledBall, mem_ofPred_eq, mem_smul_set]
    constructor
    · intro hx
      refine ⟨(Real.sqrt ((n : ℝ) + 2))⁻¹ • x, ?_, ?_⟩
      · simp only [sqNormVec, innerVec_smul_left, innerVec_smul_right]
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by positivity)]
        rw [inv_mul_eq_div, div_le_one (by positivity)]
        exact hx
      · rw [smul_inv_smul₀ hsq_pos.ne']
    · rintro ⟨y, hy, rfl⟩
      simp only [sqNormVec, innerVec_smul_left, innerVec_smul_right]
      rw [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hy
  rw [heq, measureReal_def, Measure.addHaar_smul, Module.finrank_fin_fun,
    abs_of_pos (pow_pos hsq_pos n), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hsq_pos.le n), ← measureReal_def,
    Moments.volume_unitBall_eq_kappa n, sqrt_rpow_nat _ (by positivity)]

private theorem potential_boundary_eq_one {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ)
    (hiso : IsIsotropicBody (sublevelBody ρ))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    potential ρ ((Real.sqrt ((n : ℝ) + 2) / scaledGauge (sublevelBody ρ) θ) • θ.1.ofLp) = 1 := by
  set K := sublevelBody ρ
  have hK := hiso.body
  set R := Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ
  have hX_pos : 0 < scaledGauge K θ := scaledGauge_pos hK θ
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hR_pos : 0 < R := div_pos hsq_pos hX_pos
  set z := R • θ.1.ofLp
  have hz_mem : z ∈ K := (mem_symConvexBody_smul_iff hK θ hR_pos).mpr le_rfl
  have hle : potential ρ z ≤ 1 := hz_mem
  have hge : 1 ≤ potential ρ z := by
    have hcont : Continuous (fun t : ℝ => potential ρ (t • z)) :=
      (Potential.potential_continuous hρ).comp (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun t : ℝ => potential ρ (t • z)) (𝓝[>] (1 : ℝ)) (𝓝 (potential ρ z)) := by
      have h1 := (hcont.continuousAt (x := (1 : ℝ))).tendsto
      rw [one_smul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (1 : ℝ), (1 : ℝ) ≤ potential ρ (t • z) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have hgt : t • z ∉ K := by
        intro hmem
        have htR_pos : 0 < t * R := mul_pos (lt_trans zero_lt_one ht1) hR_pos
        have hsmul : (t * R) • θ.1.ofLp ∈ K := by rwa [← smul_smul]
        have hleR := (mem_symConvexBody_smul_iff hK θ htR_pos).mp hsmul
        nlinarith [ht1, hR_pos]
      have : ¬ potential ρ (t • z) ≤ 1 := hgt
      linarith
    exact ge_of_tendsto hlim hev
  exact le_antisymm hle hge

private theorem mul_bodyRefYExp_antitone {n : ℕ} (hn : 1 ≤ n) {d b : ℝ}
    (hd : 0 < d) (hdb : d ≤ b) {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    b * bodyRefYExp n hn b φ ≤ d * bodyRefYExp n hn d φ := by
  have hb : 0 < b := lt_of_lt_of_le hd hdb
  have hball_comp : IsCompact (scaledBall n) := by
    have heq : scaledBall n = WithLp.ofLp '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) + 2)) := by
      ext x
      simp only [scaledBall, mem_ofPred_eq, mem_image, mem_closedBall_zero_iff]
      constructor
      · intro hx
        refine ⟨WithLp.toLp 2 x, ?_, WithLp.ofLp_toLp 2 x⟩
        rw [Real.le_sqrt (norm_nonneg _) (by positivity), ← sqNormVec_eq_norm_sq, WithLp.ofLp_toLp]
        exact hx
      · rintro ⟨y, hy, rfl⟩
        rw [sqNormVec_eq_norm_sq, ← Real.le_sqrt (norm_nonneg y) (by positivity)]
        exact hy
    rw [heq]
    exact (isCompact_closedBall _ _).image (ofLpHomeo n).continuous
  have hball_meas : MeasurableSet (scaledBall n) := hball_comp.isClosed.measurableSet
  have hint : ∀ c : ℝ, 0 < c →
      Integrable (fun x : Vec n => c * (φ (|x ⟨0, hn⟩| / c) * unifDensity (scaledBall n) x)) volume := by
    intro c hc
    have heq : (fun x : Vec n => c * (φ (|x ⟨0, hn⟩| / c) * unifDensity (scaledBall n) x)) =
        (scaledBall n).indicator (fun x => c * (φ (|x ⟨0, hn⟩| / c) * (volume.real (scaledBall n))⁻¹)) := by
      funext x; by_cases hx : x ∈ scaledBall n <;> simp [unifDensity, hx]
    rw [heq]
    have hcont : ContinuousOn (fun x : Vec n => c * (φ (|x ⟨0, hn⟩| / c) * (volume.real (scaledBall n))⁻¹))
        (scaledBall n) := by
      refine continuousOn_const.mul (ContinuousOn.mul ?_ continuousOn_const)
      refine hφ.1.comp (((continuous_apply (⟨0, hn⟩ : Fin n)).abs.div_const c).continuousOn (s := scaledBall n)) ?_
      intro x _; exact div_nonneg (abs_nonneg _) hc.le
    exact (hcont.integrableOn_compact hball_comp).integrable_indicator hball_meas
  unfold bodyRefYExp
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hint b hb) (hint d hd) fun x => ?_
  have hunif_nn : 0 ≤ unifDensity (scaledBall n) x := by
    unfold unifDensity
    by_cases hx : x ∈ scaledBall n
    · rw [indicator_of_mem hx]; exact inv_nonneg.mpr ENNReal.toReal_nonneg
    · rw [indicator_of_notMem hx]
  have hpt : b * φ (|x ⟨0, hn⟩| / b) ≤ d * φ (|x ⟨0, hn⟩| / d) := by
    by_cases hy : |x ⟨0, hn⟩| = 0
    · simp [hy, hφ.2.2.1]
    · have hy_pos : 0 < |x ⟨0, hn⟩| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy)
      have hdiv_le : |x ⟨0, hn⟩| / b ≤ |x ⟨0, hn⟩| / d :=
        div_le_div_of_nonneg_left hy_pos.le hd hdb
      have hmono := Potential.admissibleFn_div_mono hφ
        (Set.mem_Ioi.mpr (div_pos hy_pos hb)) (Set.mem_Ioi.mpr (div_pos hy_pos hd)) hdiv_le
      dsimp only at hmono
      have h1 : φ (|x ⟨0, hn⟩| / b) / (|x ⟨0, hn⟩| / b) = (b * φ (|x ⟨0, hn⟩| / b)) / |x ⟨0, hn⟩| := by
        field_simp [hb.ne', hy_pos.ne']
      have h2 : φ (|x ⟨0, hn⟩| / d) / (|x ⟨0, hn⟩| / d) = (d * φ (|x ⟨0, hn⟩| / d)) / |x ⟨0, hn⟩| := by
        field_simp [hd.ne', hy_pos.ne']
      rw [h1, h2] at hmono
      exact (div_le_div_iff_of_pos_right hy_pos).mp hmono
  calc b * (φ (|x ⟨0, hn⟩| / b) * unifDensity (scaledBall n) x)
      = (b * φ (|x ⟨0, hn⟩| / b)) * unifDensity (scaledBall n) x := by ring
    _ ≤ (d * φ (|x ⟨0, hn⟩| / d)) * unifDensity (scaledBall n) x :=
        mul_le_mul_of_nonneg_right hpt hunif_nn
    _ = d * (φ (|x ⟨0, hn⟩| / d) * unifDensity (scaledBall n) x) := by ring

/-- Oriented radial comparison for admissible `φ` on `(0, ∞)`. -/
private theorem radial_oriented_lower {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : AdmissibleFn φ)
    {α l : ℝ} (hα : 0 < α) (hl : 0 ≤ l) :
    ((n : ℝ) / ((n : ℝ) + 1)) * (α ^ (n + 1) - 1) * φ l ≤
      (∫ t in Ioo (0 : ℝ) α, (n : ℝ) * t ^ (n - 1) * φ (t * l)) -
        (∫ t in Ioo (0 : ℝ) 1, (n : ℝ) * t ^ (n - 1) * φ (t * l)) := by
  let f : ℝ → ℝ := fun t => (n : ℝ) * t ^ (n - 1) * φ (t * l)
  have hf_cont : ContinuousOn f (Ici (0 : ℝ)) := by
    refine (continuousOn_const.mul (continuousOn_pow (n - 1))).mul ?_
    refine hφ.1.comp (continuousOn_id.mul continuousOn_const) ?_
    intro t ht; exact mul_nonneg ht hl
  have h1 : (∫ t in Ioo (0 : ℝ) α, f t) = ∫ t in (0 : ℝ)..α, f t := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hα.le]
  have h2 : (∫ t in Ioo (0 : ℝ) 1, f t) = ∫ t in (0 : ℝ)..1, f t := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le zero_le_one]
  rw [h1, h2]
  have hint_01 : IntervalIntegrable f volume 0 1 :=
    (hf_cont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint_1α : IntervalIntegrable f volume 1 α := by
    refine (hf_cont.mono ?_).intervalIntegrable
    intro t ht
    rw [uIcc_comm] at ht
    exact le_trans (le_min hα.le zero_le_one) ht.1
  have hsub : (∫ t in (0 : ℝ)..α, f t) - (∫ t in (0 : ℝ)..1, f t) = ∫ t in (1 : ℝ)..α, f t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1α
    linarith
  rw [hsub]
  have hpow_int : (∫ t in (1 : ℝ)..α, (n : ℝ) * t ^ n * φ l) =
      ((n : ℝ) / ((n : ℝ) + 1)) * (α ^ (n + 1) - 1) * φ l := by
    have heq : (fun t : ℝ => (n : ℝ) * t ^ n * φ l) = fun t => ((n : ℝ) * φ l) * t ^ n := by
      funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_pow, one_pow]
    ring
  rw [← hpow_int]
  have hpow_eq : ∀ t : ℝ, (n : ℝ) * t ^ (n - 1) * (t * φ l) = (n : ℝ) * t ^ n * φ l := by
    intro t
    have : t ^ (n - 1) * t = t ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    calc (n : ℝ) * t ^ (n - 1) * (t * φ l) = (n : ℝ) * (t ^ (n - 1) * t) * φ l := by ring
      _ = (n : ℝ) * t ^ n * φ l := by rw [this]
  have hphi_ge : ∀ t : ℝ, 1 ≤ t → t * φ l ≤ φ (t * l) := by
    intro t ht
    by_cases hl0 : l = 0
    · simp [hl0, hφ.2.2.1]
    · have hl_pos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
      have htl_pos : 0 < t * l := mul_pos (lt_of_lt_of_le zero_lt_one ht) hl_pos
      have hmono := Potential.admissibleFn_div_mono hφ (Set.mem_Ioi.mpr hl_pos)
        (Set.mem_Ioi.mpr htl_pos) (by nlinarith)
      rw [div_le_div_iff₀ hl_pos htl_pos] at hmono
      have : φ l * (t * l) = (t * φ l) * l := by ring
      rw [this] at hmono
      exact le_of_mul_le_mul_right hmono hl_pos
  have hphi_le : ∀ t : ℝ, 0 < t → t ≤ 1 → φ (t * l) ≤ t * φ l := by
    intro t ht0 ht1
    by_cases hl0 : l = 0
    · simp [hl0, hφ.2.2.1]
    · have hl_pos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
      have htl_pos : 0 < t * l := mul_pos ht0 hl_pos
      have hmono := Potential.admissibleFn_div_mono hφ (Set.mem_Ioi.mpr htl_pos)
        (Set.mem_Ioi.mpr hl_pos) (by nlinarith)
      rw [div_le_div_iff₀ htl_pos hl_pos] at hmono
      have : φ l * (t * l) = (t * φ l) * l := by ring
      rw [this] at hmono
      exact le_of_mul_le_mul_right hmono hl_pos
  by_cases hα1 : 1 ≤ α
  · refine intervalIntegral.integral_mono_on hα1
      ((((continuous_pow n).intervalIntegrable 1 α).const_mul (n : ℝ)).mul_const (φ l)) hint_1α ?_
    intro t ht
    rw [← hpow_eq t]
    exact mul_le_mul_of_nonneg_left (hphi_ge t ht.1)
      (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (le_trans zero_le_one ht.1) _))
  · push Not at hα1
    rw [intervalIntegral.integral_symm α 1, intervalIntegral.integral_symm α 1]
    refine neg_le_neg (intervalIntegral.integral_mono_on hα1.le hint_1α.symm
      ((((continuous_pow n).intervalIntegrable α 1).const_mul (n : ℝ)).mul_const (φ l)) ?_)
    intro t ht
    rw [← hpow_eq t]
    exact mul_le_mul_of_nonneg_left (hphi_le t (lt_of_lt_of_le hα ht.1) ht.2)
      (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (le_trans hα.le ht.1) _))

/-- Core Proposition 3.1 implication: if Lemma 2.1's bound holds for `ρ`-a.e. `(u, φ)` at some
`0 < d ≤ (M / QVal K)^{1/(n+1)}`, then `meanGauge K ≤ M`. -/
private theorem meanGauge_le_of_scalar_bound {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ)
    (hiso : IsIsotropicBody (sublevelBody ρ))
    {d M : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hdb : d ≤ (M / QVal (sublevelBody ρ)) ^ (1 / ((n : ℝ) + 1)))
    (hscalar : ∀ᵐ p ∂ρ, d * bodyRefYExp n (by omega) d (evalNonneg p.2) ≤
      M * ∫ x, evalNonneg p.2 |innerVec p.1.1 x| * unifDensity (sublevelBody ρ) x) :
    meanGauge (sublevelBody ρ) ≤ M := by
  have hn1 : 1 ≤ n := by omega
  have : IsProbabilityMeasure (sphereProb n) := isProbabilityMeasure_sphereProb hn1
  have : IsFiniteMeasure ρ := hρ.isFinite
  set K := sublevelBody ρ
  have hK := hiso.body
  have hQ_pos : 0 < QVal K := eq_iso_pos hn1 hiso
  set b := (M / QVal K) ^ (1 / ((n : ℝ) + 1))
  have hb_pos : 0 < b := lt_of_lt_of_le hd hdb
  have hb_pow : b ^ (n + 1) = M / QVal K := by
    dsimp [b]
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, one_div]
    exact Real.rpow_inv_natCast_pow (div_nonneg hM.le hQ_pos.le) (by omega)
  have hsq_n2 : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → Vec n :=
    fun θ => (Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ) • θ.1.ofLp
  let W : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun θ => scaledGauge K θ - (M / QVal K) * (scaledGauge K θ) ^ (-(n : ℝ))
  -- Step 1: For every admissible (u, φ) satisfying the scalar bound, ∫ W(θ) φ(|u · z(θ)|) dσ ≤ 0
  have hper_p : ∀ (u : UnitSphere n) (φ : ℝ → ℝ), AdmissibleFn φ →
      d * bodyRefYExp n hn1 d φ ≤ M * ∫ x, φ |innerVec u.1 x| * unifDensity K x →
      (∫ θ, W θ * φ |innerVec u.1 (z θ)| ∂sphereProb n) ≤ 0 := by
    intro u φ hφ hsc
    have hmb : b * bodyRefYExp n hn1 b φ ≤ M * ∫ x, φ |innerVec u.1 x| * unifDensity K x :=
      le_trans (mul_bodyRefYExp_antitone hn1 hd hdb hφ) hsc
    -- Polar formula for bodyRefYExp n hn1 b φ using orthogonal invariance
    obtain ⟨U, hU_mp, hU_sq, hU0⟩ := exists_ortho_first_coord hn1 u
    let hU_homeo : Vec n ≃ₜ Vec n := U.toContinuousLinearEquiv.toHomeomorph
    have hY_u : bodyRefYExp n hn1 b φ =
        ∫ x : Vec n, φ (|innerVec u.1 x| / b) * unifDensity (scaledBall n) x := by
      unfold bodyRefYExp
      have hcomp := hU_mp.integral_comp hU_homeo.measurableEmbedding
        (fun y : Vec n => φ (|y ⟨0, hn1⟩| / b) * unifDensity (scaledBall n) y)
      rw [← hcomp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hU0 x]
      have hball_iff : U x ∈ scaledBall n ↔ x ∈ scaledBall n := by
        simp only [scaledBall, mem_ofPred_eq, hU_sq x]
      by_cases hx : x ∈ scaledBall n
      · simp [unifDensity, hx, hball_iff.mpr hx]
      · simp [unifDensity, hx, mt hball_iff.mp hx]
    have hball_comp : IsCompact (scaledBall n) := by
      have heq : scaledBall n = WithLp.ofLp '' closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) + 2)) := by
        ext x
        simp only [scaledBall, mem_ofPred_eq, mem_image, mem_closedBall_zero_iff]
        constructor
        · intro hx
          refine ⟨WithLp.toLp 2 x, ?_, WithLp.ofLp_toLp 2 x⟩
          rw [Real.le_sqrt (norm_nonneg _) (by positivity), ← sqNormVec_eq_norm_sq, WithLp.ofLp_toLp]
          exact hx
        · rintro ⟨y, hy, rfl⟩
          rw [sqNormVec_eq_norm_sq, ← Real.le_sqrt (norm_nonneg y) (by positivity)]
          exact hy
      rw [heq]
      exact (isCompact_closedBall _ _).image (ofLpHomeo n).continuous
    have hball_meas : MeasurableSet (scaledBall n) := hball_comp.isClosed.measurableSet
    have hint_Y : Integrable (fun x : Vec n => φ (|innerVec u.1 x| / b) * unifDensity (scaledBall n) x) volume := by
      have heq : (fun x : Vec n => φ (|innerVec u.1 x| / b) * unifDensity (scaledBall n) x) =
          (scaledBall n).indicator (fun x => φ (|innerVec u.1 x| / b) * (volume.real (scaledBall n))⁻¹) := by
        funext x; by_cases hx : x ∈ scaledBall n <;> simp [unifDensity, hx]
      rw [heq]
      have hcont_inner : Continuous (fun x : Vec n => innerVec u.1 x) := by unfold innerVec; fun_prop
      have hcont : ContinuousOn (fun x : Vec n => φ (|innerVec u.1 x| / b) * (volume.real (scaledBall n))⁻¹)
          (scaledBall n) :=
        (hφ.1.comp ((hcont_inner.abs.div_const b).continuousOn)
          (fun x _ => div_nonneg (abs_nonneg _) hb_pos.le)).mul continuousOn_const
      exact (hcont.integrableOn_compact hball_comp).integrable_indicator hball_meas
    have hpol_Y := polar_integral_vec hn1 hint_Y
    rw [← hY_u] at hpol_Y
    have hrad_Y : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
            (φ (|innerVec u.1 (r • θ.1.ofLp)| / b) * unifDensity (scaledBall n) (r • θ.1.ofLp))) =
          (volume.real (scaledBall n))⁻¹ * ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * b ^ n / (n : ℝ) *
            ((scaledGauge K θ) ^ (-(n : ℝ)) *
              ∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
                (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) := by
      intro θ
      have hX : 0 < scaledGauge K θ := scaledGauge_pos hK θ
      have heq_Ioc : EqOn (fun r : ℝ => r ^ (n - 1) *
            (φ (|innerVec u.1 (r • θ.1.ofLp)| / b) * unifDensity (scaledBall n) (r • θ.1.ofLp)))
          ((Ioc (0 : ℝ) (Real.sqrt ((n : ℝ) + 2))).indicator
            (fun r => (volume.real (scaledBall n))⁻¹ *
              (r ^ (n - 1) * φ (r * |innerVec u.1 θ.1.ofLp| / b)))) (Ioi (0 : ℝ)) := by
        intro r hr
        simp only [Set.mem_Ioi] at hr
        have hmem_ball : r • θ.1.ofLp ∈ scaledBall n ↔ r ≤ Real.sqrt ((n : ℝ) + 2) := by
          simp only [scaledBall, mem_ofPred_eq, sqNormVec, innerVec_smul_left, innerVec_smul_right]
          have hsq : innerVec θ.1.ofLp θ.1.ofLp = 1 := sqNormVec_sphere θ
          rw [hsq, mul_one, ← sq]
          exact (Real.le_sqrt hr.le (by positivity)).symm
        by_cases hle : r ≤ Real.sqrt ((n : ℝ) + 2)
        · have hm : r • θ.1.ofLp ∈ scaledBall n := hmem_ball.mpr hle
          simp only [unifDensity, indicator_of_mem hm, indicator_of_mem (show r ∈ Ioc 0 _ from ⟨hr, hle⟩),
            innerVec_smul_right, abs_mul, abs_of_pos hr]
          ring
        · have hm : r • θ.1.ofLp ∉ scaledBall n := mt hmem_ball.mp hle
          have hnot : r ∉ Ioc (0 : ℝ) (Real.sqrt ((n : ℝ) + 2)) := fun h => hle h.2
          simp only [unifDensity, indicator_of_notMem hm, indicator_of_notMem hnot, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_Ioc, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr Ioc_subset_Ioi_self, integral_const_mul,
        ← intervalIntegral.integral_of_le hsq_n2.le]
      -- Change of variable r = c * t where c = b * √(n+2) / X(θ)
      set c := b * Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ
      have hc_pos : 0 < c := div_pos (mul_pos hb_pos hsq_n2) hX
      have hsubst := intervalIntegral.integral_comp_mul_left
        (fun r : ℝ => r ^ (n - 1) * φ (r * |innerVec u.1 θ.1.ofLp| / b))
        (a := (0 : ℝ)) (b := scaledGauge K θ / b) hc_pos.ne'
      have hmul0 : c * 0 = 0 := mul_zero c
      have hmul1 : c * (scaledGauge K θ / b) = Real.sqrt ((n : ℝ) + 2) := by
        dsimp [c]; field_simp [hb_pos.ne', hX.ne']
      rw [hmul0, hmul1] at hsubst
      have h_int_eq : (∫ r in (0 : ℝ)..Real.sqrt ((n : ℝ) + 2),
          r ^ (n - 1) * φ (r * |innerVec u.1 θ.1.ofLp| / b)) =
          c * ∫ t in (0 : ℝ)..(scaledGauge K θ / b),
            (c * t) ^ (n - 1) * φ ((c * t) * |innerVec u.1 θ.1.ofLp| / b) := by
        rw [hsubst, smul_eq_mul, mul_inv_cancel_left₀ hc_pos.ne']
      rw [h_int_eq, intervalIntegral.integral_of_le (div_nonneg hX.le hb_pos.le),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have harg : ∀ t : ℝ, (c * t) * |innerVec u.1 θ.1.ofLp| / b = t * |innerVec u.1 (z θ)| := by
        intro t
        simp only [z, innerVec_smul_right, abs_mul, abs_of_pos (div_pos hsq_n2 hX), c]
        field_simp [hb_pos.ne', hX.ne']
      have hpull : (fun t : ℝ => (c * t) ^ (n - 1) * φ ((c * t) * |innerVec u.1 θ.1.ofLp| / b)) =
          fun t => (c ^ (n - 1) / (n : ℝ)) * ((n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) := by
        funext t
        rw [harg t, mul_pow]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      rw [hpull, integral_const_mul]
      have hcn : c * c ^ (n - 1) = ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * b ^ n * (scaledGauge K θ) ^ (-(n : ℝ)) := by
        rw [← pow_succ', Nat.sub_add_cancel hn1]
        simp only [c, div_pow, mul_pow, sqrt_rpow_nat _ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2),
          Real.rpow_neg hX.le, Real.rpow_natCast]
        ring
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (volume.real (scaledBall n))⁻¹ *
            (c * (c ^ (n - 1) / (n : ℝ) *
              ∫ t in Ioo 0 (scaledGauge K θ / b), (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)))
          = (volume.real (scaledBall n))⁻¹ * ((c * c ^ (n - 1)) / (n : ℝ)) *
              ∫ t in Ioo 0 (scaledGauge K θ / b), (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|) := by
              ring
        _ = _ := by rw [hcn]; ring
    simp_rw [hrad_Y] at hpol_Y
    rw [integral_const_mul] at hpol_Y
    have hY_final : b * bodyRefYExp n hn1 b φ =
        (M / QVal K) * ∫ θ, ((scaledGauge K θ) ^ (-(n : ℝ)) *
          ∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
            (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) ∂sphereProb n := by
      rw [hpol_Y, volume_real_scaledBall hn1]
      have h1 : b * (((n : ℝ) * kappa n) *
          ((((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n)⁻¹ * ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * b ^ n / (n : ℝ))) =
          M / QVal K := by
        have hk : kappa n ≠ 0 := (Cert.kappa_pos n).ne'
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn2 : ((n : ℝ) + 2) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        rw [← hb_pow, pow_succ']
        field_simp [hk, hn0, hn2]
      rw [← mul_assoc, ← mul_assoc, mul_assoc b, h1]
    -- Polar formula for ∫ φ(|u · x|) * unifDensity K x
    have hKmeas : MeasurableSet K := hK.compact.isClosed.measurableSet
    have hint_K : Integrable (fun x : Vec n => φ |innerVec u.1 x| * unifDensity K x) volume := by
      have heq : (fun x : Vec n => φ |innerVec u.1 x| * unifDensity K x) =
          K.indicator (fun x => φ |innerVec u.1 x| * (volume.real K)⁻¹) := by
        funext x; by_cases hx : x ∈ K <;> simp [unifDensity, hx]
      rw [heq]
      have hcont_inner : Continuous (fun x : Vec n => innerVec u.1 x) := by unfold innerVec; fun_prop
      have hcont : ContinuousOn (fun x : Vec n => φ |innerVec u.1 x| * (volume.real K)⁻¹) K :=
        (hφ.1.comp hcont_inner.abs.continuousOn (fun _ _ => abs_nonneg _)).mul continuousOn_const
      exact (hcont.integrableOn_compact hK.compact).integrable_indicator hKmeas
    have hpol_K := polar_integral_vec hn1 hint_K
    have hrad_K : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
            (φ |innerVec u.1 (r • θ.1.ofLp)| * unifDensity K (r • θ.1.ofLp))) =
          (volume.real K)⁻¹ * ((n : ℝ) + 2) ^ ((n : ℝ) / 2) / (n : ℝ) *
            ((scaledGauge K θ) ^ (-(n : ℝ)) *
              ∫ t in Ioo (0 : ℝ) 1, (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) := by
      intro θ
      have hX : 0 < scaledGauge K θ := scaledGauge_pos hK θ
      set R := Real.sqrt ((n : ℝ) + 2) / scaledGauge K θ
      have hR : 0 < R := div_pos hsq_n2 hX
      have heq_Ioc : EqOn (fun r : ℝ => r ^ (n - 1) *
            (φ |innerVec u.1 (r • θ.1.ofLp)| * unifDensity K (r • θ.1.ofLp)))
          ((Ioc (0 : ℝ) R).indicator
            (fun r => (volume.real K)⁻¹ * (r ^ (n - 1) * φ (r * |innerVec u.1 θ.1.ofLp|)))) (Ioi (0 : ℝ)) := by
        intro r hr
        simp only [Set.mem_Ioi] at hr
        by_cases hle : r ≤ R
        · have hm : r • θ.1.ofLp ∈ K := (mem_symConvexBody_smul_iff hK θ hr).mpr hle
          simp only [unifDensity, indicator_of_mem hm, indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr, hle⟩),
            innerVec_smul_right, abs_mul, abs_of_pos hr]
          ring
        · have hm : r • θ.1.ofLp ∉ K := fun hm => hle ((mem_symConvexBody_smul_iff hK θ hr).mp hm)
          have hnot : r ∉ Ioc (0 : ℝ) R := fun h => hle h.2
          simp only [unifDensity, indicator_of_notMem hm, indicator_of_notMem hnot, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_Ioc, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr Ioc_subset_Ioi_self, integral_const_mul,
        ← intervalIntegral.integral_of_le hR.le]
      have hsubst := intervalIntegral.integral_comp_mul_left
        (fun r : ℝ => r ^ (n - 1) * φ (r * |innerVec u.1 θ.1.ofLp|))
        (a := (0 : ℝ)) (b := (1 : ℝ)) hR.ne'
      rw [mul_zero, mul_one] at hsubst
      have h_int_eq : (∫ r in (0 : ℝ)..R, r ^ (n - 1) * φ (r * |innerVec u.1 θ.1.ofLp|)) =
          R * ∫ t in (0 : ℝ)..1, (R * t) ^ (n - 1) * φ ((R * t) * |innerVec u.1 θ.1.ofLp|) := by
        rw [hsubst, smul_eq_mul, mul_inv_cancel_left₀ hR.ne']
      rw [h_int_eq, intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have harg : ∀ t : ℝ, (R * t) * |innerVec u.1 θ.1.ofLp| = t * |innerVec u.1 (z θ)| := by
        intro t
        simp only [z, innerVec_smul_right, abs_mul, abs_of_pos hR, R]
        ring
      have hpull : (fun t : ℝ => (R * t) ^ (n - 1) * φ ((R * t) * |innerVec u.1 θ.1.ofLp|)) =
          fun t => (R ^ (n - 1) / (n : ℝ)) * ((n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) := by
        funext t; rw [harg t, mul_pow]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      rw [hpull, integral_const_mul]
      have hRn : R * R ^ (n - 1) = ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * (scaledGauge K θ) ^ (-(n : ℝ)) := by
        rw [← pow_succ', Nat.sub_add_cancel hn1]
        simp only [R, div_pow, sqrt_rpow_nat _ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2),
          Real.rpow_neg hX.le, Real.rpow_natCast]
        ring
      calc (volume.real K)⁻¹ *
            (R * (R ^ (n - 1) / (n : ℝ) *
              ∫ t in Ioo 0 1, (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)))
          = (volume.real K)⁻¹ * ((R * R ^ (n - 1)) / (n : ℝ)) *
              ∫ t in Ioo 0 1, (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|) := by ring
        _ = _ := by rw [hRn]; ring
    simp_rw [hrad_K] at hpol_K
    rw [integral_const_mul] at hpol_K
    have hK_final : M * ∫ x, φ |innerVec u.1 x| * unifDensity K x =
        (M / QVal K) * ∫ θ, ((scaledGauge K θ) ^ (-(n : ℝ)) *
          ∫ t in Ioo (0 : ℝ) 1, (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) ∂sphereProb n := by
      rw [hpol_K]
      have h1 : M * (((n : ℝ) * kappa n) * ((volume.real K)⁻¹ * ((n : ℝ) + 2) ^ ((n : ℝ) / 2) / (n : ℝ))) =
          M / QVal K := by
        rw [eq_iso_vol hn1 hiso]
        have hvol : volume.real K ≠ 0 := (symConvexBody_volume_real_pos hK).ne'
        have hk : kappa n ≠ 0 := (Cert.kappa_pos n).ne'
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn2 : ((n : ℝ) + 2) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        field_simp [hvol, hk, hn0, hn2]
      rw [← mul_assoc, ← mul_assoc, mul_assoc M, h1]
    -- Subtract the two spherical integrals
    have hX_cont := scaledGauge_continuous hK
    have hz_cont : Continuous z :=
      (continuous_const.div hX_cont (fun θ => (scaledGauge_pos hK θ).ne')).smul
        ((ofLpHomeo n).continuous.comp continuous_subtypeVal)
    have hinner_cont : Continuous (fun θ => |innerVec u.1 (z θ)|) := by
      have h1 : Continuous (fun θ => innerVec u.1 (z θ)) := by unfold innerVec; fun_prop
      exact h1.abs
    have hphi_max_cont : Continuous (fun t : ℝ => φ (max t 0)) :=
      hφ.1.comp_continuous (continuous_id.max continuous_const) fun _ => le_max_right _ _
    have hint1 : Integrable (fun θ => (scaledGauge K θ) ^ (-(n : ℝ)) *
        ∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
          (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) (sphereProb n) := by
      have hcont_rad : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          ∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
            (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) := by
        have heq_fix : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
            ∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
              (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) =
            fun θ => (scaledGauge K θ / b) * ∫ s in (0 : ℝ)..1,
              (n : ℝ) * ((scaledGauge K θ / b) * s) ^ (n - 1) *
                φ (max (((scaledGauge K θ / b) * s) * |innerVec u.1 (z θ)|) 0) := by
          funext θ
          have hα : 0 < scaledGauge K θ / b := div_pos (scaledGauge_pos hK θ) hb_pos
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hα.le]
          have hcongr : (∫ s in (0 : ℝ)..1,
              (n : ℝ) * ((scaledGauge K θ / b) * s) ^ (n - 1) *
                φ (max (((scaledGauge K θ / b) * s) * |innerVec u.1 (z θ)|) 0)) =
              ∫ s in (0 : ℝ)..1,
                (n : ℝ) * ((scaledGauge K θ / b) * s) ^ (n - 1) *
                  φ (((scaledGauge K θ / b) * s) * |innerVec u.1 (z θ)|) := by
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [uIcc_of_le zero_le_one] at hs
            have hnn : 0 ≤ ((scaledGauge K θ / b) * s) * |innerVec u.1 (z θ)| :=
              mul_nonneg (mul_nonneg hα.le hs.1) (abs_nonneg _)
            rw [max_eq_left hnn]
          rw [hcongr]
          have hsub := intervalIntegral.integral_comp_mul_left
            (fun t : ℝ => (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|))
            (a := (0 : ℝ)) (b := (1 : ℝ)) hα.ne'
          rw [mul_zero, mul_one] at hsub
          rw [hsub, smul_eq_mul, mul_inv_cancel_left₀ hα.ne']
        rw [heq_fix]
        refine (hX_cont.div_const b).mul ?_
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun θ s => (n : ℝ) * ((scaledGauge K θ / b) * s) ^ (n - 1) *
            φ (max (((scaledGauge K θ / b) * s) * |innerVec u.1 (z θ)|) 0)) ?_ 0 1
        refine (continuous_const.mul ((((hX_cont.comp continuous_fst).div_const b).mul continuous_snd).pow (n - 1))).mul ?_
        exact hphi_max_cont.comp
          ((((hX_cont.comp continuous_fst).div_const b).mul continuous_snd).mul
            (hinner_cont.comp continuous_fst))
      exact ((hX_cont.rpow_const fun θ => Or.inl (scaledGauge_pos hK θ).ne').mul
        hcont_rad).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun θ => (scaledGauge K θ) ^ (-(n : ℝ)) *
        ∫ t in Ioo (0 : ℝ) 1, (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) (sphereProb n) := by
      have hcont_rad : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          ∫ t in Ioo (0 : ℝ) 1, (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) := by
        have heq_fix : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
            ∫ t in Ioo (0 : ℝ) 1, (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) =
            fun θ => ∫ s in (0 : ℝ)..1,
              (n : ℝ) * s ^ (n - 1) * φ (max (s * |innerVec u.1 (z θ)|) 0) := by
          funext θ
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le zero_le_one] at hs
          rw [max_eq_left (mul_nonneg hs.1 (abs_nonneg _))]
        rw [heq_fix]
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun θ s => (n : ℝ) * s ^ (n - 1) * φ (max (s * |innerVec u.1 (z θ)|) 0)) ?_ 0 1
        refine (continuous_const.mul (continuous_snd.pow (n - 1))).mul ?_
        exact hphi_max_cont.comp (continuous_snd.mul (hinner_cont.comp continuous_fst))
      exact ((hX_cont.rpow_const fun θ => Or.inl (scaledGauge_pos hK θ).ne').mul
        hcont_rad).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_diff : Integrable (fun θ => (scaledGauge K θ) ^ (-(n : ℝ)) *
        ((∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
            (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) -
          (∫ t in Ioo (0 : ℝ) 1,
            (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)))) (sphereProb n) :=
      (hint1.sub hint2).congr (Filter.Eventually.of_forall fun θ => (mul_sub _ _ _).symm)
    have hdiff_le : (∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) *
        ((∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
            (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) -
          (∫ t in Ioo (0 : ℝ) 1,
            (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|))) ∂sphereProb n) ≤ 0 := by
      have hsub_eq : (∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) *
          ((∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
              (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) -
            (∫ t in Ioo (0 : ℝ) 1,
              (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|))) ∂sphereProb n) =
          (∫ θ, ((scaledGauge K θ) ^ (-(n : ℝ)) *
            ∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
              (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) ∂sphereProb n) -
          (∫ θ, ((scaledGauge K θ) ^ (-(n : ℝ)) *
            ∫ t in Ioo (0 : ℝ) 1,
              (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) ∂sphereProb n) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
      rw [hsub_eq]
      have hmul_le : (M / QVal K) * ((∫ θ, ((scaledGauge K θ) ^ (-(n : ℝ)) *
          ∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
            (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) ∂sphereProb n) -
          (∫ θ, ((scaledGauge K θ) ^ (-(n : ℝ)) *
            ∫ t in Ioo (0 : ℝ) 1,
              (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) ∂sphereProb n)) ≤ 0 := by
        rw [mul_sub, ← hY_final, ← hK_final]
        linarith
      exact nonpos_of_mul_nonpos_right hmul_le (div_pos hM hQ_pos)
    -- Apply radial_oriented_lower pointwise
    have hpt_lower : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((n : ℝ) / ((n : ℝ) + 1)) * (QVal K / M) * (W θ * φ |innerVec u.1 (z θ)|) ≤
          (scaledGauge K θ) ^ (-(n : ℝ)) *
            ((∫ t in Ioo (0 : ℝ) (scaledGauge K θ / b),
                (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|)) -
              (∫ t in Ioo (0 : ℝ) 1,
                (n : ℝ) * t ^ (n - 1) * φ (t * |innerVec u.1 (z θ)|))) := by
      intro θ
      have hX : 0 < scaledGauge K θ := scaledGauge_pos hK θ
      have hrad_lb := radial_oriented_lower hn1 hφ (l := |innerVec u.1 (z θ)|) (div_pos hX hb_pos) (abs_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hrad_lb (Real.rpow_nonneg hX.le (-(n : ℝ)))
      refine le_trans ?_ hmul
      have halg : (scaledGauge K θ) ^ (-(n : ℝ)) *
          (((n : ℝ) / ((n : ℝ) + 1)) * ((scaledGauge K θ / b) ^ (n + 1) - 1) *
            φ |innerVec u.1 (z θ)|) =
          ((n : ℝ) / ((n : ℝ) + 1)) * (QVal K / M) * (W θ * φ |innerVec u.1 (z θ)|) := by
        rw [div_pow, hb_pow]
        have hXmul : (scaledGauge K θ) ^ (-(n : ℝ)) * (scaledGauge K θ) ^ (n + 1) = scaledGauge K θ := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hX]
          have : -(n : ℝ) + ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [this, Real.rpow_one]
        dsimp [W]
        have hQne : QVal K ≠ 0 := hQ_pos.ne'
        have hMne : M ≠ 0 := hM.ne'
        calc (scaledGauge K θ) ^ (-(n : ℝ)) *
              ((n : ℝ) / ((n : ℝ) + 1) * ((scaledGauge K θ) ^ (n + 1) / (M / QVal K) - 1) *
                φ |innerVec u.1 (z θ)|)
            = ((n : ℝ) / ((n : ℝ) + 1)) *
                ((QVal K / M) * ((scaledGauge K θ) ^ (-(n : ℝ)) * (scaledGauge K θ) ^ (n + 1)) -
                  (scaledGauge K θ) ^ (-(n : ℝ))) * φ |innerVec u.1 (z θ)| := by
                field_simp [hQne, hMne]
          _ = ((n : ℝ) / ((n : ℝ) + 1)) *
                ((QVal K / M) * scaledGauge K θ - (scaledGauge K θ) ^ (-(n : ℝ))) *
                φ |innerVec u.1 (z θ)| := by rw [hXmul]
          _ = _ := by field_simp [hQne, hMne]
      exact le_of_eq halg.symm
    have hW_cont : Continuous W :=
      hX_cont.sub
        (continuous_const.mul (hX_cont.rpow_const fun θ =>
          Or.inl (scaledGauge_pos hK θ).ne'))
    have hWphi_int : Integrable (fun θ => ((n : ℝ) / ((n : ℝ) + 1)) * (QVal K / M) *
        (W θ * φ |innerVec u.1 (z θ)|)) (sphereProb n) := by
      have hc : Continuous (fun θ => W θ * φ |innerVec u.1 (z θ)|) :=
        hW_cont.mul (hφ.1.comp_continuous hinner_cont fun _ => abs_nonneg _)
      exact (continuous_const.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle_int := le_trans (integral_mono hWphi_int hint_diff hpt_lower) hdiff_le
    rw [integral_const_mul] at hle_int
    exact nonpos_of_mul_nonpos_right hle_int (mul_pos (by positivity) (div_pos hQ_pos hM))
  -- Step 2: Integrate over p ∈ PairSpace n with respect to ρ and apply Fubini!
  have hprod_int : Integrable (Function.uncurry fun (p : PairSpace n)
      (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =>
      W θ * evalNonneg p.2 |innerVec p.1.1 (z θ)|) (ρ.prod (sphereProb n)) := by
    have hW_cont : Continuous W :=
      (scaledGauge_continuous hK).sub
        (continuous_const.mul ((scaledGauge_continuous hK).rpow_const fun θ =>
          Or.inl (scaledGauge_pos hK θ).ne'))
    have hz_cont : Continuous z :=
      (continuous_const.div (scaledGauge_continuous hK) (fun θ => (scaledGauge_pos hK θ).ne')).smul
        ((ofLpHomeo n).continuous.comp continuous_subtypeVal)
    have hcont_joint : Continuous (Function.uncurry fun (p : PairSpace n)
        (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =>
        W θ * evalNonneg p.2 |innerVec p.1.1 (z θ)|) := by
      refine (hW_cont.comp continuous_snd).mul ?_
      have harg : Continuous (fun q : PairSpace n × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          (⟨max |innerVec q.1.1.1 (z q.2)| 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.max ?_ continuous_const
        have h1 : Continuous (fun q : PairSpace n × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
            innerVec q.1.1.1 (z q.2)) := by
          unfold innerVec
          have h1a : Continuous (fun q : PairSpace n × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => q.1.1.1) :=
            continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
          have h1b : Continuous (fun q : PairSpace n × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => z q.2) :=
            hz_cont.comp continuous_snd
          have hsum_cont : ∀ s : Finset (Fin n), Continuous (fun q : PairSpace n × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
              ∑ i ∈ s, q.1.1.1 i * z q.2 i) := by
            intro s
            classical
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (((continuous_apply a).comp h1a).mul ((continuous_apply a).comp h1b)).add ih
          exact hsum_cont Finset.univ
        exact h1.abs
      have : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
      have heval : Continuous (fun r : C(Set.Ici (0 : ℝ), ℝ) × Set.Ici (0 : ℝ) => r.1 r.2) :=
        continuous_eval
      exact heval.comp ((continuous_snd.comp continuous_fst).prodMk harg)
    -- Uniform bound using compactness of sphere and admissibleFn_le_max
    obtain ⟨CW, hCW⟩ := isCompact_univ.exists_bound_of_continuousOn hW_cont.continuousOn
    let e0Vec : Vec n := Pi.single (M := fun _ : Fin n => ℝ) ⟨0, hn1⟩ (1 : ℝ)
    let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨WithLp.toLp 2 e0Vec, by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖WithLp.toLp 2 e0Vec‖ ^ 2 = 1 := by
          rw [← sqNormVec_eq_norm_sq, WithLp.ofLp_toLp]
          simp [e0Vec, sqNormVec, innerVec, Pi.single_apply]
        nlinarith [norm_nonneg (WithLp.toLp 2 e0Vec)]⟩
    have hCW_nn : 0 ≤ CW := le_trans (norm_nonneg _) (hCW θ₀ (mem_univ _))
    let Cmax : ℝ := max (HConst n) ((HConst n) ^ 4)
    have hCmax_nn : 0 ≤ Cmax := le_trans (by unfold HConst; positivity) (le_max_left _ _)
    refine Integrable.of_bound hcont_joint.aestronglyMeasurable (CW * Cmax) ?_
    have hae_prod : ∀ᵐ q ∂(ρ.prod (sphereProb n)), AdmissibleFn (evalNonneg q.1.2) :=
      Measure.quasiMeasurePreserving_fst.ae hρ.ae_admissible
    filter_upwards [hae_prod] with q hq
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    have hW_bd : |W q.2| ≤ CW := by simpa [Real.norm_eq_abs] using hCW q.2 (mem_univ _)
    have hinner_le : |innerVec q.1.1.1 (z q.2)| ≤ HConst n := by
      have h1 := abs_innerVec_le_normVec_mul q.1.1.1 (z q.2)
      have h2 : normVec q.1.1.1 = 1 := by rw [normVec, sqNormVec, q.1.1.2, Real.sqrt_one]
      have h3 : normVec (z q.2) = Real.sqrt ((n : ℝ) + 2) / scaledGauge K q.2 := by
        have hR_pos : 0 < Real.sqrt ((n : ℝ) + 2) / scaledGauge K q.2 :=
          div_pos hsq_n2 (scaledGauge_pos hK q.2)
        rw [normVec, sqNormVec]
        simp only [z, innerVec_smul_left, innerVec_smul_right]
        have hsq : innerVec q.2.1.ofLp q.2.1.ofLp = 1 := sqNormVec_sphere q.2
        rw [hsq, mul_one, ← sq, Real.sqrt_sq hR_pos.le]
      have h4 : Real.sqrt ((n : ℝ) + 2) / scaledGauge K q.2 ≤ HConst n := by
        have ha_le := (scaledGauge_bounds hn hiso q.2).1
        have haH : aConst n * HConst n = Real.sqrt ((n : ℝ) + 2) := by
          unfold aConst HConst
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
        have hH_nn : 0 ≤ HConst n := Real.sqrt_nonneg _
        rw [div_le_iff₀ (scaledGauge_pos hK q.2), mul_comm (HConst n), ← haH]
        exact mul_le_mul_of_nonneg_right ha_le hH_nn
      rw [h2, one_mul, h3] at h1
      exact le_trans h1 h4
    have hphi_nn : 0 ≤ evalNonneg q.1.2 |innerVec q.1.1.1 (z q.2)| :=
      hq.2.1 _ (abs_nonneg _)
    have hphi_le : evalNonneg q.1.2 |innerVec q.1.1.1 (z q.2)| ≤ Cmax := by
      calc evalNonneg q.1.2 |innerVec q.1.1.1 (z q.2)|
          ≤ max |innerVec q.1.1.1 (z q.2)| (|innerVec q.1.1.1 (z q.2)| ^ 4) :=
            Potential.admissibleFn_le_max hq (abs_nonneg _)
        _ ≤ max (HConst n) ((HConst n) ^ 4) :=
            max_le_max hinner_le (pow_le_pow_left₀ (abs_nonneg _) hinner_le 4)
    rw [abs_of_nonneg hphi_nn]
    exact mul_le_mul hW_bd hphi_le hphi_nn hCW_nn
  have houter_nonpos : (∫ p, (∫ θ, W θ * evalNonneg p.2 |innerVec p.1.1 (z θ)| ∂sphereProb n) ∂ρ) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hρ.ae_admissible, hscalar] with p hp hsc
    exact hper_p p.1 (evalNonneg p.2) hp hsc
  rw [integral_integral_swap hprod_int] at houter_nonpos
  have hinner_eq : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ p, W θ * evalNonneg p.2 |innerVec p.1.1 (z θ)| ∂ρ) = W θ := by
    intro θ
    rw [integral_const_mul]
    change W θ * potential ρ (z θ) = W θ
    rw [potential_boundary_eq_one hn1 hρ hiso θ, mul_one]
  simp_rw [hinner_eq] at houter_nonpos
  have hint_sg := scaledGauge_integrable hn hiso
  have hW_int : (∫ θ, W θ ∂sphereProb n) = meanGauge K - M := by
    dsimp [W]
    rw [integral_sub hint_sg.1 (hint_sg.2.1.const_mul _), integral_const_mul]
    change meanGauge K - (M / QVal K) * QVal K = meanGauge K - M
    rw [div_mul_cancel₀ _ hQ_pos.ne']
  rw [hW_int] at houter_nonpos
  linarith

/-- For all `n ≥ 3`, `(3 / 2 : ℝ) ≤ (n : ℝ) * betaConst n`, hence `aConst n < AConst n`. -/
private theorem three_halves_le_mul_betaConst {n : ℕ} (hn : 3 ≤ n) :
    (3 / 2 : ℝ) ≤ (n : ℝ) * betaConst n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => omega
    | 3 =>
      rw [Cert.betaConst_three]; norm_num
    | 4 =>
      have h4 : betaConst 4 = (2 / 3 : ℝ) * betaConst 2 := by
        have := Cert.betaConst_add_two (n := 2) (by omega)
        norm_num at this
        exact this
      rw [h4, Cert.betaConst_two]
      have hpi : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have : ((4 : ℕ) : ℝ) * ((2 / 3 : ℝ) * (2 / Real.pi)) = 16 / (3 * Real.pi) := by ring
      rw [this, le_div_iff₀ (by positivity)]
      linarith
    | m + 5 =>
      have hm3 : 3 ≤ m + 3 := by omega
      have hrec := Cert.betaConst_add_two (n := m + 3) (by omega)
      have hprev := ih (m + 3) (by omega) hm3
      rw [show m + 5 = (m + 3) + 2 from rfl, hrec]
      have h1 : (((m + 3 + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) / (((m + 3 : ℕ) : ℝ) + 1) *
          betaConst (m + 3))) =
          (((m + 3 + 2 : ℕ) : ℝ) / (((m + 3 : ℕ) : ℝ) + 1)) *
            (((m + 3 : ℕ) : ℝ) * betaConst (m + 3)) := by ring
      rw [h1]
      have hge1 : (1 : ℝ) ≤ ((m + 3 + 2 : ℕ) : ℝ) / (((m + 3 : ℕ) : ℝ) + 1) := by
        rw [one_le_div (by positivity)]; push_cast; linarith
      nlinarith

theorem prop_3_1_upper_small_proof {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n ≤ 12)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ)
    (hiso : IsIsotropicBody (sublevelBody ρ))
    (hQ : QVal (sublevelBody ρ) ≤ TConst n) :
    meanGauge (sublevelBody ρ) ≤ AConst n := by
  have hn1 : 1 ≤ n := by omega
  have hsmall := Cert.spherical_constants_small hn3 hn12
  have hA_pos : 0 < AConst n := Cert.AConst_pos hn1
  have hT_pos : 0 < TConst n := Cert.TConst_pos n
  have hQ_pos : 0 < QVal (sublevelBody ρ) := eq_iso_pos hn1 hiso
  set d := min (AConst n) ((AConst n / TConst n) ^ (1 / ((n : ℝ) + 1)))
  have hd_pos : 0 < d := lt_min hA_pos (Real.rpow_pos_of_pos (div_pos hA_pos hT_pos) _)
  have hdb : d ≤ (AConst n / QVal (sublevelBody ρ)) ^ (1 / ((n : ℝ) + 1)) := by
    refine le_trans (min_le_right _ _) ?_
    exact Real.rpow_le_rpow (div_nonneg hA_pos.le hT_pos.le)
      (div_le_div_of_nonneg_left hA_pos.le hQ_pos hQ) (by positivity)
  -- Check AConst n / d ≤ (109 / 100)^(1/4)
  have hAd_le : AConst n / d ≤ (109 / 100 : ℝ) ^ ((1 : ℝ) / 4) := by
    rcases le_total (AConst n) ((AConst n / TConst n) ^ (1 / ((n : ℝ) + 1))) with hmin | hmin
    · dsimp [d]; rw [min_eq_left hmin, div_self hA_pos.ne']
      exact Real.one_le_rpow (by norm_num) (by norm_num)
    · dsimp [d]; rw [min_eq_right hmin]
      have hrew : AConst n / (AConst n / TConst n) ^ (1 / ((n : ℝ) + 1)) =
          (TConst n * (AConst n) ^ n) ^ (1 / ((n : ℝ) + 1)) := by
        have hpos1 : 0 < AConst n / (AConst n / TConst n) ^ (1 / ((n : ℝ) + 1)) :=
          div_pos hA_pos (Real.rpow_pos_of_pos (div_pos hA_pos hT_pos) _)
        have hpos2 : 0 < (TConst n * (AConst n) ^ n) ^ (1 / ((n : ℝ) + 1)) :=
          Real.rpow_pos_of_pos (mul_pos hT_pos (pow_pos hA_pos n)) _
        have hpow_eq : (AConst n / (AConst n / TConst n) ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) =
            ((TConst n * (AConst n) ^ n) ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) := by
          rw [div_pow, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, one_div,
            Real.rpow_inv_natCast_pow (div_nonneg hA_pos.le hT_pos.le) (by omega),
            Real.rpow_inv_natCast_pow (mul_nonneg hT_pos.le (pow_nonneg hA_pos.le n)) (by omega),
            pow_succ']
          field_simp [hA_pos.ne', hT_pos.ne']
        exact (pow_left_inj₀ hpos1.le hpos2.le (by omega : n + 1 ≠ 0)).mp hpow_eq
      rw [hrew]
      calc (TConst n * (AConst n) ^ n) ^ (1 / ((n : ℝ) + 1))
          ≤ (109 / 100 : ℝ) ^ (1 / ((n : ℝ) + 1)) :=
            Real.rpow_le_rpow (mul_nonneg hT_pos.le (pow_nonneg hA_pos.le n))
              hsmall.2.1.le (by positivity)
        _ ≤ (109 / 100 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast (show 4 ≤ n + 1 by omega)))
  -- Check hda : aConst n < d
  have hda : aConst n < d := by
    have hnb := three_halves_le_mul_betaConst hn3
    have ha_pos : 0 < aConst n := by unfold aConst; exact Real.sqrt_pos.mpr (by positivity)
    have h1 : (3 / 2 : ℝ) * aConst n ≤ AConst n := by
      unfold AConst; nlinarith
    have h2 : (109 / 100 : ℝ) ^ ((1 : ℝ) / 4) < 3 / 2 := by
      have hpow : ((109 / 100 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 109 / 100)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
    have h3 : AConst n ≤ d * (109 / 100 : ℝ) ^ ((1 : ℝ) / 4) := by
      rwa [div_le_iff₀ hd_pos, mul_comm] at hAd_le
    nlinarith
  -- Check hB4
  have hB4 : bodyRefYExp n hn1 1 (fun t => t ^ 4) / unifIntervalExp (fun t => t ^ 4) ≤
      AConst n * d ^ 3 := by
    rw [Moments.bodyRef_B4 hn3]
    rcases le_total (AConst n) ((AConst n / TConst n) ^ (1 / ((n : ℝ) + 1))) with hmin | hmin
    · dsimp [d]; rw [min_eq_left hmin, show AConst n * (AConst n) ^ 3 = (AConst n) ^ 4 by ring]
      exact pow_le_pow_left₀ (Cert.BConst_pos n).le hsmall.1 4
    · dsimp [d]; rw [min_eq_right hmin]
      have hpow_le : ((BConst n) ^ 4) ^ (n + 1) ≤
          (AConst n * ((AConst n / TConst n) ^ (1 / ((n : ℝ) + 1))) ^ 3) ^ (n + 1) := by
        rw [← pow_mul, mul_pow, pow_right_comm _ 3 (n + 1),
          show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, one_div,
          Real.rpow_inv_natCast_pow (div_nonneg hA_pos.le hT_pos.le) (by omega),
          div_pow]
        have hrew : (AConst n) ^ (n + 1) * ((AConst n) ^ 3 / (TConst n) ^ 3) =
            (AConst n) ^ (n + 4) / (TConst n) ^ 3 := by
          rw [mul_div_assoc', ← pow_add]
        rw [hrew, le_div_iff₀ (pow_pos hT_pos 3)]
        have h94 := hsmall.2.2
        have hA_pow_nn : 0 ≤ (AConst n) ^ (n + 4) := pow_nonneg hA_pos.le _
        nlinarith
      exact le_of_pow_le_pow_left₀ (by omega : n + 1 ≠ 0) (by positivity) hpow_le
  -- Check hq
  have hq : (bodyRefYExp n hn1 1 id / bodyRefDExp n id) * d ^ ((1 / 4 : ℝ) - 1) ≤
      bodyRefYExp n hn1 1 (fun t => t ^ (1 / 4 : ℝ)) /
        bodyRefDExp n (fun t => t ^ (1 / 4 : ℝ)) := by
    rw [Moments.bodyRef_A hn3]
    have hqb := Moments.quarter_power_bound hn3
    have hqb_le : (109 / 100 : ℝ) ^ ((3 : ℝ) / 16) * (AConst n) ^ ((1 : ℝ) / 4) ≤
        bodyRefYExp n hn1 1 (fun t => t ^ (1 / 4 : ℝ)) /
          bodyRefDExp n (fun t => t ^ (1 / 4 : ℝ)) := by
      have h1 := le_trans hqb.1.le hqb.2
      rwa [le_div_iff₀ (Real.rpow_pos_of_pos hA_pos _)] at h1
    refine le_trans ?_ hqb_le
    have hrew : AConst n * d ^ ((1 / 4 : ℝ) - 1) =
        (AConst n / d) ^ ((3 : ℝ) / 4) * (AConst n) ^ ((1 : ℝ) / 4) := by
      have h1 : (AConst n) ^ ((3 : ℝ) / 4) * (AConst n) ^ ((1 : ℝ) / 4) = AConst n := by
        rw [← Real.rpow_add hA_pos]; norm_num
      have h2 : (1 / 4 : ℝ) - 1 = -((3 : ℝ) / 4) := by norm_num
      rw [h2, Real.rpow_neg hd_pos.le, Real.div_rpow hA_pos.le hd_pos.le, div_eq_mul_inv]
      calc AConst n * (d ^ ((3 : ℝ) / 4))⁻¹
          = ((AConst n) ^ ((3 : ℝ) / 4) * (AConst n) ^ ((1 : ℝ) / 4)) * (d ^ ((3 : ℝ) / 4))⁻¹ := by
              rw [h1]
        _ = (AConst n) ^ ((3 : ℝ) / 4) * (d ^ ((3 : ℝ) / 4))⁻¹ * (AConst n) ^ ((1 : ℝ) / 4) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hA_pos.le _)
    calc (AConst n / d) ^ ((3 : ℝ) / 4)
        ≤ ((109 / 100 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (div_nonneg hA_pos.le hd_pos.le) hAd_le (by norm_num)
      _ = (109 / 100 : ℝ) ^ ((3 : ℝ) / 16) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 109 / 100)]; norm_num
  -- Apply Core Lemma with Scalar.lem_2_1_scalar_body_proof
  refine meanGauge_le_of_scalar_bound hn3 hρ hiso hd_pos hA_pos hdb ?_
  filter_upwards [hρ.ae_admissible] with p hp
  exact Scalar.lem_2_1_scalar_body_proof hn3 hiso p.1 hd_pos (min_le_left _ _)
    (by rw [Moments.bodyRef_A hn3]) hB4 hq hda hp

theorem prop_3_1_upper_large_proof {n : ℕ} (hn : 13 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ)
    (hiso : IsIsotropicBody (sublevelBody ρ)) :
    (max (AConst n) (BConst n)) ^ (-(n : ℝ)) ≤ QVal (sublevelBody ρ) := by
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  set M := max (AConst n) (BConst n)
  have hA_pos : 0 < AConst n := Cert.AConst_pos hn1
  have hM_pos : 0 < M := lt_of_lt_of_le hA_pos (le_max_left _ _)
  have hQ_pos : 0 < QVal (sublevelBody ρ) := eq_iso_pos hn1 hiso
  by_contra hlt
  push Not at hlt
  -- M < (M / Q)^{1/(n+1)}
  have hdb : M ≤ (M / QVal (sublevelBody ρ)) ^ (1 / ((n : ℝ) + 1)) := by
    have hpow : M ^ (n + 1) ≤ ((M / QVal (sublevelBody ρ)) ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) := by
      rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, one_div,
        Real.rpow_inv_natCast_pow (div_nonneg hM_pos.le hQ_pos.le) (by omega),
        le_div_iff₀ hQ_pos, pow_succ]
      have hQ_le : QVal (sublevelBody ρ) ≤ (M ^ n)⁻¹ := by
        rw [Real.rpow_neg hM_pos.le, Real.rpow_natCast] at hlt
        exact hlt.le
      have h1 := mul_le_mul_of_nonneg_left hQ_le (pow_nonneg hM_pos.le n)
      rw [mul_inv_cancel₀ (pow_ne_zero n hM_pos.ne')] at h1
      nlinarith
    exact le_of_pow_le_pow_left₀ (by omega : n + 1 ≠ 0) (by positivity) hpow
  have hda : aConst n < M := by
    have hnb := three_halves_le_mul_betaConst hn3
    have ha_pos : 0 < aConst n := by unfold aConst; exact Real.sqrt_pos.mpr (by positivity)
    have h1 : aConst n < AConst n := by unfold AConst; nlinarith
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hB4 : bodyRefYExp n hn1 1 (fun t => t ^ 4) / unifIntervalExp (fun t => t ^ 4) ≤ M * M ^ 3 := by
    rw [Moments.bodyRef_B4 hn3, show M * M ^ 3 = M ^ 4 by ring]
    exact pow_le_pow_left₀ (Cert.BConst_pos n).le (le_max_right _ _) 4
  have hq : (bodyRefYExp n hn1 1 id / bodyRefDExp n id) * M ^ ((1 / 4 : ℝ) - 1) ≤
      bodyRefYExp n hn1 1 (fun t => t ^ (1 / 4 : ℝ)) /
        bodyRefDExp n (fun t => t ^ (1 / 4 : ℝ)) := by
    rw [Moments.bodyRef_A hn3]
    have hqb := Moments.quarter_power_bound hn3
    have hqb_le : (109 / 100 : ℝ) ^ ((3 : ℝ) / 16) * (AConst n) ^ ((1 : ℝ) / 4) ≤
        bodyRefYExp n hn1 1 (fun t => t ^ (1 / 4 : ℝ)) /
          bodyRefDExp n (fun t => t ^ (1 / 4 : ℝ)) := by
      have h1 := le_trans hqb.1.le hqb.2
      rwa [le_div_iff₀ (Real.rpow_pos_of_pos hA_pos _)] at h1
    refine le_trans ?_ hqb_le
    have hM_ge_A : AConst n ≤ M := le_max_left _ _
    have h1 : M ^ ((1 / 4 : ℝ) - 1) ≤ (AConst n) ^ ((1 / 4 : ℝ) - 1) := by
      have hneg : (1 / 4 : ℝ) - 1 = -((3 : ℝ) / 4) := by norm_num
      rw [hneg, Real.rpow_neg hM_pos.le, Real.rpow_neg hA_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos _)
        (Real.rpow_le_rpow hA_pos.le hM_ge_A (by norm_num))
    calc AConst n * M ^ ((1 / 4 : ℝ) - 1)
        ≤ AConst n * (AConst n) ^ ((1 / 4 : ℝ) - 1) := mul_le_mul_of_nonneg_left h1 hA_pos.le
      _ = (AConst n) ^ ((1 : ℝ) / 4) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (AConst n)]
          rw [← Real.rpow_add hA_pos]; norm_num
      _ ≤ (109 / 100 : ℝ) ^ ((3 : ℝ) / 16) * (AConst n) ^ ((1 : ℝ) / 4) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hA_pos.le _)
            (Real.one_le_rpow (by norm_num) (by norm_num))
  have hmean_le : meanGauge (sublevelBody ρ) ≤ M := by
    refine meanGauge_le_of_scalar_bound hn3 hρ hiso hM_pos hM_pos hdb ?_
    filter_upwards [hρ.ae_admissible] with p hp
    exact Scalar.lem_2_1_scalar_body_proof hn3 hiso p.1 hM_pos le_rfl
      (by rw [Moments.bodyRef_A hn3]; exact le_max_left _ _) hB4 hq hda hp
  have hmean_pos : 0 < meanGauge (sublevelBody ρ) := by
    have : IsProbabilityMeasure (sphereProb n) := isProbabilityMeasure_sphereProb hn1
    have ha_pos : 0 < aConst n := by unfold aConst; exact Real.sqrt_pos.mpr (by positivity)
    have hle : aConst n ≤ meanGauge (sublevelBody ρ) := by
      unfold meanGauge
      have := integral_mono (integrable_const (aConst n))
        (scaledGauge_integrable hn3 hiso).1 (fun θ => (scaledGauge_bounds hn3 hiso θ).1)
      simpa using this
    exact lt_of_lt_of_le ha_pos hle
  have hjensen := jensen_Q_meanGauge hn3 hiso
  have hM_le_Q : M ^ (-(n : ℝ)) ≤ QVal (sublevelBody ρ) := by
    refine le_trans ?_ hjensen
    rw [Real.rpow_neg hM_pos.le, Real.rpow_neg hmean_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hmean_pos n) (pow_le_pow_left₀ hmean_pos.le hmean_le n)
  linarith

/-! ## Section 5: High-Dimensional Induction (`n ≥ 13`) and Theorem 1.1 -/

private theorem betaConst_mul_succ : ∀ m : ℕ, 2 ≤ m →
    betaConst m * betaConst (m + 1) = 2 / ((m : ℝ) * Real.pi) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Cert.betaConst_two, Cert.betaConst_three]
    push_cast
    field_simp [Real.pi_pos.ne']
  | succ k hk ih =>
    rw [Cert.betaConst_add_two (by omega : 1 ≤ k)]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc betaConst (k + 1) * ((k : ℝ) / ((k : ℝ) + 1) * betaConst k)
        = ((k : ℝ) / ((k : ℝ) + 1)) * (betaConst k * betaConst (k + 1)) := by ring
      _ = ((k : ℝ) / ((k : ℝ) + 1)) * (2 / ((k : ℝ) * Real.pi)) := by rw [ih]
      _ = 2 / (((k + 1 : ℕ) : ℝ) * Real.pi) := by push_cast; field_simp [hk0, hk1, Real.pi_pos.ne']

private theorem AConst_sq_le_four_div_pi {m : ℕ} (hm : 2 ≤ m) :
    (AConst m) ^ 2 ≤ 4 / Real.pi := by
  -- Using log-convexity of Gamma: Gamma((m+2)/2)^2 ≤ Gamma((m+1)/2) * Gamma((m+3)/2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog : Real.log (Real.Gamma (((m : ℝ) + 2) / 2)) ≤
      (1 / 2 : ℝ) * Real.log (Real.Gamma (((m : ℝ) + 1) / 2)) +
        (1 / 2 : ℝ) * Real.log (Real.Gamma (((m : ℝ) + 3) / 2)) := by
    have hconv := Real.convexOn_log_Gamma.2
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / 2))
      (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < ((m : ℝ) + 3) / 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Function.comp_apply, smul_eq_mul] at hconv
    have hmid : (1 / 2 : ℝ) * (((m : ℝ) + 1) / 2) + (1 / 2 : ℝ) * (((m : ℝ) + 3) / 2) =
        ((m : ℝ) + 2) / 2 := by ring
    rwa [hmid] at hconv
  have hG1 : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (((m : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG3 : 0 < Real.Gamma (((m : ℝ) + 3) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG_sq : (Real.Gamma (((m : ℝ) + 2) / 2)) ^ 2 ≤
      Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 3) / 2) := by
    have h2 : Real.log ((Real.Gamma (((m : ℝ) + 2) / 2)) ^ 2) ≤
        Real.log (Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 3) / 2)) := by
      rw [Real.log_pow, Real.log_mul hG1.ne' hG3.ne']
      push_cast; linarith
    exact (Real.log_le_log_iff (pow_pos hG2 2) (mul_pos hG1 hG3)).mp h2
  have hbeta_le : betaConst (m + 2) ≤ betaConst (m + 1) := by
    unfold betaConst
    have h1 : (((m + 2 : ℕ) : ℝ)) / 2 = ((m : ℝ) + 2) / 2 := by push_cast; ring
    have h2 : (((m + 2 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 3) / 2 := by push_cast; ring
    have h3 : (((m + 1 : ℕ) : ℝ)) / 2 = ((m : ℝ) + 1) / 2 := by push_cast; ring
    have h4 : (((m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 2) / 2 := by push_cast; ring
    rw [h1, h2, h3, h4]
    have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_le_div_iff₀ (mul_pos hsqpi hG3) (mul_pos hsqpi hG2)]
    nlinarith [sq_nonneg (Real.Gamma (((m : ℝ) + 2) / 2))]
  have hmul := mul_le_mul_of_nonneg_left hbeta_le (Cert.betaConst_pos (by omega : 1 ≤ m)).le
  rw [Cert.betaConst_add_two (by omega : 1 ≤ m), betaConst_mul_succ m hm] at hmul
  have hAsq : (AConst m) ^ 2 = (2 * (m : ℝ)) * (betaConst m * ((m : ℝ) / ((m : ℝ) + 1) * betaConst m)) := by
    unfold AConst aConst
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hAsq]
  calc (2 * (m : ℝ)) * (betaConst m * ((m : ℝ) / ((m : ℝ) + 1) * betaConst m))
      ≤ (2 * (m : ℝ)) * (2 / ((m : ℝ) * Real.pi)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 4 / Real.pi := by field_simp [hm_pos.ne', Real.pi_pos.ne']; ring

private theorem log_one_add_ge_div {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).log (fun t ht => by
          change (1 : ℝ) + t ≠ 0; have ht0 : 0 ≤ t := ht; linarith)
      · exact (continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id)
          (fun t ht => by change (2 : ℝ) + t ≠ 0; have ht0 : 0 ≤ t := ht; linarith)
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        have := (hasDerivAt_id' t).const_add (1 : ℝ)
        simpa using this.log (by linarith)
      have h2 : HasDerivAt (fun s : ℝ => 2 * s / (2 + s))
          ((2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t := by
        convert ((hasDerivAt_id' t).const_mul 2).div ((hasDerivAt_id' t).const_add 2) (by linarith) using 1
        ring
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        have := (hasDerivAt_id' t).const_add (1 : ℝ)
        simpa using this.log (by linarith)
      have h2 : HasDerivAt (fun s : ℝ => 2 * s / (2 + s))
          ((2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t := by
        convert ((hasDerivAt_id' t).const_mul 2).div ((hasDerivAt_id' t).const_add 2) (by linarith) using 1
        ring
      have hdf : deriv f t = 1 / (1 + t) - (2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 :=
        (h1.sub h2).deriv
      rw [hdf]
      have heq : 1 / (1 + t) - (2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 =
          t ^ 2 / ((1 + t) * (2 + t) ^ 2) := by
        field_simp [show (1 + t) ≠ 0 by linarith, show (2 + t) ≠ 0 by linarith]
        ring
      rw [heq]
      exact div_nonneg (sq_nonneg t) (by positivity)
  have hle : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private theorem neg_log_one_sub_le {u : ℝ} (hu1 : u < 1) :
    -Real.log (1 - u) ≤ u / (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  rw [← Real.log_inv]
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
  linarith

private theorem TConst_step_ratio {n : ℕ} (hn : 13 ≤ n) :
    TConst (n + 2) / TConst n ≤ (6 / Real.pi) * Real.exp (-(15 / 16 : ℝ)) := by
  have hrat : TConst (n + 2) / TConst n =
      (6 / Real.pi) * (((n : ℝ) + 2) / ((n : ℝ) + 4)) ^ (((n : ℝ) + 2) / 2) := by
    unfold TConst
    rw [Cert.kappa_add_two n]
    have h12 : (0 : ℝ) < 12 := by norm_num
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have hk : kappa n ≠ 0 := (Cert.kappa_pos n).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hcast : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast, show (n : ℝ) + 2 + 2 = (n : ℝ) + 4 by ring]
    rw [Real.div_rpow h12.le hn4.le, Real.div_rpow h12.le hn2.le,
      Real.div_rpow hn2.le hn4.le,
      show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring,
      Real.rpow_add h12, Real.rpow_one,
      Real.rpow_add hn4, Real.rpow_one,
      Real.rpow_add hn2, Real.rpow_one]
    have h12p : (12 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h12 _).ne'
    have hn4p : ((n : ℝ) + 4) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn4 _).ne'
    have hn2p : ((n : ℝ) + 2) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn2 _).ne'
    field_simp [hk, hpi, h12p, hn4p, hn2p, hn2.ne', hn4.ne']
    ring
  rw [hrat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn13 : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := log_one_add_ge_div (x := 2 / ((n : ℝ) + 2)) (by positivity)
  have h1 : 1 + 2 / ((n : ℝ) + 2) = ((n : ℝ) + 4) / ((n : ℝ) + 2) := by
    field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]; ring
  have h2 : 2 * (2 / ((n : ℝ) + 2)) / (2 + 2 / ((n : ℝ) + 2)) = 2 / ((n : ℝ) + 3) := by
    field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity, show ((n : ℝ) + 3) ≠ 0 by positivity]; ring
  rw [h1, h2] at hlog
  have h3 : 15 / 16 ≤ (((n : ℝ) + 2) / 2) * Real.log (((n : ℝ) + 4) / ((n : ℝ) + 2)) := by
    have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) / 2)
    have hsimp : (((n : ℝ) + 2) / 2) * (2 / ((n : ℝ) + 3)) = ((n : ℝ) + 2) / ((n : ℝ) + 3) := by
      field_simp [show ((n : ℝ) + 3) ≠ 0 by positivity]
    rw [hsimp] at hm
    have hfrac : 15 / 16 ≤ ((n : ℝ) + 2) / ((n : ℝ) + 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  rw [Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_le_exp.mpr ?_
  have hinv : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 4)) = -Real.log (((n : ℝ) + 4) / ((n : ℝ) + 2)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]
  linarith

private theorem step_ratio_A {n : ℕ} (hn : 13 ≤ n) :
    (TConst (n + 2) * (AConst (n + 2)) ^ (n + 2)) / (TConst n * (AConst n) ^ n) ≤ 100 / 101 := by
  have hn13 : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT_pos : 0 < TConst n := Cert.TConst_pos n
  have hA_pos : 0 < AConst n := Cert.AConst_pos (by omega)
  have hA2_pos : 0 < AConst (n + 2) := Cert.AConst_pos (by omega)
  have hsplit : (TConst (n + 2) * (AConst (n + 2)) ^ (n + 2)) / (TConst n * (AConst n) ^ n) =
      (TConst (n + 2) / TConst n) * (AConst (n + 2)) ^ 2 * ((AConst (n + 2) / AConst n) ^ 2) ^ ((n : ℝ) / 2) := by
    rw [div_pow, Real.div_rpow (pow_nonneg hA2_pos.le 2) (pow_nonneg hA_pos.le 2),
      ← Real.rpow_natCast (AConst (n + 2)) 2, ← Real.rpow_natCast (AConst n) 2,
      ← Real.rpow_mul hA2_pos.le, ← Real.rpow_mul hA_pos.le,
      show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by norm_num; ring,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, pow_add]
    field_simp [hT_pos.ne', (pow_pos hA_pos n).ne']
  rw [hsplit]
  have hArat_sq : (AConst (n + 2) / AConst n) ^ 2 = (1 - 1 / ((n : ℝ) + 2) ^ 2)⁻¹ := by
    unfold AConst aConst
    rw [Cert.betaConst_add_two (by omega : 1 ≤ n)]
    have hbn : betaConst n ≠ 0 := (Cert.betaConst_pos (by omega)).ne'
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hn3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    have hn2sq : ((n : ℝ) + 2) ^ 2 - 1 ≠ 0 := by nlinarith
    have hcast : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast, show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring]
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show (1 : ℝ) - 1 / ((n : ℝ) + 2) ^ 2 = (((n : ℝ) + 2) ^ 2 - 1) / ((n : ℝ) + 2) ^ 2 by
        field_simp [hn2],
      inv_div]
    field_simp [hbn, hn0, hn1, hn2, hn3, hn2sq]
    ring
  have hApow_le : ((AConst (n + 2) / AConst n) ^ 2) ^ ((n : ℝ) / 2) ≤ Real.exp (13 / 448 : ℝ) := by
    rw [hArat_sq]
    have hu1 : 1 / ((n : ℝ) + 2) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have hpos_inv : 0 < (1 - 1 / ((n : ℝ) + 2) ^ 2)⁻¹ := inv_pos.mpr (sub_pos.mpr hu1)
    rw [Real.rpow_def_of_pos hpos_inv]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_inv]
    have hlog := neg_log_one_sub_le hu1
    have h1 : (1 / ((n : ℝ) + 2) ^ 2) / (1 - 1 / ((n : ℝ) + 2) ^ 2) =
        1 / (((n : ℝ) + 2) ^ 2 - 1) := by
      field_simp [show ((n : ℝ) + 2) ^ 2 ≠ 0 by positivity,
        show ((n : ℝ) + 2) ^ 2 - 1 ≠ 0 by nlinarith]
    rw [h1] at hlog
    have h2 : (-Real.log (1 - 1 / ((n : ℝ) + 2) ^ 2)) * ((n : ℝ) / 2) ≤
        (n : ℝ) / (2 * (((n : ℝ) + 2) ^ 2 - 1)) := by
      have hm := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
      calc (-Real.log (1 - 1 / ((n : ℝ) + 2) ^ 2)) * ((n : ℝ) / 2)
          ≤ (1 / (((n : ℝ) + 2) ^ 2 - 1)) * ((n : ℝ) / 2) := hm
        _ = (n : ℝ) / (2 * (((n : ℝ) + 2) ^ 2 - 1)) := by
            field_simp [show ((n : ℝ) + 2) ^ 2 - 1 ≠ 0 by nlinarith]
    have h3 : (n : ℝ) / (2 * (((n : ℝ) + 2) ^ 2 - 1)) ≤ 13 / 448 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 13 by linarith) (show 0 ≤ 26 * (n : ℝ) - 6 by linarith)]
    linarith
  have hcomb : (TConst (n + 2) / TConst n) * (AConst (n + 2)) ^ 2 *
      ((AConst (n + 2) / AConst n) ^ 2) ^ ((n : ℝ) / 2) ≤
      (24 / Real.pi ^ 2) * Real.exp (-(407 / 448 : ℝ)) := by
    have h1 := TConst_step_ratio hn
    have h2 := AConst_sq_le_four_div_pi (m := n + 2) (by omega)
    have hmul1 : (TConst (n + 2) / TConst n) * (AConst (n + 2)) ^ 2 ≤
        ((6 / Real.pi) * Real.exp (-(15 / 16 : ℝ))) * (4 / Real.pi) :=
      mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    have hmul2 := mul_le_mul hmul1 hApow_le (Real.rpow_nonneg (sq_nonneg _) _) (by positivity)
    calc (TConst (n + 2) / TConst n) * (AConst (n + 2)) ^ 2 *
          ((AConst (n + 2) / AConst n) ^ 2) ^ ((n : ℝ) / 2)
        ≤ ((6 / Real.pi) * Real.exp (-(15 / 16 : ℝ))) * (4 / Real.pi) * Real.exp (13 / 448 : ℝ) := hmul2
      _ = (24 / Real.pi ^ 2) * (Real.exp (-(15 / 16 : ℝ)) * Real.exp (13 / 448 : ℝ)) := by ring
      _ = (24 / Real.pi ^ 2) * Real.exp (-(407 / 448 : ℝ)) := by
          rw [← Real.exp_add]; norm_num
  refine le_trans hcomb ?_
  have hpi : (3.14159 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d6
  have hexp : (∑ i ∈ Finset.range 6, (407 / 448 : ℝ) ^ i / (i.factorial : ℝ)) ≤
      Real.exp (407 / 448 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 6
  have hexp_num : (247 / 100 : ℝ) < Real.exp (407 / 448 : ℝ) := by
    have hsum : (247 / 100 : ℝ) < ∑ i ∈ Finset.range 6, (407 / 448 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h24 : 24 / Real.pi ^ 2 < 24 / (3.14159 : ℝ) ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith [Real.pi_pos])
  have hnum : 24 / (3.14159 : ℝ) ^ 2 ≤ (100 / 101 : ℝ) * (247 / 100 : ℝ) := by norm_num
  nlinarith

private theorem step_ratio_B {n : ℕ} (hn : 13 ≤ n) :
    (TConst (n + 2) * (BConst (n + 2)) ^ (n + 2)) / (TConst n * (BConst n) ^ n) ≤ 100 / 101 := by
  have hT_pos : 0 < TConst n := Cert.TConst_pos n
  have hB_pos : 0 < BConst n := Cert.BConst_pos n
  have hB2_pos : 0 < BConst (n + 2) := Cert.BConst_pos (n + 2)
  have hsplit : (TConst (n + 2) * (BConst (n + 2)) ^ (n + 2)) / (TConst n * (BConst n) ^ n) =
      (TConst (n + 2) / TConst n) *
        ((BConst (n + 2)) ^ 2 * (BConst (n + 2) / BConst n) ^ n) := by
    rw [div_pow, pow_add]
    field_simp [hT_pos.ne', (pow_pos hB_pos n).ne']
  rw [hsplit]
  -- Show (BConst (n+2))^2 * (BConst (n+2) / BConst n)^n ≤ √(5/3)
  have hBfac : (BConst (n + 2)) ^ 2 * (BConst (n + 2) / BConst n) ^ n ≤ Real.sqrt (5 / 3) := by
    have h4 : ((BConst (n + 2)) ^ 2 * (BConst (n + 2) / BConst n) ^ n) ^ 4 ≤ (5 / 3 : ℝ) ^ 2 := by
      have hcast : (((n + 2 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
      have hBn4 : (BConst n) ^ 4 = 5 * ((n : ℝ) + 2) / (3 * ((n : ℝ) + 4)) := by
        rw [Cert.BConst_pow_four]; unfold Cert.B4Rat; push_cast; rfl
      have hBn24 : (BConst (n + 2)) ^ 4 = 5 * ((n : ℝ) + 4) / (3 * ((n : ℝ) + 6)) := by
        rw [Cert.BConst_pow_four]; unfold Cert.B4Rat; push_cast; ring_nf
      rw [mul_pow, pow_right_comm _ 2 4, hBn24,
        pow_right_comm _ n 4, div_pow (BConst (n + 2)) (BConst n) 4, hBn24, hBn4]
      have hdiv_simp : (5 * ((n : ℝ) + 4) / (3 * ((n : ℝ) + 6))) /
          (5 * ((n : ℝ) + 2) / (3 * ((n : ℝ) + 4))) =
          ((n : ℝ) + 4) ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 6)) := by
        field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity, show ((n : ℝ) + 4) ≠ 0 by positivity,
          show ((n : ℝ) + 6) ≠ 0 by positivity]
      rw [hdiv_simp]
      have hrew : (5 * ((n : ℝ) + 4) / (3 * ((n : ℝ) + 6))) ^ 2 *
          (((n : ℝ) + 4) ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 6))) ^ n =
          (5 / 3 : ℝ) ^ 2 *
            ((((n : ℝ) + 4) / ((n : ℝ) + 6)) ^ 2 *
              (((n : ℝ) + 4) ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 6))) ^ n) := by
        rw [show (5 * ((n : ℝ) + 4) / (3 * ((n : ℝ) + 6))) =
            (5 / 3 : ℝ) * (((n : ℝ) + 4) / ((n : ℝ) + 6)) by
              field_simp [show ((n : ℝ) + 6) ≠ 0 by positivity], mul_pow, mul_assoc]
      rw [hrew]
      refine mul_le_of_le_one_right (by norm_num) ?_
      -- Take logs: 2 * log((n+4)/(n+6)) + n * log((n+4)^2/((n+2)(n+6))) ≤ 0
      set r := 2 / ((n : ℝ) + 4)
      have hr_pos : 0 < r := by positivity
      have hr2_lt : r ^ 2 < 1 := by
        dsimp [r]; rw [div_pow, div_lt_one (by positivity)]; nlinarith
      have hlog1 : 2 * Real.log (((n : ℝ) + 4) / ((n : ℝ) + 6)) ≤ -(4 / ((n : ℝ) + 5)) := by
        have h1 : ((n : ℝ) + 4) / ((n : ℝ) + 6) = (1 + r)⁻¹ := by
          dsimp [r]; field_simp [show ((n : ℝ) + 4) ≠ 0 by positivity, show ((n : ℝ) + 6) ≠ 0 by positivity]
          ring
        rw [h1, Real.log_inv]
        have hlb := log_one_add_ge_div hr_pos.le
        have h2 : 2 * r / (2 + r) = 2 / ((n : ℝ) + 5) := by
          dsimp [r]; field_simp [show ((n : ℝ) + 4) ≠ 0 by positivity, show ((n : ℝ) + 5) ≠ 0 by positivity]
          ring
        rw [h2] at hlb
        have h4 : 2 * (2 / ((n : ℝ) + 5)) = 4 / ((n : ℝ) + 5) := by ring
        linarith
      have hr2_eq : 1 - r ^ 2 = (((n : ℝ) + 2) * ((n : ℝ) + 6)) / ((n : ℝ) + 4) ^ 2 := by
        dsimp [r]; field_simp [show ((n : ℝ) + 4) ≠ 0 by positivity]; ring
      have hlog2 : (n : ℝ) * Real.log (((n : ℝ) + 4) ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 6))) ≤
          4 * (n : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 6)) := by
        have h1 : ((n : ℝ) + 4) ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 6)) = (1 - r ^ 2)⁻¹ := by
          rw [hr2_eq, inv_div]
        rw [h1, Real.log_inv]
        have hub := neg_log_one_sub_le hr2_lt
        have h2 : r ^ 2 / (1 - r ^ 2) = 4 / (((n : ℝ) + 2) * ((n : ℝ) + 6)) := by
          rw [hr2_eq]
          dsimp [r]
          field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity, show ((n : ℝ) + 4) ≠ 0 by positivity,
            show ((n : ℝ) + 6) ≠ 0 by positivity]
          ring
        rw [h2] at hub
        have hm := mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg n)
        linarith [show (n : ℝ) * (4 / (((n : ℝ) + 2) * ((n : ℝ) + 6))) =
          4 * (n : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 6)) by ring]
      have hlog_sum : Real.log ((((n : ℝ) + 4) / ((n : ℝ) + 6)) ^ 2 *
          (((n : ℝ) + 4) ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 6))) ^ n) ≤ 0 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        have hfrac : 4 * (n : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 6)) ≤ 4 / ((n : ℝ) + 5) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      rw [← Real.log_one] at hlog_sum
      exact (Real.log_le_log_iff (by positivity) zero_lt_one).mp hlog_sum
    have h4' : ((BConst (n + 2)) ^ 2 * (BConst (n + 2) / BConst n) ^ n) ^ 4 ≤ (Real.sqrt (5 / 3)) ^ 4 := by
      have hsq : (Real.sqrt (5 / 3)) ^ 4 = (5 / 3 : ℝ) ^ 2 := by
        rw [show (Real.sqrt (5 / 3)) ^ 4 = ((Real.sqrt (5 / 3)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by norm_num)]
      rw [hsq]
      exact h4
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.sqrt_nonneg _) h4'
  have hcomb : (TConst (n + 2) / TConst n) *
      ((BConst (n + 2)) ^ 2 * (BConst (n + 2) / BConst n) ^ n) ≤
      (6 / Real.pi) * Real.sqrt (5 / 3) * Real.exp (-(15 / 16 : ℝ)) := by
    have h1 := mul_le_mul (TConst_step_ratio hn) hBfac
      (mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg hB2_pos.le hB_pos.le) n)) (by positivity)
    linarith
  refine le_trans hcomb ?_
  have hpi : (3.14159 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d6
  have hsq53 : Real.sqrt (5 / 3) ≤ 1291 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hexp : (∑ i ∈ Finset.range 6, (15 / 16 : ℝ) ^ i / (i.factorial : ℝ)) ≤
      Real.exp (15 / 16 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 6
  have hexp_num : (255 / 100 : ℝ) < Real.exp (15 / 16 : ℝ) := by
    have hsum : (255 / 100 : ℝ) < ∑ i ∈ Finset.range 6, (15 / 16 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h6pi : 6 / Real.pi < 6 / (3.14159 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  have hprod : (6 / Real.pi) * Real.sqrt (5 / 3) ≤ (6 / (3.14159 : ℝ)) * (1291 / 1000 : ℝ) :=
    mul_le_mul h6pi.le hsq53 (Real.sqrt_nonneg _) (by norm_num)
  have hnum : (6 / (3.14159 : ℝ)) * (1291 / 1000 : ℝ) ≤ (100 / 101 : ℝ) * (255 / 100 : ℝ) := by
    norm_num
  nlinarith

private theorem high_dim_decay : ∀ n : ℕ, 13 ≤ n →
    TConst n * (AConst n) ^ n < (99 / 100 : ℝ) * (100 / 101 : ℝ) ^ ((n - 13) / 2) ∧
    TConst n * (BConst n) ^ n < (99 / 100 : ℝ) * (100 / 101 : ℝ) ^ ((n - 13) / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hbase : n = 13 ∨ n = 14
    · have h0 : (n - 13) / 2 = 0 := by omega
      rw [h0, pow_zero, mul_one]
      exact Cert.spherical_constants_start hbase
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      have hm13 : 13 ≤ m := by omega
      have hprev := ih m (by omega) hm13
      have hdiv : (m + 2 - 13) / 2 = (m - 13) / 2 + 1 := by omega
      rw [hdiv, pow_succ (100 / 101 : ℝ)]
      constructor
      · have hstep := step_ratio_A hm13
        have hpos : 0 < TConst m * (AConst m) ^ m :=
          mul_pos (Cert.TConst_pos m) (pow_pos (Cert.AConst_pos (by omega)) m)
        rw [div_le_iff₀ hpos] at hstep
        have h1 := mul_lt_mul_of_pos_right hprev.1 (by norm_num : (0 : ℝ) < 100 / 101)
        linarith
      · have hstep := step_ratio_B hm13
        have hpos : 0 < TConst m * (BConst m) ^ m :=
          mul_pos (Cert.TConst_pos m) (pow_pos (Cert.BConst_pos m) m)
        rw [div_le_iff₀ hpos] at hstep
        have h1 := mul_lt_mul_of_pos_right hprev.2 (by norm_num : (0 : ℝ) < 100 / 101)
        linarith

theorem thm_1_1_body_large_proof {n : ℕ} (hn : 13 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ) :
    isotropicConstant (sublevelBody ρ) < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨ρ', hρ', hiso, hiso_eq⟩ := Potential.whitening_body hn1 hρ
  rw [← hiso_eq]
  set K' := sublevelBody ρ'
  set M := max (AConst n) (BConst n)
  have hM_pos : 0 < M := lt_of_lt_of_le (Cert.AConst_pos hn1) (le_max_left _ _)
  have hQ_lb : M ^ (-(n : ℝ)) ≤ QVal K' := prop_3_1_upper_large_proof hn ρ' hρ' hiso
  have hdecay := high_dim_decay n hn
  have hTM_lt : TConst n * M ^ n < (99 / 100 : ℝ) * (100 / 101 : ℝ) ^ ((n - 13) / 2) := by
    rcases max_choice (AConst n) (BConst n) with hM | hM <;> (dsimp [M]; rw [hM])
    · exact hdecay.1
    · exact hdecay.2
  have hexp_bound : (99 / 100 : ℝ) * (100 / 101 : ℝ) ^ ((n - 13) / 2) ≤
      Real.exp (-((n : ℝ) * (1 / 1000000 : ℝ))) := by
    have h99 : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 100 : ℝ)); linarith
    have h100 : (100 / 101 : ℝ) ≤ Real.exp (-(1 / 101 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 101 : ℝ)); linarith
    have hpow : (100 / 101 : ℝ) ^ ((n - 13) / 2) ≤
        Real.exp (-(((n - 13) / 2 : ℕ) : ℝ) * (1 / 101 : ℝ)) := by
      calc (100 / 101 : ℝ) ^ ((n - 13) / 2)
          ≤ (Real.exp (-(1 / 101 : ℝ))) ^ ((n - 13) / 2) :=
            pow_le_pow_left₀ (by norm_num) h100 _
        _ = Real.exp (((n - 13) / 2 : ℕ) * (-(1 / 101 : ℝ))) := by
            rw [← Real.exp_natCast_mul]
        _ = Real.exp (-(((n - 13) / 2 : ℕ) : ℝ) * (1 / 101 : ℝ)) := by ring_nf
    calc (99 / 100 : ℝ) * (100 / 101 : ℝ) ^ ((n - 13) / 2)
        ≤ Real.exp (-(1 / 100 : ℝ)) * Real.exp (-(((n - 13) / 2 : ℕ) : ℝ) * (1 / 101 : ℝ)) :=
          mul_le_mul h99 hpow (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-(1 / 100 : ℝ) + -(((n - 13) / 2 : ℕ) : ℝ) * (1 / 101 : ℝ)) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp (-((n : ℝ) * (1 / 1000000 : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hnat : n - 13 ≤ 2 * ((n - 13) / 2) + 1 := by omega
          have hreal : ((n : ℝ) - 13) ≤ 2 * (((n - 13) / 2 : ℕ) : ℝ) + 1 := by
            have h1 : ((n - 13 : ℕ) : ℝ) ≤ 2 * (((n - 13) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
            rw [Nat.cast_sub hn] at h1
            simpa using h1
          have hn13 : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
  have hTM_exp : TConst n * M ^ n < Real.exp (-((n : ℝ) * (1 / 1000000 : ℝ))) :=
    lt_of_lt_of_le hTM_lt hexp_bound
  -- Hence Real.exp (n * 10^{-6}) * TConst n < M^{-n} ≤ QVal K'
  have hQ_gt : Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * TConst n < QVal K' := by
    refine lt_of_lt_of_le ?_ hQ_lb
    rw [Real.rpow_neg hM_pos.le, Real.rpow_natCast, inv_eq_one_div, lt_div_iff₀ (pow_pos hM_pos n)]
    rw [Real.exp_neg] at hTM_exp
    have hmul := mul_lt_mul_of_pos_left hTM_exp (Real.exp_pos ((n : ℝ) * (1 / 1000000 : ℝ)))
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  have hden_pos : 0 < ((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Cert.kappa_pos n)
  have hvol_eq : volume.real K' = (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) * QVal K' := by
    rw [eq_iso_vol hn1 hiso, mul_div_cancel₀ _ hden_pos.ne']
  have hvol_gt : Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * (12 : ℝ) ^ ((n : ℝ) / 2) < volume.real K' := by
    rw [hvol_eq]
    have hmul := mul_lt_mul_of_pos_left hQ_gt hden_pos
    have hsimp : (((n : ℝ) + 2) ^ ((n : ℝ) / 2) * kappa n) *
        (Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * TConst n) =
        (50001 / 50000 : ℝ) * (Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * (12 : ℝ) ^ ((n : ℝ) / 2)) := by
      unfold TConst
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 12) (by positivity)]
      have hk : kappa n ≠ 0 := (Cert.kappa_pos n).ne'
      have hn2 : ((n : ℝ) + 2) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp [hk, hn2]
    rw [hsimp] at hmul
    have hpos : 0 < Real.exp ((n : ℝ) * (1 / 1000000 : ℝ)) * (12 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    linarith
  exact isotropicConstant_lt_of_vol_gt hn1 hiso hvol_gt

end PowersSlicing.Proofs.Spherical
