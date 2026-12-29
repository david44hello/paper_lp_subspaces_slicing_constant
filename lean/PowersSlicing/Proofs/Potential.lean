-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
import PowersSlicing.Witness

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Matrix

namespace PowersSlicing.Proofs.Potential

/-! # Properties of Admissible Functions, Potentials, Bodies, Whitening, and Applications (§1)

Proves:
1. `admissibleFn_convex`, `admissibleFn_mono`, `admissibleFn_div_mono`, `admissibleFn_pos`,
   `admissibleFn_min_le`, and `admissibleFn_le_max`: every admissible `φ` is convex, nondecreasing,
   has `φ(t)/t` nondecreasing on `(0,∞)`, satisfies `0 < φ(t)` for `t > 0`, and obeys
   `min t (t^4) ≤ φ(t) ≤ max t (t^4)`.
2. `potential_continuous`, `potential_nonneg`, `potential_pos_of_ne_zero`, `potential_upper_growth`,
   and `sublevelBody_isBody`: continuity, nonnegativity, positivity away from 0, upper growth, and
   `SymConvexBody (sublevelBody ρ)`.
3. `expDensity_law` and exponential density properties: `expDensity (potential ρ)` is a
   finite-entropy even log-concave probability density with finite second moments and
   positive-definite covariance.
4. `whitening_body` & `whitening_exp`: invariance of the admissible class under `GL_n(ℝ)` and whitening
   to identity covariance while preserving `isotropicConstant` and `entropy - (1/2) log det cov`.
5. `lpSubspace_repr` & `zonoidPolar_repr`: representation of `L_p` subspace unit balls (`1 ≤ p ≤ 4`)
   and polars of centered zonoids as `sublevelBody ρ`.
-/

/-! ### Part 1: Properties of admissible scalar functions -/

private theorem convexOn_Ici_of_convexOn_Ioi {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ici (0 : ℝ)))
    (hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) φ := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases hb.eq_or_lt with rfl | hb'
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl | hx'
  · rcases (show 0 ≤ y from hy).eq_or_lt with rfl | hy'
    · simp only [smul_eq_mul, mul_zero, add_zero]
      have : a * φ 0 + b * φ 0 = (a + b) * φ 0 := by ring
      rw [this, hab, one_mul]
    · have h_ev : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
          φ (a * u + b * y) ≤ a * φ u + b * φ y := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have h := hconv.2 hu hy' ha hb hab
        simpa only [smul_eq_mul] using h
      have h_lhs : Tendsto (fun u : ℝ => φ (a * u + b * y)) (𝓝[>] (0 : ℝ))
          (𝓝 (φ (a * 0 + b * y))) := by
        have hm : Tendsto (fun u : ℝ => a * u + b * y) (𝓝[>] (0 : ℝ))
            (𝓝[Set.Ici (0 : ℝ)] (a * 0 + b * y)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu
            exact add_nonneg (mul_nonneg ha (le_of_lt hu)) (mul_nonneg hb (le_of_lt hy'))
        have hmem : a * 0 + b * y ∈ Set.Ici (0 : ℝ) := by
          simp only [Set.mem_Ici, mul_zero, zero_add]
          exact mul_nonneg hb (le_of_lt hy')
        exact (hcont _ hmem).tendsto.comp hm
      have h_rhs : Tendsto (fun u : ℝ => a * φ u + b * φ y) (𝓝[>] (0 : ℝ))
          (𝓝 (a * φ 0 + b * φ y)) := by
        have hφ0 : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
          (hcont 0 (le_refl (0 : ℝ))).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
        exact (tendsto_const_nhds.mul hφ0).add tendsto_const_nhds
      simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto h_lhs h_rhs h_ev
  · rcases (show 0 ≤ y from hy).eq_or_lt with rfl | hy'
    · have h_ev : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
          φ (a * x + b * u) ≤ a * φ x + b * φ u := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have h := hconv.2 hx' hu ha hb hab
        simpa only [smul_eq_mul] using h
      have h_lhs : Tendsto (fun u : ℝ => φ (a * x + b * u)) (𝓝[>] (0 : ℝ))
          (𝓝 (φ (a * x + b * 0))) := by
        have hm : Tendsto (fun u : ℝ => a * x + b * u) (𝓝[>] (0 : ℝ))
            (𝓝[Set.Ici (0 : ℝ)] (a * x + b * 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu
            exact add_nonneg (mul_nonneg ha (le_of_lt hx')) (mul_nonneg hb (le_of_lt hu))
        have hmem : a * x + b * 0 ∈ Set.Ici (0 : ℝ) := by
          simp only [Set.mem_Ici, mul_zero, add_zero]
          exact mul_nonneg ha (le_of_lt hx')
        exact (hcont _ hmem).tendsto.comp hm
      have h_rhs : Tendsto (fun u : ℝ => a * φ x + b * φ u) (𝓝[>] (0 : ℝ))
          (𝓝 (a * φ x + b * φ 0)) := by
        have hφ0 : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
          (hcont 0 (le_refl (0 : ℝ))).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
        exact tendsto_const_nhds.add (tendsto_const_nhds.mul hφ0)
      simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto h_lhs h_rhs h_ev
    · exact hconv.2 hx' hy' ha hb hab

private theorem monotoneOn_Ici_of_convexOn {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) g)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t) (h0 : g 0 = 0) :
    MonotoneOn g (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rcases (show 0 ≤ y from hy).eq_or_lt with rfl | hy'
  · have hx0 : x = 0 := le_antisymm hxy hx
    rw [hx0]
  · have ha : 0 ≤ x / y := div_nonneg hx hy'.le
    have hb : 0 ≤ 1 - x / y := sub_nonneg.mpr ((div_le_one hy').mpr hxy)
    have hab : x / y + (1 - x / y) = 1 := by ring
    have h := hconv.2 hy (le_refl (0 : ℝ)) ha hb hab
    simp only [smul_eq_mul, mul_zero, add_zero, h0, div_mul_cancel₀ _ hy'.ne'] at h
    have h1 : x / y * g y ≤ 1 * g y :=
      mul_le_mul_of_nonneg_right ((div_le_one hy').mpr hxy) (hnn y hy)
    linarith

theorem admissibleFn_convex {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) φ := by
  rcases hφ with ⟨hcont, hnn, h0, h1, hI | hII⟩
  · rcases hI with ⟨_, w, hw_conv, hw_mono, hw_eq⟩
    refine convexOn_Ici_of_convexOn_Ioi hcont ⟨convex_Ioi 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
    have ht₁_pos : 0 < t₁ := ht₁
    have ht₂_pos : 0 < t₂ := ht₂
    have ht_pos : 0 < a * t₁ + b * t₂ := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using ht₂_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁_pos) (mul_nonneg hb ht₂_pos.le)
    let t := a * t₁ + b * t₂
    let y₁ := -(t₁ ^ (1 / 4 : ℝ))
    let y₂ := -(t₂ ^ (1 / 4 : ℝ))
    have hqtr_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ => u ^ (1 / 4 : ℝ)) :=
      Real.concaveOn_rpow (by norm_num) (by norm_num)
    have hqtr := hqtr_conc.2 ht₁_pos.le ht₂_pos.le ha hb hab
    simp only [smul_eq_mul] at hqtr
    have hy_le : -(t ^ (1 / 4 : ℝ)) ≤ a * y₁ + b * y₂ := by
      dsimp only [t, y₁, y₂]; linarith
    have hy1_neg : y₁ < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos ht₁_pos _)
    have hy2_neg : y₂ < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos ht₂_pos _)
    have hay_neg : a * y₁ + b * y₂ < 0 := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy2_neg
      · nlinarith
    have hdiv_rpow : ∀ u : ℝ, 0 < u → -(u ^ (1 / 4 : ℝ)) / u = -(u ^ (-(3 / 4 : ℝ))) := by
      intro u hu
      rw [neg_div, ← Real.rpow_sub_one hu.ne']
      norm_num
    have hmem1 : -(t ^ (-(3 / 4 : ℝ))) ∈ Set.Iio (0 : ℝ) :=
      neg_lt_zero.mpr (Real.rpow_pos_of_pos ht_pos _)
    have hmem2 : (a * y₁ + b * y₂) / t ∈ Set.Iio (0 : ℝ) :=
      div_neg_of_neg_of_pos hay_neg ht_pos
    have hle_arg : -(t ^ (-(3 / 4 : ℝ))) ≤ (a * y₁ + b * y₂) / t := by
      rw [← hdiv_rpow t ht_pos]
      exact div_le_div_of_nonneg_right hy_le ht_pos.le
    have hstep1 : w (-(t ^ (-(3 / 4 : ℝ)))) ≤ w ((a * y₁ + b * y₂) / t) :=
      hw_mono hmem1 hmem2 hle_arg
    have hsplit : (a * y₁ + b * y₂) / t =
        (a * t₁ / t) * (y₁ / t₁) + (b * t₂ / t) * (y₂ / t₂) := by
      field_simp [ht_pos.ne', ht₁_pos.ne', ht₂_pos.ne']
    have hw_a : 0 ≤ a * t₁ / t := div_nonneg (mul_nonneg ha ht₁_pos.le) ht_pos.le
    have hw_b : 0 ≤ b * t₂ / t := div_nonneg (mul_nonneg hb ht₂_pos.le) ht_pos.le
    have hw_ab : a * t₁ / t + b * t₂ / t = 1 := by
      dsimp only [t]
      field_simp [ht_pos.ne']
    have hstep2 : w ((a * y₁ + b * y₂) / t) ≤
        (a * t₁ / t) * w (y₁ / t₁) + (b * t₂ / t) * w (y₂ / t₂) := by
      rw [hsplit]
      have h := hw_conv.2 (div_neg_of_neg_of_pos hy1_neg ht₁_pos)
        (div_neg_of_neg_of_pos hy2_neg ht₂_pos) hw_a hw_b hw_ab
      simpa only [smul_eq_mul] using h
    have hcomb := hstep1.trans hstep2
    have hmul := mul_le_mul_of_nonneg_left hcomb ht_pos.le
    have hlhs : t * w (-(t ^ (-(3 / 4 : ℝ)))) = φ t := by
      rw [← hw_eq t ht_pos, mul_div_cancel₀ _ ht_pos.ne']
    have hrhs : t * ((a * t₁ / t) * w (y₁ / t₁) + (b * t₂ / t) * w (y₂ / t₂)) =
        a * φ t₁ + b * φ t₂ := by
      have h1' : y₁ / t₁ = -(t₁ ^ (-(3 / 4 : ℝ))) := hdiv_rpow t₁ ht₁_pos
      have h2' : y₂ / t₂ = -(t₂ ^ (-(3 / 4 : ℝ))) := hdiv_rpow t₂ ht₂_pos
      rw [h1', h2', ← hw_eq t₁ ht₁_pos, ← hw_eq t₂ ht₂_pos]
      field_simp [ht_pos.ne', ht₁_pos.ne', ht₂_pos.ne']
      exact mul_div_cancel_left₀ _ ht_pos.ne'
    rw [hlhs, hrhs] at hmul
    simpa only [smul_eq_mul, t] using hmul
  · rcases hII with ⟨hconv_sqrt, _⟩
    let g : ℝ → ℝ := fun s => φ (Real.sqrt s)
    have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
      monotoneOn_Ici_of_convexOn hconv_sqrt (fun s _ => hnn _ (Real.sqrt_nonneg s))
        (by simp [g, h0])
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    have hsm : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
    have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      have h0' : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      nlinarith
    have h1' : φ (a * x + b * y) = g ((a * x + b * y) ^ 2) := by
      simp [g, Real.sqrt_sq hsm]
    have h2' : g ((a * x + b * y) ^ 2) ≤ g (a * x ^ 2 + b * y ^ 2) :=
      hg_mono (sq_nonneg _) (add_nonneg (mul_nonneg ha (sq_nonneg x)) (mul_nonneg hb (sq_nonneg y))) hsq
    have h3' := hconv_sqrt.2 (sq_nonneg x) (sq_nonneg y) ha hb hab
    simp only [smul_eq_mul, Real.sqrt_sq hx', Real.sqrt_sq hy'] at h3' ⊢
    calc φ (a * x + b * y) = g ((a * x + b * y) ^ 2) := h1'
      _ ≤ g (a * x ^ 2 + b * y ^ 2) := h2'
      _ ≤ a * φ x + b * φ y := h3'

theorem admissibleFn_mono {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    MonotoneOn φ (Set.Ici (0 : ℝ)) :=
  monotoneOn_Ici_of_convexOn (admissibleFn_convex hφ) hφ.2.1 hφ.2.2.1

theorem admissibleFn_div_mono {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    MonotoneOn (fun t => φ t / t) (Set.Ioi (0 : ℝ)) := by
  have hconv := admissibleFn_convex hφ
  have h0 := hφ.2.2.1
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁' : 0 < t₁ := ht₁
  have ht₂' : 0 < t₂ := ht₂
  have ha : 0 ≤ t₁ / t₂ := div_nonneg ht₁'.le ht₂'.le
  have hb : 0 ≤ 1 - t₁ / t₂ := sub_nonneg.mpr ((div_le_one ht₂').mpr hle)
  have hab : t₁ / t₂ + (1 - t₁ / t₂) = 1 := by ring
  have h := hconv.2 ht₂'.le (le_refl (0 : ℝ)) ha hb hab
  simp only [smul_eq_mul, mul_zero, add_zero, h0, div_mul_cancel₀ _ ht₂'.ne'] at h
  dsimp only
  rw [div_le_div_iff₀ ht₁' ht₂']
  have hmul := mul_le_mul_of_nonneg_right h ht₂'.le
  have hrhs : t₁ / t₂ * φ t₂ * t₂ = φ t₂ * t₁ := by field_simp [ht₂'.ne']
  linarith

private theorem admissibleFn_bounds_pos {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) {t : ℝ} (ht : 0 < t) :
    (t ≤ 1 → t ^ 4 ≤ φ t ∧ φ t ≤ t) ∧ (1 ≤ t → t ≤ φ t ∧ φ t ≤ t ^ 4) := by
  have hdiv := admissibleFn_div_mono hφ
  have h0 := hφ.2.2.1
  have h1 := hφ.2.2.2.1
  have hle_t : t ≤ 1 → φ t ≤ t := fun ht1 => by
    have h := hdiv ht (Set.mem_Ioi.mpr one_pos) ht1
    dsimp only at h
    rw [h1, div_one] at h
    exact (div_le_one ht).mp h
  have ht_le : 1 ≤ t → t ≤ φ t := fun ht1 => by
    have h := hdiv (Set.mem_Ioi.mpr one_pos) ht ht1
    dsimp only at h
    rw [h1, div_one] at h
    exact (one_le_div ht).mp h
  have hpow : (t ≤ 1 → t ^ 4 ≤ φ t) ∧ (1 ≤ t → φ t ≤ t ^ 4) := by
    rcases hφ.2.2.2.2 with ⟨hconc, _⟩ | ⟨_, hconc⟩
    · constructor
      · intro ht1
        have ht2_le : t ^ 2 ≤ 1 := by nlinarith
        have h := hconc.2 (Set.mem_Ici.mpr zero_le_one) (le_refl (0 : ℝ))
          (sq_nonneg t) (sub_nonneg.mpr ht2_le) (by ring)
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.sqrt_one, Real.sqrt_zero,
          h1, h0, Real.sqrt_sq ht.le] at h
        have h42 : t ^ 4 ≤ t ^ 2 := by
          have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
          nlinarith [sq_nonneg t]
        linarith
      · intro ht1
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
        have ht2_ge : 1 ≤ t ^ 2 := by nlinarith
        have h := hconc.2 (sq_nonneg t) (le_refl (0 : ℝ))
          (inv_nonneg.mpr ht2_pos.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht2_ge)) (by ring)
        simp only [smul_eq_mul, mul_zero, add_zero, Real.sqrt_zero, h0,
          inv_mul_cancel₀ ht2_pos.ne', Real.sqrt_one, h1, Real.sqrt_sq ht.le] at h
        have hle2 : φ t ≤ t ^ 2 := by
          have := mul_le_mul_of_nonneg_left h ht2_pos.le
          rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ ht2_pos.ne', one_mul] at this
        have h24 : t ^ 2 ≤ t ^ 4 := by
          have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
          nlinarith
        linarith
    · constructor
      · intro ht1
        have ht4_le : t ^ 4 ≤ 1 := by
          have ht2 : t ^ 2 ≤ 1 := by nlinarith
          have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
          nlinarith [sq_nonneg t]
        have h := hconc.2 (Set.mem_Ici.mpr zero_le_one) (le_refl (0 : ℝ))
          (by positivity : 0 ≤ t ^ 4) (sub_nonneg.mpr ht4_le) (by ring)
        have hqtr : (t ^ 4) ^ (1 / 4 : ℝ) = t := by
          rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht.le]
          norm_num
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.one_rpow,
          Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), h1, h0, hqtr] at h
        linarith
      · intro ht1
        have ht4_pos : 0 < t ^ 4 := pow_pos ht 4
        have ht4_ge : 1 ≤ t ^ 4 := one_le_pow₀ ht1
        have h := hconc.2 (by positivity : 0 ≤ t ^ 4) (le_refl (0 : ℝ))
          (inv_nonneg.mpr ht4_pos.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht4_ge)) (by ring)
        have hqtr : (t ^ 4) ^ (1 / 4 : ℝ) = t := by
          rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht.le]
          norm_num
        simp only [smul_eq_mul, mul_zero, add_zero,
          Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), h0,
          inv_mul_cancel₀ ht4_pos.ne', Real.one_rpow, h1, hqtr] at h
        have := mul_le_mul_of_nonneg_left h ht4_pos.le
        rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ ht4_pos.ne', one_mul] at this
  exact ⟨fun ht1 => ⟨hpow.1 ht1, hle_t ht1⟩, fun ht1 => ⟨ht_le ht1, hpow.2 ht1⟩⟩

theorem admissibleFn_pos {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) {t : ℝ} (ht : 0 < t) :
    0 < φ t := by
  have hb := admissibleFn_bounds_pos hφ ht
  rcases le_total t 1 with h1 | h1
  · exact lt_of_lt_of_le (pow_pos ht 4) (hb.1 h1).1
  · exact lt_of_lt_of_le ht (hb.2 h1).1

theorem admissibleFn_le_max {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) {t : ℝ} (ht : 0 ≤ t) :
    φ t ≤ max t (t ^ 4) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [hφ.2.2.1]
  · have hb := admissibleFn_bounds_pos hφ ht'
    rcases le_total t 1 with h1 | h1
    · exact (hb.1 h1).2.trans (le_max_left _ _)
    · exact (hb.2 h1).2.trans (le_max_right _ _)

theorem admissibleFn_min_le {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) {t : ℝ} (ht : 0 ≤ t) :
    min t (t ^ 4) ≤ φ t := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [hφ.2.2.1]
  · have hb := admissibleFn_bounds_pos hφ ht'
    rcases le_total t 1 with h1 | h1
    · exact (min_le_right _ _).trans (hb.1 h1).1
    · exact (min_le_left _ _).trans (hb.2 h1).1

/-! ### Helper geometry lemmas for `Vec n`, `innerVec`, `normVec`, `UnitSphere n` -/

private theorem sqNormVec_nonneg {n : ℕ} (x : Vec n) : 0 ≤ sqNormVec x := by
  unfold sqNormVec innerVec
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem normVec_nonneg {n : ℕ} (x : Vec n) : 0 ≤ normVec x :=
  Real.sqrt_nonneg _

private theorem normVec_sq {n : ℕ} (x : Vec n) : (normVec x) ^ 2 = sqNormVec x :=
  Real.sq_sqrt (sqNormVec_nonneg x)

private theorem sqNormVec_eq_zero_iff {n : ℕ} (x : Vec n) : sqNormVec x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hle : x i * x i ≤ sqNormVec x :=
      Finset.single_le_sum (f := fun j : Fin n => x j * x j)
        (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have h0 : x i * x i = 0 := le_antisymm (hle.trans h.le) (mul_self_nonneg (x i))
    exact mul_self_eq_zero.mp h0
  · rintro rfl
    simp [sqNormVec, innerVec]

private theorem normVec_eq_zero_iff {n : ℕ} (x : Vec n) : normVec x = 0 ↔ x = 0 := by
  rw [normVec, Real.sqrt_eq_zero (sqNormVec_nonneg x), sqNormVec_eq_zero_iff]

private theorem normVec_pos_iff {n : ℕ} (x : Vec n) : 0 < normVec x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (normVec_nonneg x), ne_comm, ne_eq, normVec_eq_zero_iff]

private theorem normVec_smul {n : ℕ} (c : ℝ) (x : Vec n) :
    normVec (c • x) = |c| * normVec x := by
  unfold normVec sqNormVec innerVec
  have h : (∑ i : Fin n, (c • x) i * (c • x) i) = c ^ 2 * ∑ i : Fin n, x i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem innerVec_comm {n : ℕ} (x y : Vec n) : innerVec x y = innerVec y x := by
  unfold innerVec
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem innerVec_add_right {n : ℕ} (u x y : Vec n) :
    innerVec u (x + y) = innerVec u x + innerVec u y := by
  unfold innerVec
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_add]

private theorem innerVec_smul_right {n : ℕ} (u x : Vec n) (c : ℝ) :
    innerVec u (c • x) = c * innerVec u x := by
  unfold innerVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem innerVec_smul_left {n : ℕ} (u x : Vec n) (c : ℝ) :
    innerVec (c • u) x = c * innerVec u x := by
  rw [innerVec_comm, innerVec_smul_right, innerVec_comm]

private theorem innerVec_neg_right {n : ℕ} (u x : Vec n) :
    innerVec u (-x) = -innerVec u x := by
  simpa using innerVec_smul_right u x (-1)

private theorem abs_innerVec_le {n : ℕ} (x y : Vec n) :
    |innerVec x y| ≤ normVec x * normVec y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x y
  have hsq : (innerVec x y) ^ 2 ≤ sqNormVec x * sqNormVec y := by
    simpa only [innerVec, sqNormVec, sq] using hcs
  exact le_of_sq_le_sq (by rw [sq_abs, mul_pow, normVec_sq, normVec_sq]; exact hsq)
    (mul_nonneg (normVec_nonneg x) (normVec_nonneg y))

private theorem abs_innerVec_le_normVec {n : ℕ} (u : UnitSphere n) (z : Vec n) :
    |innerVec u.1 z| ≤ normVec z := by
  have h := abs_innerVec_le u.1 z
  have hu : normVec u.1 = 1 := by simp [normVec, sqNormVec, u.2]
  rwa [hu, one_mul] at h

private theorem abs_coord_le_normVec {n : ℕ} (x : Vec n) (i : Fin n) :
    |x i| ≤ normVec x := by
  have hle : (x i) ^ 2 ≤ sqNormVec x := by
    simpa only [sqNormVec, innerVec, sq] using
      Finset.single_le_sum (f := fun j : Fin n => x j * x j)
        (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

private theorem norm_le_normVec {n : ℕ} (x : Vec n) : ‖x‖ ≤ normVec x := by
  rw [pi_norm_le_iff_of_nonneg (normVec_nonneg x)]
  intro i
  simpa only [Real.norm_eq_abs] using abs_coord_le_normVec x i

private theorem normVec_le_sqrt_mul_norm {n : ℕ} (x : Vec n) :
    normVec x ≤ Real.sqrt (n : ℝ) * ‖x‖ := by
  have hsq : sqNormVec x ≤ (n : ℝ) * ‖x‖ ^ 2 := by
    calc sqNormVec x = ∑ i : Fin n, (x i) ^ 2 := by
          simp [sqNormVec, innerVec, sq]
      _ ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
          nlinarith [sq_abs (x i), abs_nonneg (x i)]
      _ = (n : ℝ) * ‖x‖ ^ 2 := by simp
  calc normVec x = Real.sqrt (sqNormVec x) := rfl
    _ ≤ Real.sqrt ((n : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (n : ℝ) * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg x)]

private theorem sum_abs_le_sqrt_mul_normVec {n : ℕ} (x : Vec n) :
    (∑ i : Fin n, |x i|) ≤ Real.sqrt (n : ℝ) * normVec x := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => |x i|) (fun _ => (1 : ℝ))
  have hsq : (∑ i : Fin n, |x i|) ^ 2 ≤ sqNormVec x * (n : ℝ) := by
    simpa [sqNormVec, innerVec, sq] using hcs
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg (x i))]
  calc Real.sqrt ((∑ i : Fin n, |x i|) ^ 2)
      ≤ Real.sqrt (sqNormVec x * (n : ℝ)) := Real.sqrt_le_sqrt hsq
    _ = normVec x * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (sqNormVec_nonneg x), normVec]
    _ = Real.sqrt (n : ℝ) * normVec x := mul_comm _ _

private theorem normVec_le_sum_abs {n : ℕ} (x : Vec n) :
    normVec x ≤ ∑ i : Fin n, |x i| := by
  have hsq : sqNormVec x ≤ (∑ i : Fin n, |x i|) ^ 2 := by
    calc sqNormVec x = ∑ i : Fin n, |x i| ^ 2 := by
          simp [sqNormVec, innerVec, sq]
      _ ≤ (∑ i : Fin n, |x i|) ^ 2 := by
          exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg (x i))
  calc normVec x = Real.sqrt (sqNormVec x) := rfl
    _ ≤ Real.sqrt ((∑ i : Fin n, |x i|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ i : Fin n, |x i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg (x i))

private theorem continuous_innerVec {n : ℕ} :
    Continuous (fun p : Vec n × Vec n => innerVec p.1 p.2) := by
  unfold innerVec
  fun_prop

private theorem continuous_sqNormVec {n : ℕ} : Continuous (sqNormVec (n := n)) := by
  unfold sqNormVec innerVec
  fun_prop

private theorem continuous_normVec {n : ℕ} : Continuous (normVec (n := n)) :=
  Real.continuous_sqrt.comp continuous_sqNormVec

private theorem isCompact_unitSphere (n : ℕ) : IsCompact (Set.univ : Set (UnitSphere n)) := by
  have hclosed : IsClosed {u : Vec n | innerVec u u = 1} :=
    isClosed_eq continuous_sqNormVec continuous_const
  have hsub : {u : Vec n | innerVec u u = 1} ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
    intro u hu i _
    have hi : |u i| ≤ normVec u := abs_coord_le_normVec u i
    have hnu : normVec u = 1 := by
      have hu' : innerVec u u = 1 := hu
      simp [normVec, sqNormVec, hu']
    rw [hnu] at hi
    exact abs_le.mp hi
  have hcomp : IsCompact {u : Vec n | innerVec u u = 1} :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  exact isCompact_iff_isCompact_univ.mp hcomp

private instance compactSpace_unitSphere (n : ℕ) : CompactSpace (UnitSphere n) :=
  ⟨isCompact_unitSphere n⟩

private theorem continuous_potential_integrand {n : ℕ} (z : Vec n) :
    Continuous (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 z|) := by
  have : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  unfold evalNonneg
  have h1 : Continuous (fun p : PairSpace n =>
      (⟨max |innerVec p.1.1 z| 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
    Continuous.subtype_mk
      (((continuous_innerVec.comp
          ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_const)).abs).max
        continuous_const) _
  exact continuous_eval.comp (continuous_snd.prodMk h1)

/-! ### Part 2: Potential properties and `sublevelBody_isBody` -/

private theorem potential_integrand_bound {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) (z : Vec n) :
    ∀ᵐ p ∂ρ, 0 ≤ evalNonneg p.2 |innerVec p.1.1 z| ∧
      evalNonneg p.2 |innerVec p.1.1 z| ≤ normVec z + (normVec z) ^ 4 := by
  filter_upwards [hρ.ae_admissible] with p hp
  have h1 : 0 ≤ evalNonneg p.2 |innerVec p.1.1 z| := hp.2.1 _ (abs_nonneg _)
  have h2 : evalNonneg p.2 |innerVec p.1.1 z| ≤
      max |innerVec p.1.1 z| (|innerVec p.1.1 z| ^ 4) :=
    admissibleFn_le_max hp (abs_nonneg _)
  have habs : |innerVec p.1.1 z| ≤ normVec z := abs_innerVec_le_normVec p.1 z
  have hpow : |innerVec p.1.1 z| ^ 4 ≤ (normVec z) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 4
  have hmax : max |innerVec p.1.1 z| (|innerVec p.1.1 z| ^ 4) ≤ normVec z + (normVec z) ^ 4 :=
    max_le (le_add_of_le_of_nonneg habs (by positivity))
      (le_add_of_nonneg_of_le (normVec_nonneg z) hpow)
  exact ⟨h1, h2.trans hmax⟩

private theorem potential_integrand_integrable {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) (z : Vec n) :
    Integrable (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 z|) ρ := by
  have := hρ.isFinite
  refine (integrable_const (normVec z + (normVec z) ^ 4)).mono'
    (continuous_potential_integrand z).aestronglyMeasurable ?_
  filter_upwards [potential_integrand_bound hρ z] with p ⟨h1, h2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2

theorem potential_continuous {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    Continuous (potential ρ) := by
  have := hρ.isFinite
  rw [continuous_iff_continuousAt]
  intro z₀
  let R : ℝ := Real.sqrt (n : ℝ) * (‖z₀‖ + 1)
  have hR_nn : 0 ≤ R := by positivity
  refine continuousAt_of_dominated
    (F := fun (z : Vec n) (p : PairSpace n) => evalNonneg p.2 |innerVec p.1.1 z|)
    (bound := fun _ => R + R ^ 4) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun z =>
      (continuous_potential_integrand z).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    have hnorm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := Metric.mem_ball.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    have hnz : normVec z ≤ R :=
      (normVec_le_sqrt_mul_norm z).trans
        (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    filter_upwards [potential_integrand_bound hρ z] with p ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    have hpow : (normVec z) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (normVec_nonneg z) hnz 4
    linarith
  · refine Filter.Eventually.of_forall fun p => ?_
    have hc : Continuous (fun z : Vec n => evalNonneg p.2 |innerVec p.1.1 z|) := by
      unfold evalNonneg
      have h1 : Continuous (fun z : Vec n =>
          (⟨max |innerVec p.1.1 z| 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
        Continuous.subtype_mk
          (((continuous_innerVec.comp (continuous_const.prodMk continuous_id)).abs).max
            continuous_const) _
      exact p.2.continuous.comp h1
    exact hc.continuousAt

theorem potential_nonneg {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) (z : Vec n) :
    0 ≤ potential ρ z := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hρ.ae_admissible] with p hp
  exact hp.2.1 _ (abs_nonneg _)

private theorem potential_zero {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    potential ρ 0 = 0 := by
  unfold potential
  have h : (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 0|) =ᵐ[ρ] fun _ => (0 : ℝ) := by
    filter_upwards [hρ.ae_admissible] with p hp
    have hz : innerVec p.1.1 (0 : Vec n) = 0 := by simp [innerVec]
    rw [hz, abs_zero, hp.2.2.1]
  rw [integral_congr_ae h, integral_zero]

private theorem potential_neg {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (z : Vec n) :
    potential ρ (-z) = potential ρ z := by
  unfold potential
  congr 1; funext p
  rw [innerVec_neg_right, abs_neg]

private theorem potential_convex {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    ConvexOn ℝ Set.univ (potential ρ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : potential ρ (a • x + b • y) ≤
      ∫ p, (a * evalNonneg p.2 |innerVec p.1.1 x| + b * evalNonneg p.2 |innerVec p.1.1 y|) ∂ρ := by
    refine integral_mono_ae (potential_integrand_integrable hρ _)
      (((potential_integrand_integrable hρ x).const_mul a).add
        ((potential_integrand_integrable hρ y).const_mul b)) ?_
    filter_upwards [hρ.ae_admissible] with p hp
    have htri : |innerVec p.1.1 (a • x + b • y)| ≤
        a * |innerVec p.1.1 x| + b * |innerVec p.1.1 y| := by
      rw [innerVec_add_right, innerVec_smul_right, innerVec_smul_right]
      calc |a * innerVec p.1.1 x + b * innerVec p.1.1 y|
          ≤ |a * innerVec p.1.1 x| + |b * innerVec p.1.1 y| := abs_add_le _ _
        _ = a * |innerVec p.1.1 x| + b * |innerVec p.1.1 y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmono := admissibleFn_mono hp (abs_nonneg _)
      (add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))) htri
    have hconv := (admissibleFn_convex hp).2 (abs_nonneg (innerVec p.1.1 x))
      (abs_nonneg (innerVec p.1.1 y)) ha hb hab
    simp only [smul_eq_mul] at hconv
    exact hmono.trans hconv
  rw [integral_add ((potential_integrand_integrable hρ x).const_mul a)
      ((potential_integrand_integrable hρ y).const_mul b),
    integral_const_mul, integral_const_mul] at h1
  simpa only [smul_eq_mul, potential] using h1

theorem potential_pos_of_ne_zero {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) {z : Vec n} (hz : z ≠ 0) :
    0 < potential ρ z := by
  have hnn := potential_nonneg hρ z
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
  have h_ae_zero : (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 z|) =ᵐ[ρ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (potential_integrand_integrable hρ z)).mp h0
    filter_upwards [hρ.ae_admissible] with p hp
    exact hp.2.1 _ (abs_nonneg _)
  let U : Set (UnitSphere n) := {u | innerVec u.1 z ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_innerVec.comp (continuous_subtypeVal.prodMk continuous_const))
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_nonempty : (U ∩ (Measure.map Prod.fst ρ).support).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    let L : Vec n →ₗ[ℝ] ℝ :=
      { toFun := fun v => innerVec v z
        map_add' := fun v w => by rw [innerVec_comm, innerVec_add_right, innerVec_comm, innerVec_comm z w]
        map_smul' := fun c v => by simp [innerVec_smul_left] }
    have hsub : {u : Vec n | ∃ h : innerVec u u = 1,
        (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ).support} ⊆ LinearMap.ker L := by
      rintro u ⟨hu, hsupp⟩
      change innerVec u z = 0
      by_contra hne
      have hmem : (⟨u, hu⟩ : UnitSphere n) ∈ U ∩ (Measure.map Prod.fst ρ).support :=
        ⟨hne, hsupp⟩
      rw [hemp] at hmem
      exact hmem
    have htop : (⊤ : Submodule ℝ (Vec n)) ≤ LinearMap.ker L := by
      rw [← hρ.support_spans]
      exact Submodule.span_le.mpr hsub
    have hz_ker : z ∈ LinearMap.ker L := htop trivial
    have hsq0 : sqNormVec z = 0 := hz_ker
    exact hz ((sqNormVec_eq_zero_iff z).mp hsq0)
  rcases hU_nonempty with ⟨u₀, hu₀_U, hu₀_supp⟩
  have hpos_map : 0 < (Measure.map Prod.fst ρ) U :=
    (Measure.mem_support_iff_forall u₀).mp hu₀_supp U (hU_open.mem_nhds hu₀_U)
  rw [Measure.map_apply continuous_fst.measurable hU_meas] at hpos_map
  have hnull : ρ (Prod.fst ⁻¹' U) = 0 := by
    change ρ {p : PairSpace n | ¬ (innerVec p.1.1 z = 0)} = 0
    rw [← MeasureTheory.ae_iff]
    filter_upwards [hρ.ae_admissible, h_ae_zero] with p hp hp0
    by_contra hne
    have hpos := admissibleFn_pos hp (abs_pos.mpr hne)
    exact hpos.ne' hp0
  exact hpos_map.ne' hnull

theorem potential_upper_growth {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Vec n, potential ρ z ≤ C * (normVec z + (normVec z) ^ 4) := by
  have := hρ.isFinite
  refine ⟨ρ.real Set.univ, ENNReal.toReal_nonneg, fun z => ?_⟩
  unfold potential
  calc ∫ p, evalNonneg p.2 |innerVec p.1.1 z| ∂ρ
      ≤ ∫ _p, (normVec z + (normVec z) ^ 4) ∂ρ := by
        refine integral_mono_ae (potential_integrand_integrable hρ z) (integrable_const _) ?_
        filter_upwards [potential_integrand_bound hρ z] with p hp
        exact hp.2
    _ = ρ.real Set.univ * (normVec z + (normVec z) ^ 4) := by
        rw [integral_const, smul_eq_mul]

private theorem potential_linear_growth {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : Vec n, m * normVec z - m ≤ potential ρ z := by
  have hne : (Set.univ : Set (UnitSphere n)).Nonempty :=
    ⟨stdBasisUnit ⟨0, hn⟩, trivial⟩
  have hc : Continuous (fun u : UnitSphere n => potential ρ u.1) :=
    (potential_continuous hρ).comp continuous_subtypeVal
  obtain ⟨u₀, -, hu₀_min⟩ := (isCompact_unitSphere n).exists_isMinOn hne hc.continuousOn
  have hu₀_ne : u₀.1 ≠ 0 := by
    intro h0
    have h1 := u₀.2
    simp [h0, innerVec] at h1
  let m := potential ρ u₀.1
  have hm_pos : 0 < m := potential_pos_of_ne_zero hρ hu₀_ne
  refine ⟨m, hm_pos, fun z => ?_⟩
  rcases le_or_gt (normVec z) 1 with hle | hgt
  · have hneg : m * normVec z - m ≤ 0 := by nlinarith
    exact hneg.trans (potential_nonneg hρ z)
  · have hr_pos : 0 < normVec z := lt_trans zero_lt_one hgt
    let r := normVec z
    let u : UnitSphere n := ⟨r⁻¹ • z, by
      rw [innerVec_smul_left, innerVec_smul_right]
      have hsq : innerVec z z = r ^ 2 := (normVec_sq z).symm
      rw [hsq]
      field_simp [hr_pos.ne']
      exact div_self hr_pos.ne'⟩
    have hm_le : m ≤ potential ρ u.1 := hu₀_min (Set.mem_univ u)
    have hconv := (potential_convex hρ).2 (Set.mem_univ z) (Set.mem_univ (0 : Vec n))
      (inv_nonneg.mpr hr_pos.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)) (by ring)
    simp only [smul_zero, add_zero, potential_zero hρ] at hconv
    have h1 : m ≤ r⁻¹ * potential ρ z := hm_le.trans (by simpa only [u, smul_eq_mul] using hconv)
    have h2 : m * r ≤ potential ρ z := by
      have := mul_le_mul_of_nonneg_left h1 hr_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, mul_comm] at this
    linarith

theorem sublevelBody_isBody {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    SymConvexBody (sublevelBody ρ) := by
  obtain ⟨m, hm_pos, hlin⟩ := potential_linear_growth hn hρ
  have hcont := potential_continuous hρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · let R := 1 + 1 / m
    have hclosed : IsClosed (sublevelBody ρ) := isClosed_le hcont continuous_const
    have hsub : sublevelBody ρ ⊆ Set.pi Set.univ (fun _ => Set.Icc (-R) R) := by
      intro z hz i _
      have hz' : potential ρ z ≤ 1 := hz
      have h1 : m * normVec z - m ≤ 1 := (hlin z).trans hz'
      have h2 : normVec z ≤ R := by
        dsimp only [R]
        have : m * normVec z ≤ m + 1 := by linarith
        have := (le_div_iff₀ hm_pos).mpr (by linarith : normVec z * m ≤ m + 1)
        calc normVec z ≤ (m + 1) / m := this
          _ = 1 + 1 / m := by field_simp [hm_pos.ne']
      exact abs_le.mp ((abs_coord_le_normVec z i).trans h2)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  · intro x hx y hy a b ha hb hab
    have hx' : potential ρ x ≤ 1 := hx
    have hy' : potential ρ y ≤ 1 := hy
    show potential ρ (a • x + b • y) ≤ 1
    have h := (potential_convex hρ).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h
    nlinarith
  · refine ⟨0, ?_⟩
    have hopen : IsOpen {z : Vec n | potential ρ z < 1} := isOpen_lt hcont continuous_const
    have hsub : {z : Vec n | potential ρ z < 1} ⊆ sublevelBody ρ :=
      fun z (hz : potential ρ z < 1) => le_of_lt hz
    have h0 : (0 : Vec n) ∈ {z : Vec n | potential ρ z < 1} := by
      show potential ρ 0 < 1
      rw [potential_zero hρ]
      exact zero_lt_one
    exact mem_interior.mpr ⟨_, hsub, hopen, h0⟩
  · intro x hx
    show potential ρ (-x) ≤ 1
    rw [potential_neg]
    exact hx

/-! ### Part 3: Exponential density `expDensity_law` -/

private theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-c * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Ioi (0 : ℝ)) volume := by
    refine hIoi.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos ht]
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Iic (0 : ℝ)) volume := by
    have hpre : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Set.Iio (0 : ℝ)) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have h := hmp.integrableOn_comp_preimage (f := fun t : ℝ => Real.exp (-c * |t|))
        (s := Set.Ioi (0 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding
      have heq : (fun t : ℝ => -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext t; simp
      rw [heq] at h
      simpa only [Function.comp_def, abs_neg] using h.mpr h1
    rw [← Set.Iio_union_right (a := (0 : ℝ))]
    exact hpre.union (integrableOn_singleton (hx := by simp))
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

private theorem integrable_exp_neg_mul_normVec {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    Integrable (fun z : Vec n => Real.exp (-m * normVec z)) volume := by
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let c := m / Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := div_pos hm hsqn_pos
  have hprod : Integrable (fun z : Vec n => ∏ i : Fin n, Real.exp (-c * |z i|)) volume := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_abs hc_pos)
  refine hprod.mono' (Real.continuous_exp.comp (continuous_const.mul continuous_normVec)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ i : Fin n, -c * |z i| = -c * ∑ i : Fin n, |z i| := by
    rw [← Finset.mul_sum]
  rw [hsum]
  have hle := sum_abs_le_sqrt_mul_normVec z
  have h1 : c * ∑ i : Fin n, |z i| ≤ m * normVec z := by
    dsimp only [c]
    calc m / Real.sqrt (n : ℝ) * ∑ i : Fin n, |z i|
        ≤ m / Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * normVec z) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hm.le hsqn_pos.le)
      _ = m * normVec z := by field_simp [hsqn_pos.ne']
  linarith

private theorem integrable_normVec_pow_mul_exp_neg_potential {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) (k : ℕ) :
    Integrable (fun z : Vec n => (normVec z) ^ k * Real.exp (-potential ρ z)) volume := by
  obtain ⟨m, hm_pos, hlin⟩ := potential_linear_growth hn hρ
  have hm2 : 0 < m / 2 := half_pos hm_pos
  have hdom : Integrable (fun z : Vec n =>
      (Real.exp m * ((k.factorial : ℝ) / (m / 2) ^ k)) * Real.exp (-(m / 2) * normVec z)) volume :=
    (integrable_exp_neg_mul_normVec hn hm2).const_mul _
  have hcont : Continuous (fun z : Vec n => (normVec z) ^ k * Real.exp (-potential ρ z)) :=
    (continuous_normVec.pow k).mul (Real.continuous_exp.comp (potential_continuous hρ).neg)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hnn : 0 ≤ (normVec z) ^ k * Real.exp (-potential ρ z) :=
    mul_nonneg (pow_nonneg (normVec_nonneg z) k) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hexp1 : Real.exp (-potential ρ z) ≤ Real.exp m * Real.exp (-m * normVec z) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlin z])
  have hpow : (normVec z) ^ k * Real.exp (-(m / 2) * normVec z) ≤
      (k.factorial : ℝ) / (m / 2) ^ k := by
    have hx : 0 ≤ (m / 2) * normVec z := mul_nonneg hm2.le (normVec_nonneg z)
    have hfac := Real.pow_div_factorial_le_exp ((m / 2) * normVec z) hx k
    have hmul := mul_le_mul_of_nonneg_right hfac (Real.exp_pos (-(m / 2) * normVec z)).le
    have hcancel : Real.exp ((m / 2) * normVec z) * Real.exp (-(m / 2) * normVec z) = 1 := by
      rw [← Real.exp_add]
      have : (m / 2) * normVec z + -(m / 2) * normVec z = 0 := by ring
      rw [this, Real.exp_zero]
    rw [hcancel] at hmul
    have hkf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmk : (0 : ℝ) < (m / 2) ^ k := pow_pos hm2 k
    rw [mul_pow, div_mul_eq_mul_div, div_le_one hkf] at hmul
    rw [le_div_iff₀ hmk]
    linarith
  have hsplit : Real.exp (-m * normVec z) =
      Real.exp (-(m / 2) * normVec z) * Real.exp (-(m / 2) * normVec z) := by
    rw [← Real.exp_add]
    congr 1; ring
  calc (normVec z) ^ k * Real.exp (-potential ρ z)
      ≤ (normVec z) ^ k * (Real.exp m * Real.exp (-m * normVec z)) :=
        mul_le_mul_of_nonneg_left hexp1 (pow_nonneg (normVec_nonneg z) k)
    _ = Real.exp m * ((normVec z) ^ k * Real.exp (-(m / 2) * normVec z)) *
          Real.exp (-(m / 2) * normVec z) := by rw [hsplit]; ring
    _ ≤ Real.exp m * ((k.factorial : ℝ) / (m / 2) ^ k) * Real.exp (-(m / 2) * normVec z) := by
        gcongr

private theorem integral_pos_of_continuous_nonneg_pos {n : ℕ}
    {f : Vec n → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) {x₀ : Vec n} (hpos : 0 < f x₀) :
    0 < ∫ x, f x := by
  have hopen : IsOpen {x : Vec n | f x₀ / 2 < f x} :=
    isOpen_lt continuous_const hf_cont
  have hx₀ : x₀ ∈ {x : Vec n | f x₀ / 2 < f x} := by show f x₀ / 2 < f x₀; linarith
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  have hball_vol : 0 < volume.real (Metric.ball x₀ r) := by
    rw [Measure.real, Real.volume_pi_ball x₀ hr_pos]
    exact ENNReal.toReal_pos
      (ENNReal.ofReal_pos.mpr (pow_pos (by linarith) _)).ne' ENNReal.ofReal_ne_top
  have h1 : (f x₀ / 2) * volume.real (Metric.ball x₀ r) ≤ ∫ x in Metric.ball x₀ r, f x := by
    calc (f x₀ / 2) * volume.real (Metric.ball x₀ r)
        = ∫ _x in Metric.ball x₀ r, (f x₀ / 2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball x₀ r, f x := by
          refine setIntegral_mono_on (integrableOn_const (by
            rw [Real.volume_pi_ball x₀ hr_pos]
            exact ENNReal.ofReal_ne_top))
            hf_int.integrableOn measurableSet_ball ?_
          intro x hx
          exact (hball hx).le
  have h2 : ∫ x in Metric.ball x₀ r, f x ≤ ∫ x, f x :=
    setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  exact lt_of_lt_of_le (mul_pos (half_pos hpos) hball_vol) (h1.trans h2)

private theorem mean_eq_zero_of_even {n : ℕ} {f : Vec n → ℝ}
    (heven : ∀ x, f (-x) = f x) :
    Entropy.Affine.mean f = 0 := by
  funext i
  change (∫ x : Vec n, x i * f x) = 0
  have h : (∫ x : Vec n, x i * f x) = ∫ x : Vec n, (-x) i * f (-x) :=
    (integral_neg_eq_self (fun x : Vec n => x i * f x) volume).symm
  have h2 : (∫ x : Vec n, (-x) i * f (-x)) = -(∫ x : Vec n, x i * f x) := by
    simp only [Pi.neg_apply, heven, neg_mul, integral_neg]
  linarith

private theorem expDensity_Z_pos {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    0 < ∫ x, Real.exp (-potential ρ x) := by
  have hint := integrable_normVec_pow_mul_exp_neg_potential hn hρ 0
  simp only [pow_zero, one_mul] at hint
  exact integral_pos_of_continuous_nonneg_pos
    (Real.continuous_exp.comp (potential_continuous hρ).neg)
    (fun x => (Real.exp_pos _).le) hint (x₀ := 0) (Real.exp_pos _)

theorem expDensity_law {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    Entropy.Law volume (expDensity (potential ρ)) ∧
    Entropy.Affine.FiniteSecondMoments (expDensity (potential ρ)) ∧
    (Entropy.Affine.cov (expDensity (potential ρ))).PosDef ∧
    Integrable (fun z => potential ρ z * expDensity (potential ρ) z) volume := by
  let V := potential ρ
  let Z := ∫ x, Real.exp (-V x)
  have hZ_pos : 0 < Z := expDensity_Z_pos hn hρ
  have hExp_int : Integrable (fun z : Vec n => Real.exp (-V z)) volume := by
    simpa only [pow_zero, one_mul] using integrable_normVec_pow_mul_exp_neg_potential hn hρ 0
  have hg_nn : ∀ x, 0 ≤ expDensity V x := fun x => div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hg_pos : ∀ x, 0 < expDensity V x := fun x => div_pos (Real.exp_pos _) hZ_pos
  have hg_int : Integrable (expDensity V) volume := hExp_int.div_const Z
  have hg_mass : (∫ x, expDensity V x) = 1 := by
    unfold expDensity
    rw [integral_div, div_self hZ_pos.ne']
  have hVg_int : Integrable (fun z => V z * expDensity V z) volume := by
    obtain ⟨C, hC_nn, hC_le⟩ := potential_upper_growth hρ
    have h1' : Integrable (fun z : Vec n => normVec z * Real.exp (-V z)) volume := by
      simpa only [pow_one] using integrable_normVec_pow_mul_exp_neg_potential hn hρ 1
    have h4 := integrable_normVec_pow_mul_exp_neg_potential hn hρ 4
    have hdom : Integrable (fun z : Vec n =>
        (C / Z) * (normVec z * Real.exp (-V z) + (normVec z) ^ 4 * Real.exp (-V z))) volume :=
      (h1'.add h4).const_mul (C / Z)
    have hcont : Continuous (fun z => V z * expDensity V z) :=
      (potential_continuous hρ).mul ((Real.continuous_exp.comp (potential_continuous hρ).neg).div_const Z)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ V z * expDensity V z := mul_nonneg (potential_nonneg hρ z) (hg_nn z)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold expDensity
    have hle := hC_le z
    calc V z * (Real.exp (-V z) / Z)
        ≤ (C * (normVec z + (normVec z) ^ 4)) * (Real.exp (-V z) / Z) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg (Real.exp_pos _).le hZ_pos.le)
      _ = C / Z * (normVec z * Real.exp (-V z) + (normVec z) ^ 4 * Real.exp (-V z)) := by ring
  have hlog_int : Integrable (fun z => expDensity V z * Real.log (expDensity V z)) volume := by
    have heq : (fun z => expDensity V z * Real.log (expDensity V z)) =
        fun z => -(V z * expDensity V z) - Real.log Z * expDensity V z := by
      funext z
      unfold expDensity
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
    rw [heq]
    exact hVg_int.neg.sub (hg_int.const_mul (Real.log Z))
  have hLaw : Entropy.Law volume (expDensity V) :=
    ⟨hg_nn, hg_int, hg_mass, hlog_int⟩
  have hFSM : Entropy.Affine.FiniteSecondMoments (expDensity V) := by
    intro i
    have h2 := (integrable_normVec_pow_mul_exp_neg_potential hn hρ 2).div_const Z
    have hcont : Continuous (fun x : Vec n => x i ^ 2 * expDensity V x) :=
      ((continuous_apply i).pow 2).mul
        ((Real.continuous_exp.comp (potential_continuous hρ).neg).div_const Z)
    refine h2.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn x))]
    unfold expDensity
    have hi : x i ^ 2 ≤ (normVec x) ^ 2 := by
      have := abs_coord_le_normVec x i
      nlinarith [sq_abs (x i), abs_nonneg (x i), normVec_nonneg x]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le) hZ_pos.le
  have hmean : Entropy.Affine.mean (expDensity V) = 0 :=
    mean_eq_zero_of_even fun x => by simp [expDensity, V, potential_neg]
  have hPosDef : (Entropy.Affine.cov (expDensity V)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Entropy.Affine.cov, Matrix.of_apply]
      congr 1; funext x; ring
    · intro v hv
      have hquad : star v ⬝ᵥ (Entropy.Affine.cov (expDensity V) *ᵥ v) =
          ∫ x, (innerVec v x) ^ 2 * expDensity V x := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Entropy.Affine.cov, Matrix.of_apply,
          hmean, sub_zero, Finset.mul_sum]
        have hint_ij : ∀ i j, Integrable (fun x : Vec n => v i * (v j * (x i * x j * expDensity V x))) volume :=
          fun i j => ((Entropy.Affine.integrable_coord_mul hLaw hFSM i j).const_mul (v j)).const_mul (v i)
        calc ∑ i : Fin n, ∑ j : Fin n, v i * ((∫ x, x i * x j * expDensity V x) * v j)
            = ∑ i : Fin n, ∑ j : Fin n, ∫ x, v i * (v j * (x i * x j * expDensity V x)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [integral_const_mul, integral_const_mul]; ring
          _ = ∑ i : Fin n, ∫ x, ∑ j : Fin n, v i * (v j * (x i * x j * expDensity V x)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_finsetSum _ fun j _ => hint_ij i j]
          _ = ∫ x, ∑ i : Fin n, ∑ j : Fin n, v i * (v j * (x i * x j * expDensity V x)) := by
              rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
          _ = ∫ x, (innerVec v x) ^ 2 * expDensity V x := by
              congr 1; funext x
              simp only [innerVec, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              ring
      rw [hquad]
      have hcont : Continuous (fun x : Vec n => (innerVec v x) ^ 2 * expDensity V x) :=
        ((continuous_innerVec.comp (continuous_const.prodMk continuous_id)).pow 2).mul
          ((Real.continuous_exp.comp (potential_continuous hρ).neg).div_const Z)
      have hint : Integrable (fun x : Vec n => (innerVec v x) ^ 2 * expDensity V x) volume := by
        have h2 := (integrable_normVec_pow_mul_exp_neg_potential hn hρ 2).div_const Z
        refine (h2.const_mul (sqNormVec v)).mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn x))]
        have hcs := abs_innerVec_le v x
        have hsq : (innerVec v x) ^ 2 ≤ sqNormVec v * (normVec x) ^ 2 := by
          have : (innerVec v x) ^ 2 ≤ (normVec v * normVec x) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
          rwa [mul_pow, normVec_sq] at this
        unfold expDensity
        calc (innerVec v x) ^ 2 * (Real.exp (-V x) / Z)
            ≤ (sqNormVec v * (normVec x) ^ 2) * (Real.exp (-V x) / Z) :=
              mul_le_mul_of_nonneg_right hsq (div_nonneg (Real.exp_pos _).le hZ_pos.le)
          _ = sqNormVec v * ((normVec x) ^ 2 * Real.exp (-V x) / Z) := by ring
      have hv_pos : 0 < (innerVec v v) ^ 2 * expDensity V v := by
        have hvv : 0 < innerVec v v :=
          lt_of_le_of_ne (sqNormVec_nonneg v) (Ne.symm (mt (sqNormVec_eq_zero_iff v).mp hv))
        exact mul_pos (sq_pos_of_pos hvv) (hg_pos v)
      exact integral_pos_of_continuous_nonneg_pos hcont
        (fun x => mul_nonneg (sq_nonneg _) (hg_nn x)) hint hv_pos
  exact ⟨hLaw, hFSM, hPosDef, hVg_int⟩

/-! ### Part 4: Linear pushforward of admissible measures & whitening -/

private theorem admissibleFn_rescale {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) {r : ℝ} (hr : 0 < r) :
    AdmissibleFn (fun t => φ (r * t) / φ r) := by
  have hφr : 0 < φ r := admissibleFn_pos hφ hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hm : MapsTo (fun t : ℝ => r * t) (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
      fun t ht => mul_nonneg hr.le ht
    exact (hφ.1.comp (continuous_const.mul continuous_id).continuousOn hm).div_const (φ r)
  · intro t ht
    exact div_nonneg (hφ.2.1 _ (mul_nonneg hr.le ht)) hφr.le
  · simp [hφ.2.2.1]
  · simp [div_self hφr.ne']
  · rcases hφ.2.2.2.2 with ⟨hconc, w, hw_conv, hw_mono, hw_eq⟩ | ⟨hconv, hconc⟩
    · left
      constructor
      · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
        have hx' : 0 ≤ r ^ 2 * x := mul_nonneg (sq_nonneg r) hx
        have hy' : 0 ≤ r ^ 2 * y := mul_nonneg (sq_nonneg r) hy
        have h := hconc.2 hx' hy' ha hb hab
        simp only [smul_eq_mul] at h ⊢
        have hrt : ∀ u : ℝ, 0 ≤ u → Real.sqrt (r ^ 2 * u) = r * Real.sqrt u := fun u hu => by
          rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
        have hsm : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
        have heq : a * (r ^ 2 * x) + b * (r ^ 2 * y) = r ^ 2 * (a * x + b * y) := by ring
        rw [heq, hrt _ hsm, hrt _ hx, hrt _ hy] at h
        have hdiv := div_le_div_of_nonneg_right h hφr.le
        simpa only [add_div, mul_div_assoc] using hdiv
      · let c := r ^ (-(3 / 4 : ℝ))
        have hc : 0 < c := Real.rpow_pos_of_pos hr _
        refine ⟨fun x => (r / φ r) * w (c * x), ?_, ?_, ?_⟩
        · refine ⟨convex_Iio 0, fun x hx y hy a b ha hb hab => ?_⟩
          have h := hw_conv.2 (mul_neg_of_pos_of_neg hc hx) (mul_neg_of_pos_of_neg hc hy) ha hb hab
          simp only [smul_eq_mul] at h ⊢
          have heq : c * (a * x + b * y) = a * (c * x) + b * (c * y) := by ring
          rw [heq]
          have hmul := mul_le_mul_of_nonneg_left h (div_nonneg hr.le hφr.le)
          linarith
        · intro x hx y hy hxy
          dsimp only
          exact mul_le_mul_of_nonneg_left
            (hw_mono (mul_neg_of_pos_of_neg hc hx) (mul_neg_of_pos_of_neg hc hy)
              (mul_le_mul_of_nonneg_left hxy hc.le))
            (div_nonneg hr.le hφr.le)
        · intro t ht
          dsimp only [c]
          have hrt : 0 < r * t := mul_pos hr ht
          have h1 : φ (r * t) / φ r / t = (r / φ r) * (φ (r * t) / (r * t)) := by
            field_simp [hφr.ne', ht.ne', hr.ne']
          rw [h1, hw_eq (r * t) hrt, Real.mul_rpow hr.le ht.le]
          congr 2; ring
    · right
      constructor
      · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
        have hx' : 0 ≤ r ^ 2 * x := mul_nonneg (sq_nonneg r) hx
        have hy' : 0 ≤ r ^ 2 * y := mul_nonneg (sq_nonneg r) hy
        have h := hconv.2 hx' hy' ha hb hab
        simp only [smul_eq_mul] at h ⊢
        have hrt : ∀ u : ℝ, 0 ≤ u → Real.sqrt (r ^ 2 * u) = r * Real.sqrt u := fun u hu => by
          rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
        have hsm : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
        have heq : a * (r ^ 2 * x) + b * (r ^ 2 * y) = r ^ 2 * (a * x + b * y) := by ring
        rw [heq, hrt _ hsm, hrt _ hx, hrt _ hy] at h
        have hdiv := div_le_div_of_nonneg_right h hφr.le
        simpa only [add_div, mul_div_assoc] using hdiv
      · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
        have hx' : 0 ≤ r ^ 4 * x := mul_nonneg (by positivity) hx
        have hy' : 0 ≤ r ^ 4 * y := mul_nonneg (by positivity) hy
        have h := hconc.2 hx' hy' ha hb hab
        simp only [smul_eq_mul] at h ⊢
        have hqtr : ∀ u : ℝ, 0 ≤ u → (r ^ 4 * u) ^ (1 / 4 : ℝ) = r * u ^ (1 / 4 : ℝ) := fun u hu => by
          rw [Real.mul_rpow (by positivity) hu, ← Real.rpow_natCast r 4, ← Real.rpow_mul hr.le]
          norm_num
        have hsm : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
        have heq : a * (r ^ 4 * x) + b * (r ^ 4 * y) = r ^ 4 * (a * x + b * y) := by ring
        rw [heq, hqtr _ hsm, hqtr _ hx, hqtr _ hy] at h
        have hdiv := div_le_div_of_nonneg_right h hφr.le
        simpa only [add_div, mul_div_assoc] using hdiv

private def scaleNonnegContFn (r c : ℝ) (φ : NonnegContFn) : NonnegContFn :=
  ⟨fun t => evalNonneg φ (r * t.1) * c, by
    unfold evalNonneg
    have h1 : Continuous (fun t : Set.Ici (0 : ℝ) =>
        (⟨max (r * t.1) 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
      Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).max continuous_const) _
    exact (φ.continuous.comp h1).mul continuous_const⟩

private theorem continuous_scaleNonnegContFn :
    Continuous (fun q : (ℝ × ℝ) × NonnegContFn => scaleNonnegContFn q.1.1 q.1.2 q.2) := by
  have : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous (fun p : ((ℝ × ℝ) × NonnegContFn) × Set.Ici (0 : ℝ) =>
    evalNonneg p.1.2 (p.1.1.1 * p.2.1) * p.1.1.2)
  unfold evalNonneg
  have h1 : Continuous (fun p : ((ℝ × ℝ) × NonnegContFn) × Set.Ici (0 : ℝ) =>
      (⟨max (p.1.1.1 * p.2.1) 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
    Continuous.subtype_mk
      (((continuous_fst.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_subtypeVal.comp continuous_snd)).max continuous_const) _
  exact (continuous_eval.comp
    ((continuous_snd.comp continuous_fst).prodMk h1)).mul
    (continuous_snd.comp (continuous_fst.comp continuous_fst))

private theorem measurable_piecewise_of_isOpen_continuousOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : Set X} [DecidablePred (· ∈ U)] (hU : IsOpen U) {f g : X → Y}
    (hf : ContinuousOn f U) (hg : Continuous g) :
    Measurable (U.piecewise f g) := by
  refine measurable_of_isOpen fun V hV => ?_
  have hpre : U.piecewise f g ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (Uᶜ ∩ g ⁻¹' V) := by
    ext x
    by_cases hx : x ∈ U <;> simp [Set.piecewise, hx]
  rw [hpre]
  have h1 : IsOpen (U ∩ f ⁻¹' V) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxV⟩
    have hcontAt : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hxU)
    exact Filter.inter_mem (hU.mem_nhds hxU) (hcontAt.preimage_mem_nhds (hV.mem_nhds hxV))
  exact h1.measurableSet.union (hU.isClosed_compl.measurableSet.inter (hV.preimage hg).measurableSet)

private theorem admissibleMeasure_pullback {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ)
    (B : Vec n ≃ₗ[ℝ] Vec n) :
    ∃ ρ' : Measure (PairSpace n),
      AdmissibleMeasure n ρ' ∧ ∀ z : Vec n, potential ρ' z = potential ρ (B z) := by
  have := hρ.isFinite
  let M : Matrix (Fin n) (Fin n) ℝ := Entropy.Affine.mat B
  let M_inv : Matrix (Fin n) (Fin n) ℝ := Entropy.Affine.mat B.symm
  have hMM : M * M_inv = 1 := by
    change LinearMap.toMatrix' (B : Vec n →ₗ[ℝ] Vec n) *
        LinearMap.toMatrix' (B.symm : Vec n →ₗ[ℝ] Vec n) = 1
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (B : Vec n →ₗ[ℝ] Vec n).comp (B.symm : Vec n →ₗ[ℝ] Vec n) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hM_invM : M_inv * M = 1 := by
    change LinearMap.toMatrix' (B.symm : Vec n →ₗ[ℝ] Vec n) *
        LinearMap.toMatrix' (B : Vec n →ₗ[ℝ] Vec n) = 1
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (B.symm : Vec n →ₗ[ℝ] Vec n).comp (B : Vec n →ₗ[ℝ] Vec n) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  let Bt : Vec n ≃ₗ[ℝ] Vec n :=
    LinearEquiv.ofLinearMap M.transpose.mulVecLin M_inv.transpose.mulVecLin
      (LinearMap.ext fun x => by
        simp [hM_invM])
      (LinearMap.ext fun x => by
        simp [hMM])
  have hBt_apply : ∀ u : Vec n, Bt u = Mᵀ *ᵥ u := fun _ => rfl
  have hBt_symm_apply : ∀ u : Vec n, Bt.symm u = M_invᵀ *ᵥ u := fun _ => rfl
  have hBt_adj : ∀ u z : Vec n, innerVec u (B z) = innerVec (Bt u) z := by
    intro u z
    rw [hBt_apply]
    simp only [innerVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Entropy.Affine.mat_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  let r : UnitSphere n → ℝ := fun u => normVec (Bt u.1)
  have hr_pos : ∀ u : UnitSphere n, 0 < r u := fun u => by
    rw [normVec_pos_iff]
    intro h0
    have hu0 : u.1 = 0 := Bt.injective (h0.trans (map_zero Bt).symm)
    have h1 := u.2
    simp [hu0, innerVec] at h1
  have hr_cont : Continuous r :=
    continuous_normVec.comp (Bt.toContinuousLinearEquiv.continuous.comp continuous_subtypeVal)
  let dirMap : UnitSphere n → UnitSphere n := fun u =>
    ⟨(r u)⁻¹ • Bt u.1, by
      rw [innerVec_smul_left, innerVec_smul_right]
      have hsq : innerVec (Bt u.1) (Bt u.1) = (r u) ^ 2 := (normVec_sq (Bt u.1)).symm
      rw [hsq]
      field_simp [(hr_pos u).ne']⟩
  have hdir_cont : Continuous dirMap := by
    refine Continuous.subtype_mk ?_ _
    exact (hr_cont.inv₀ fun u => (hr_pos u).ne').smul
      (Bt.toContinuousLinearEquiv.continuous.comp continuous_subtypeVal)
  -- Inverse direction map and scaling for `B.symm` (used to show `ae_admissible` rigorously)
  let r' : UnitSphere n → ℝ := fun u => normVec (Bt.symm u.1)
  have hr'_pos : ∀ u : UnitSphere n, 0 < r' u := fun u => by
    rw [normVec_pos_iff]
    intro h0
    have hu0 : u.1 = 0 := Bt.symm.injective (h0.trans (map_zero Bt.symm).symm)
    have h1 := u.2
    simp [hu0, innerVec] at h1
  have hr'_cont : Continuous r' :=
    continuous_normVec.comp (Bt.symm.toContinuousLinearEquiv.continuous.comp continuous_subtypeVal)
  let dirMap' : UnitSphere n → UnitSphere n := fun u =>
    ⟨(r' u)⁻¹ • Bt.symm u.1, by
      rw [innerVec_smul_left, innerVec_smul_right]
      have hsq : innerVec (Bt.symm u.1) (Bt.symm u.1) = (r' u) ^ 2 := (normVec_sq (Bt.symm u.1)).symm
      rw [hsq]
      field_simp [(hr'_pos u).ne']⟩
  have hdir'_cont : Continuous dirMap' := by
    refine Continuous.subtype_mk ?_ _
    exact (hr'_cont.inv₀ fun u => (hr'_pos u).ne').smul
      (Bt.symm.toContinuousLinearEquiv.continuous.comp continuous_subtypeVal)
  have hrr' : ∀ u : UnitSphere n, r' (dirMap u) = (r u)⁻¹ := fun u => by
    dsimp only [r', dirMap]
    rw [map_smul, Bt.symm_apply_apply, normVec_smul, abs_of_pos (inv_pos.mpr (hr_pos u))]
    have hu : normVec u.1 = 1 := by simp [normVec, sqNormVec, u.2]
    rw [hu, mul_one]
  have hr'r : ∀ u : UnitSphere n, r (dirMap' u) = (r' u)⁻¹ := fun u => by
    dsimp only [r, dirMap']
    rw [map_smul, Bt.apply_symm_apply, normVec_smul, abs_of_pos (inv_pos.mpr (hr'_pos u))]
    have hu : normVec u.1 = 1 := by simp [normVec, sqNormVec, u.2]
    rw [hu, mul_one]
  have hdir_inv1 : ∀ u : UnitSphere n, dirMap' (dirMap u) = u := fun u => by
    ext i
    simp only [dirMap', hrr', inv_inv, dirMap, map_smul, Bt.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (hr_pos u).ne', one_smul]
  have hdir_inv2 : ∀ u : UnitSphere n, dirMap (dirMap' u) = u := fun u => by
    ext i
    simp only [dirMap, hr'r, inv_inv, dirMap', map_smul, Bt.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ (hr'_pos u).ne', one_smul]
  have : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  let evalR : PairSpace n → ℝ := fun p => evalNonneg p.2 (r p.1)
  have hevalR_cont : Continuous evalR := by
    unfold evalR evalNonneg
    have h1 : Continuous (fun p : PairSpace n =>
        (⟨max (r p.1) 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
      Continuous.subtype_mk ((hr_cont.comp continuous_fst).max continuous_const) _
    exact continuous_eval.comp (continuous_snd.prodMk h1)
  let evalR' : PairSpace n → ℝ := fun p => evalNonneg p.2 (r' p.1)
  have hevalR'_cont : Continuous evalR' := by
    unfold evalR' evalNonneg
    have h1 : Continuous (fun p : PairSpace n =>
        (⟨max (r' p.1) 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
      Continuous.subtype_mk ((hr'_cont.comp continuous_fst).max continuous_const) _
    exact continuous_eval.comp (continuous_snd.prodMk h1)
  let eval1 : PairSpace n → ℝ := fun p => evalNonneg p.2 1
  have heval1_cont : Continuous eval1 := by
    unfold eval1 evalNonneg
    exact continuous_eval.comp (continuous_snd.prodMk continuous_const)
  let U : Set (PairSpace n) := {p | 0 < evalR p}
  have hU_open : IsOpen U := isOpen_lt continuous_const hevalR_cont
  let T : PairSpace n → PairSpace n :=
    U.piecewise
      (fun p => (dirMap p.1, scaleNonnegContFn (r p.1) (evalR p)⁻¹ p.2))
      (fun p => (dirMap p.1, sqContFn))
  have hT_meas : Measurable T := by
    refine measurable_piecewise_of_isOpen_continuousOn hU_open ?_ ?_
    · refine (hdir_cont.comp continuous_fst).continuousOn.prodMk ?_
      change ContinuousOn ((fun q : (ℝ × ℝ) × NonnegContFn => scaleNonnegContFn q.1.1 q.1.2 q.2) ∘
        fun p : PairSpace n => ((r p.1, (evalR p)⁻¹), p.2)) U
      refine continuous_scaleNonnegContFn.comp_continuousOn ?_
      refine ((hr_cont.comp continuous_fst).continuousOn.prodMk ?_).prodMk continuous_snd.continuousOn
      exact hevalR_cont.continuousOn.inv₀ fun p (hp : 0 < evalR p) => hp.ne'
    · exact (hdir_cont.comp continuous_fst).prodMk continuous_const
  let U' : Set (PairSpace n) := {q | 0 < evalR' q}
  have hU'_open : IsOpen U' := isOpen_lt continuous_const hevalR'_cont
  let T_inv : PairSpace n → PairSpace n :=
    U'.piecewise
      (fun q => (dirMap' q.1, scaleNonnegContFn (r' q.1) (evalR' q)⁻¹ q.2))
      (fun q => (dirMap' q.1, sqContFn))
  have hTinv_meas : Measurable T_inv := by
    refine measurable_piecewise_of_isOpen_continuousOn hU'_open ?_ ?_
    · refine (hdir'_cont.comp continuous_fst).continuousOn.prodMk ?_
      change ContinuousOn ((fun q : (ℝ × ℝ) × NonnegContFn => scaleNonnegContFn q.1.1 q.1.2 q.2) ∘
        fun q : PairSpace n => ((r' q.1, (evalR' q)⁻¹), q.2)) U'
      refine continuous_scaleNonnegContFn.comp_continuousOn ?_
      refine ((hr'_cont.comp continuous_fst).continuousOn.prodMk ?_).prodMk continuous_snd.continuousOn
      exact hevalR'_cont.continuousOn.inv₀ fun q (hq : 0 < evalR' q) => hq.ne'
    · exact (hdir'_cont.comp continuous_fst).prodMk continuous_const
  have hT_fst : ∀ p : PairSpace n, (T p).1 = dirMap p.1 := fun p => by
    by_cases hp : p ∈ U <;> simp [T, hp]
  let w : PairSpace n → ℝ≥0∞ := fun p => ENNReal.ofReal (evalR p)
  have hw_meas : Measurable w := hevalR_cont.measurable.ennreal_ofReal
  let ρw : Measure (PairSpace n) := ρ.withDensity w
  let ρ' : Measure (PairSpace n) := Measure.map T ρw
  -- Boundedness of `r` on compact `UnitSphere n`
  obtain ⟨R, hR_nn, hR_le⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ u : UnitSphere n, r u ≤ R := by
    rcases (Set.univ : Set (UnitSphere n)).eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_refl 0, fun u => ?_⟩
      exact absurd (Set.mem_univ u) (by rw [hemp]; exact Set.notMem_empty u)
    · obtain ⟨u₀, -, hu₀⟩ := (isCompact_unitSphere n).exists_isMaxOn hne hr_cont.continuousOn
      exact ⟨r u₀, (hr_pos u₀).le, fun u => hu₀ (Set.mem_univ u)⟩
  have hw_bound : ∀ᵐ p ∂ρ, evalR p ≤ R + R ^ 4 := by
    filter_upwards [hρ.ae_admissible] with p hp
    have h1 := admissibleFn_le_max hp (hr_pos p.1).le
    have h2 : max (r p.1) ((r p.1) ^ 4) ≤ R + R ^ 4 :=
      max_le (le_add_of_le_of_nonneg (hR_le p.1) (by positivity))
        (le_add_of_nonneg_of_le hR_nn (pow_le_pow_left₀ (hr_pos p.1).le (hR_le p.1) 4))
    exact h1.trans h2
  have hfin_ρw : IsFiniteMeasure ρw := by
    refine ⟨?_⟩
    change ρ.withDensity w Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ p, w p ∂ρ
        ≤ ∫⁻ _p, ENNReal.ofReal (R + R ^ 4) ∂ρ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hw_bound] with p hp
          exact ENNReal.ofReal_le_ofReal hp
      _ = ENNReal.ofReal (R + R ^ 4) * ρ Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ Set.univ)
  have hfin_ρ' : IsFiniteMeasure ρ' := Measure.isFiniteMeasure_map ρw T
  -- Helper: admissibility is preserved by `T` at any admissible `p`
  have hT_preserves_adm : ∀ p : PairSpace n, AdmissibleFn (evalNonneg p.2) →
      AdmissibleFn (evalNonneg (T p).2) := by
    intro p hp
    have hpos : p ∈ U := admissibleFn_pos hp (hr_pos p.1)
    have heq : ∀ t : ℝ, 0 ≤ t → evalNonneg (T p).2 t =
        evalNonneg p.2 (r p.1 * t) / evalNonneg p.2 (r p.1) := fun t ht => by
      simp only [T, Set.piecewise, hpos, ↓reduceIte, scaleNonnegContFn, evalNonneg,
        max_eq_left ht, ContinuousMap.coe_mk, evalR, div_eq_mul_inv]
    have hres := admissibleFn_rescale hp (hr_pos p.1)
    refine ⟨hres.1.congr heq, fun t ht => by rw [heq t ht]; exact hres.2.1 t ht,
      by rw [heq 0 (le_refl 0)]; exact hres.2.2.1,
      by rw [heq 1 zero_le_one]; exact hres.2.2.2.1, ?_⟩
    rcases hres.2.2.2.2 with hI | hII
    · left
      refine ⟨hI.1.congr (fun t _ => (heq _ (Real.sqrt_nonneg t)).symm), ?_⟩
      rcases hI.2 with ⟨w0, hw01, hw02, hw03⟩
      exact ⟨w0, hw01, hw02, fun t ht => by rw [heq t ht.le]; exact hw03 t ht⟩
    · right
      refine ⟨hII.1.congr (fun t _ => (heq _ (Real.sqrt_nonneg t)).symm),
        hII.2.congr (fun t ht => (heq _ (Real.rpow_nonneg ht _)).symm)⟩
  have h_ae_adm_ρ' : ∀ᵐ q ∂ρ', AdmissibleFn (evalNonneg q.2) := by
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (MeasureTheory.ae_iff.mp hρ.ae_admissible)
    let G' : Set (PairSpace n) := U' ∩ {q | eval1 q = 1}
    have hG'_meas : MeasurableSet G' :=
      hU'_open.measurableSet.inter (isClosed_eq heval1_cont continuous_const).measurableSet
    let S' : Set (PairSpace n) := G'ᶜ ∪ (G' ∩ T_inv ⁻¹' N)
    have hS'_meas : MeasurableSet S' :=
      hG'_meas.compl.union (hG'_meas.inter (hTinv_meas hN_meas))
    have hbad_sub : {q : PairSpace n | ¬ AdmissibleFn (evalNonneg q.2)} ⊆ S' := by
      intro q hq
      by_contra hnot
      have hqG' : q ∈ G' := by
        by_contra h1; exact hnot (Or.inl h1)
      have hqU' : q ∈ U' := hqG'.1
      have hq1 : evalNonneg q.2 1 = 1 := hqG'.2
      have hTinv_notN : T_inv q ∉ N := fun h => hnot (Or.inr ⟨hqG', h⟩)
      have hTinv_adm : AdmissibleFn (evalNonneg (T_inv q).2) := by
        by_contra hbad
        exact hTinv_notN (hN_sub hbad)
      have hTTinv : T (T_inv q) = q := by
        have hpos_r : 0 < evalR' q := hqU'
        have hq1' : q.2 ⟨max 1 0, le_max_right _ _⟩ = 1 := hq1
        have hTinv_in_U : T_inv q ∈ U := by
          change 0 < evalNonneg (T_inv q).2 (r (T_inv q).1)
          simp only [T_inv, Set.piecewise, hqU', ↓reduceIte, hr'r, scaleNonnegContFn, evalNonneg,
            max_eq_left (inv_nonneg.mpr (hr'_pos q.1).le), ContinuousMap.coe_mk,
            mul_inv_cancel₀ (hr'_pos q.1).ne', hq1', one_mul]
          exact inv_pos.mpr hpos_r
        apply Prod.ext
        · rw [hT_fst]
          simp only [T_inv, Set.piecewise, hqU', ↓reduceIte, hdir_inv2]
        · ext ⟨t, ht⟩
          simp only [T, Set.piecewise, hTinv_in_U, ↓reduceIte, scaleNonnegContFn, evalNonneg,
            ContinuousMap.coe_mk]
          simp only [T_inv, Set.piecewise, hqU', ↓reduceIte, hr'r, scaleNonnegContFn, evalNonneg,
            evalR, max_eq_left (mul_nonneg (inv_nonneg.mpr (hr'_pos q.1).le) ht),
            max_eq_left (inv_nonneg.mpr (hr'_pos q.1).le), ContinuousMap.coe_mk]
          have h1 : r' q.1 * ((r' q.1)⁻¹ * t) = t := by
            rw [← mul_assoc, mul_inv_cancel₀ (hr'_pos q.1).ne', one_mul]
          have h2 : r' q.1 * (r' q.1)⁻¹ = 1 := mul_inv_cancel₀ (hr'_pos q.1).ne'
          rw [h1, h2, hq1', one_mul, inv_inv]
          have hst : (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ)) = ⟨t, ht⟩ :=
            Subtype.ext (max_eq_left ht)
          rw [hst]
          have hne : evalR' q ≠ 0 := hpos_r.ne'
          field_simp [hne]
      apply hq
      rw [← hTTinv]
      exact hT_preserves_adm (T_inv q) hTinv_adm
    have hpre_sub : T ⁻¹' S' ⊆ N := by
      intro p hpS'
      by_contra hpN
      have hp_adm : AdmissibleFn (evalNonneg p.2) := by
        by_contra hbad; exact hpN (hN_sub hbad)
      have hpU : p ∈ U := admissibleFn_pos hp_adm (hr_pos p.1)
      have hpU' : 0 < evalR p := hpU
      have hp1 : evalNonneg p.2 1 = 1 := hp_adm.2.2.2.1
      have hp1' : p.2 ⟨max 1 0, le_max_right _ _⟩ = 1 := hp1
      have hTpU' : T p ∈ U' := by
        change 0 < evalNonneg (T p).2 (r' (T p).1)
        simp only [T, Set.piecewise, hpU, ↓reduceIte, hrr', scaleNonnegContFn, evalNonneg,
          max_eq_left (inv_nonneg.mpr (hr_pos p.1).le), ContinuousMap.coe_mk,
          mul_inv_cancel₀ (hr_pos p.1).ne', hp1', one_mul]
        exact inv_pos.mpr hpU'
      have hTp1 : eval1 (T p) = 1 := by
        change evalNonneg (T p).2 1 = 1
        simp only [T, Set.piecewise, hpU, ↓reduceIte, scaleNonnegContFn, evalNonneg,
          max_eq_left zero_le_one, ContinuousMap.coe_mk, mul_one]
        exact mul_inv_cancel₀ hpU'.ne'
      have hTpG' : T p ∈ G' := ⟨hTpU', hTp1⟩
      have hTinvTp : T_inv (T p) = p := by
        apply Prod.ext
        · simp only [T_inv, Set.piecewise, hTpU', ↓reduceIte, hT_fst, hdir_inv1]
        · ext ⟨t, ht⟩
          simp only [T_inv, Set.piecewise, hTpU', ↓reduceIte, scaleNonnegContFn, evalNonneg,
            ContinuousMap.coe_mk]
          simp only [T, Set.piecewise, hpU, ↓reduceIte, hrr', scaleNonnegContFn, evalNonneg,
            evalR', max_eq_left (mul_nonneg (inv_nonneg.mpr (hr_pos p.1).le) ht),
            max_eq_left (inv_nonneg.mpr (hr_pos p.1).le), ContinuousMap.coe_mk]
          have h1 : r p.1 * ((r p.1)⁻¹ * t) = t := by
            rw [← mul_assoc, mul_inv_cancel₀ (hr_pos p.1).ne', one_mul]
          have h2 : r p.1 * (r p.1)⁻¹ = 1 := mul_inv_cancel₀ (hr_pos p.1).ne'
          rw [h1, h2, hp1', one_mul, inv_inv]
          have hst : (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ)) = ⟨t, ht⟩ :=
            Subtype.ext (max_eq_left ht)
          rw [hst]
          have hne : evalR p ≠ 0 := hpU'.ne'
          field_simp [hne]
      rcases hpS' with hnotG' | ⟨_, hTinvN⟩
      · exact hnotG' hTpG'
      · rw [Set.mem_preimage, hTinvTp] at hTinvN
        exact hpN hTinvN
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null hbad_sub ?_
    rw [Measure.map_apply hT_meas hS'_meas]
    exact measure_mono_null hpre_sub ((withDensity_absolutelyContinuous ρ w) hN_zero)
  have h_spans : Submodule.span ℝ {u : Vec n | ∃ h : innerVec u u = 1,
      (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ').support} = ⊤ := by
    have hsupp_map : ∀ u : UnitSphere n,
        u ∈ (Measure.map Prod.fst ρ).support →
        dirMap u ∈ (Measure.map Prod.fst ρ').support := by
      intro u hu
      rw [Measure.mem_support_iff_forall]
      intro V0 hV0
      obtain ⟨V, hVV0, hVopen, hVmem⟩ := _root_.mem_nhds_iff.mp hV0
      refine lt_of_lt_of_le ?_ (measure_mono hVV0)
      have hpre_open : IsOpen (dirMap ⁻¹' V) := hVopen.preimage hdir_cont
      have hpos : 0 < (Measure.map Prod.fst ρ) (dirMap ⁻¹' V) :=
        (Measure.mem_support_iff_forall u).mp hu _ (hpre_open.mem_nhds hVmem)
      rw [Measure.map_apply continuous_fst.measurable hpre_open.measurableSet] at hpos
      rw [Measure.map_apply continuous_fst.measurable hVopen.measurableSet,
        Measure.map_apply hT_meas (continuous_fst.measurable hVopen.measurableSet)]
      have hset_eq : T ⁻¹' (Prod.fst ⁻¹' V) = Prod.fst ⁻¹' (dirMap ⁻¹' V) := by
        ext p; simp [hT_fst]
      rw [hset_eq, withDensity_apply _ (continuous_fst.measurable hpre_open.measurableSet)]
      rw [lintegral_pos_iff_support hw_meas]
      have hsub_ae : ∀ᵐ p ∂(ρ.restrict (Prod.fst ⁻¹' (dirMap ⁻¹' V))), p ∈ Function.support w := by
        refine ae_restrict_of_ae ?_
        filter_upwards [hρ.ae_admissible] with p hp
        change ENNReal.ofReal (evalNonneg p.2 (r p.1)) ≠ 0
        exact (ENNReal.ofReal_pos.mpr (admissibleFn_pos hp (hr_pos p.1))).ne'
      have hcompl0 : ρ.restrict (Prod.fst ⁻¹' (dirMap ⁻¹' V)) (Function.support w)ᶜ = 0 :=
        MeasureTheory.ae_iff.mp hsub_ae
      have hpos_r : 0 < ρ.restrict (Prod.fst ⁻¹' (dirMap ⁻¹' V)) Set.univ := by
        simpa only [Measure.restrict_apply_univ] using hpos
      by_contra h0
      push Not at h0
      have hsupp0 : ρ.restrict (Prod.fst ⁻¹' (dirMap ⁻¹' V)) (Function.support w) = 0 :=
        le_antisymm h0 bot_le
      have huniv0 : ρ.restrict (Prod.fst ⁻¹' (dirMap ⁻¹' V)) Set.univ = 0 := by
        rw [← Set.union_compl_self (Function.support w)]
        exact le_antisymm ((measure_union_le _ _).trans (by rw [hsupp0, hcompl0, add_zero])) bot_le
      exact hpos_r.ne' huniv0
    rw [eq_top_iff]
    have hmap_top : Submodule.map (Bt : Vec n →ₗ[ℝ] Vec n)
        (Submodule.span ℝ {u : Vec n | ∃ h : innerVec u u = 1,
          (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ).support}) = ⊤ := by
      rw [hρ.support_spans, Submodule.map_top, LinearMap.range_eq_top]
      exact Bt.surjective
    rw [← hmap_top, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨u, ⟨hu, hsupp⟩, rfl⟩
    have hmem : (dirMap ⟨u, hu⟩).1 ∈ {v : Vec n | ∃ h : innerVec v v = 1,
        (⟨v, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ').support} :=
      ⟨(dirMap ⟨u, hu⟩).2, hsupp_map ⟨u, hu⟩ hsupp⟩
    have hsm : Bt u = r ⟨u, hu⟩ • (dirMap ⟨u, hu⟩).1 := by
      simp [dirMap, smul_smul, mul_inv_cancel₀ (hr_pos ⟨u, hu⟩).ne']
    change Bt u ∈ _
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  have hAdm' : AdmissibleMeasure n ρ' := ⟨hfin_ρ', h_ae_adm_ρ', h_spans⟩
  refine ⟨ρ', hAdm', fun z => ?_⟩
  unfold potential
  rw [integral_map hT_meas.aemeasurable (continuous_potential_integrand z).aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas
    (Filter.Eventually.of_forall fun p => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hρ.ae_admissible] with p hp
  have hpos : p ∈ U := admissibleFn_pos hp (hr_pos p.1)
  have hdot : |innerVec (T p).1.1 z| = (r p.1)⁻¹ * |innerVec p.1.1 (B z)| := by
    rw [hT_fst]
    change |innerVec ((r p.1)⁻¹ • Bt p.1.1) z| = _
    rw [innerVec_smul_left, ← hBt_adj p.1.1 z, abs_mul, abs_of_pos (inv_pos.mpr (hr_pos p.1))]
  rw [hdot]
  have htoReal : (w p).toReal = evalR p := ENNReal.toReal_ofReal (show 0 ≤ evalR p from hpos.le)
  simp only [smul_eq_mul, htoReal, T, Set.piecewise, hpos, ↓reduceIte, scaleNonnegContFn, evalNonneg,
    max_eq_left (mul_nonneg (inv_nonneg.mpr (hr_pos p.1).le) (abs_nonneg _)),
    ContinuousMap.coe_mk]
  have hcancel1 : r p.1 * ((r p.1)⁻¹ * |innerVec p.1.1 (B z)|) = |innerVec p.1.1 (B z)| := by
    rw [← mul_assoc, mul_inv_cancel₀ (hr_pos p.1).ne', one_mul]
  rw [hcancel1]
  have hcancel2 : evalR p * (evalNonneg p.2 |innerVec p.1.1 (B z)| * (evalR p)⁻¹) =
      evalNonneg p.2 |innerVec p.1.1 (B z)| := by
    have hne : evalR p ≠ 0 := hpos.ne'
    field_simp [hne]
  exact hcancel2

private theorem exists_whitening_equiv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ∃ A : Vec n ≃ₗ[ℝ] Vec n,
      Entropy.Affine.mat A * C * (Entropy.Affine.mat A).transpose = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let ev : Fin n → ℝ := hC.1.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := fun i => hC.eigenvalues_pos i
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hC.1.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUt_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hC.1.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : C = U * Matrix.diagonal ev * Uᵀ := by
    have h := hC.1.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => Real.sqrt (ev i))
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev_pos i)).ne'
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hev_pos i)).ne'
  let M : Matrix (Fin n) (Fin n) ℝ := Dinv * Uᵀ
  let Minv : Matrix (Fin n) (Fin n) ℝ := U * D
  have hMM : M * Minv = 1 := by
    calc Dinv * Uᵀ * (U * D) = Dinv * (Uᵀ * U) * D := by simp [Matrix.mul_assoc]
      _ = Dinv * 1 * D := by rw [hUt_mul]
      _ = 1 := by simp [hDinvD]
  have hMinvM : Minv * M = 1 := by
    calc U * D * (Dinv * Uᵀ) = U * (D * Dinv) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by rw [hDDinv]
      _ = 1 := by simp [hU_mul]
  let A : Vec n ≃ₗ[ℝ] Vec n :=
    LinearEquiv.ofLinearMap M.mulVecLin Minv.mulVecLin
      (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, hMM])
      (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, hMinvM])
  have hmat : Entropy.Affine.mat A = M := by
    ext i j
    change LinearMap.toMatrix' M.mulVecLin i j = M i j
    simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨A, ?_⟩
  rw [hmat]
  have hMt : Mᵀ = U * Dinv := by
    simp [M, Dinv, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [hMt, hspec]
  calc Dinv * Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * (U * Dinv)
      = Dinv * (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) * Dinv := by simp [Matrix.mul_assoc]
    _ = Dinv * Matrix.diagonal ev * Dinv := by simp [hUt_mul]
    _ = Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹) := by
        simp [Dinv, Matrix.diagonal_mul_diagonal]
    _ = 1 := by
        convert Matrix.diagonal_one with i
        have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (hev_pos i).le
        have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
        field_simp [hne]
        linarith

private theorem volume_real_image_linearEquiv {n : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n)
    {K : Set (Vec n)} (hK : MeasurableSet K) :
    volume.real (A '' K) = |(A : Vec n →ₗ[ℝ] Vec n).det| * volume.real K := by
  have hpre : Entropy.Affine.inverse A 0 ⁻¹' K = A '' K := by
    ext y
    simp only [Set.mem_preimage, Entropy.Affine.inverse_apply, sub_zero, Set.mem_image]
    constructor
    · intro h; exact ⟨A.symm y, h, A.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have hvol : volume (A '' K) = ENNReal.ofReal |(A : Vec n →ₗ[ℝ] Vec n).det| * volume K := by
    rw [← hpre, ← Measure.map_apply (Entropy.Affine.inverse A 0).measurable hK,
      Entropy.Affine.map_inverse_volume A 0, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Measure.real, Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem symConvexBody_unifDensity_props {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    0 < volume.real K ∧
    Entropy.Law volume (unifDensity K) ∧
    Entropy.Affine.FiniteSecondMoments (unifDensity K) ∧
    Entropy.Affine.mean (unifDensity K) = 0 ∧
    (Entropy.Affine.cov (unifDensity K)).PosDef := by
  have hK_meas : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hK_lt_top : volume K < ⊤ := hK.compact.measure_lt_top
  obtain ⟨x₀, hx₀⟩ := hK.interiorNonempty
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hball_sub : Metric.ball x₀ r ⊆ K := hball.trans interior_subset
  have hK_pos_vol : 0 < volume K := by
    refine lt_of_lt_of_le ?_ (measure_mono hball_sub)
    rw [Real.volume_pi_ball x₀ hr_pos]
    exact ENNReal.ofReal_pos.mpr (pow_pos (by linarith) _)
  have hvol_pos : 0 < volume.real K := ENNReal.toReal_pos hK_pos_vol.ne' hK_lt_top.ne
  have hu_nn : ∀ x, 0 ≤ unifDensity K x := fun x =>
    Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hvol_pos.le) x
  have hu_int : Integrable (unifDensity K) volume :=
    (integrable_indicator_iff hK_meas).mpr (integrableOn_const hK_lt_top.ne)
  have hu_mass : (∫ x, unifDensity K x) = 1 := by
    unfold unifDensity
    rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hvol_pos.ne']
  have hu_logInt : Integrable (fun x => unifDensity K x * Real.log (unifDensity K x)) volume := by
    have heq : (fun x => unifDensity K x * Real.log (unifDensity K x)) =
        K.indicator (fun _ => (volume.real K)⁻¹ * Real.log (volume.real K)⁻¹) := by
      funext x
      by_cases hx : x ∈ K
      · simp [unifDensity, hx]
      · simp [unifDensity, hx]
    rw [heq]
    exact (integrable_indicator_iff hK_meas).mpr (integrableOn_const hK_lt_top.ne)
  have hLaw : Entropy.Law volume (unifDensity K) := ⟨hu_nn, hu_int, hu_mass, hu_logInt⟩
  have hFSM : Entropy.Affine.FiniteSecondMoments (unifDensity K) := by
    intro i
    have heq : (fun x : Vec n => x i ^ 2 * unifDensity K x) =
        K.indicator (fun x : Vec n => x i ^ 2 * (volume.real K)⁻¹) := by
      funext x
      by_cases hx : x ∈ K <;> simp [unifDensity, hx]
    rw [heq, integrable_indicator_iff hK_meas]
    exact (((continuous_apply i).pow 2).mul continuous_const).continuousOn.integrableOn_compact
      hK.compact
  have hmean : Entropy.Affine.mean (unifDensity K) = 0 := by
    refine mean_eq_zero_of_even fun x => ?_
    unfold unifDensity
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hK.symm x hx)]
    · have hnx : -x ∉ K := fun h => hx (by simpa using hK.symm (-x) h)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnx]
  have hPosDef : (Entropy.Affine.cov (unifDensity K)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Entropy.Affine.cov, Matrix.of_apply]
      congr 1; funext x; ring
    · intro v hv
      have hquad : star v ⬝ᵥ (Entropy.Affine.cov (unifDensity K) *ᵥ v) =
          ∫ x, (innerVec v x) ^ 2 * unifDensity K x := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Entropy.Affine.cov, Matrix.of_apply,
          hmean, sub_zero, Finset.mul_sum]
        have hint_ij : ∀ i j, Integrable (fun x : Vec n => v i * (v j * (x i * x j * unifDensity K x))) volume :=
          fun i j => ((Entropy.Affine.integrable_coord_mul hLaw hFSM i j).const_mul (v j)).const_mul (v i)
        calc ∑ i : Fin n, ∑ j : Fin n, v i * ((∫ x, x i * x j * unifDensity K x) * v j)
            = ∑ i : Fin n, ∑ j : Fin n, ∫ x, v i * (v j * (x i * x j * unifDensity K x)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [integral_const_mul, integral_const_mul]; ring
          _ = ∑ i : Fin n, ∫ x, ∑ j : Fin n, v i * (v j * (x i * x j * unifDensity K x)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_finsetSum _ fun j _ => hint_ij i j]
          _ = ∫ x, ∑ i : Fin n, ∑ j : Fin n, v i * (v j * (x i * x j * unifDensity K x)) := by
              rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
          _ = ∫ x, (innerVec v x) ^ 2 * unifDensity K x := by
              congr 1; funext x
              simp only [innerVec, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              ring
      rw [hquad]
      -- Find a point `y ∈ ball x₀ r` where `innerVec v y ≠ 0`
      obtain ⟨y, hy_ball, hy_ne⟩ : ∃ y ∈ Metric.ball x₀ r, innerVec v y ≠ 0 := by
        by_cases h0 : innerVec v x₀ ≠ 0
        · exact ⟨x₀, Metric.mem_ball_self hr_pos, h0⟩
        · push Not at h0
          let t := r / (2 * normVec v)
          have hnv : 0 < normVec v := (normVec_pos_iff v).mpr hv
          have ht_pos : 0 < t := div_pos hr_pos (by positivity)
          refine ⟨x₀ + t • v, ?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht_pos.le]
            calc t * ‖v‖ ≤ t * normVec v := mul_le_mul_of_nonneg_left (norm_le_normVec v) ht_pos.le
              _ = r / 2 := by dsimp only [t]; field_simp [hnv.ne']
              _ < r := half_lt_self hr_pos
          · rw [innerVec_add_right, h0, zero_add, innerVec_smul_right]
            have hvv : 0 < innerVec v v :=
              lt_of_le_of_ne (sqNormVec_nonneg v) (Ne.symm (mt (sqNormVec_eq_zero_iff v).mp hv))
            exact (mul_pos ht_pos hvv).ne'
      let δ := (innerVec v y) ^ 2 * (volume.real K)⁻¹
      have hδ_pos : 0 < δ := mul_pos (sq_pos_of_ne_zero hy_ne) (inv_pos.mpr hvol_pos)
      have hcont_g : Continuous (fun x : Vec n => (innerVec v x) ^ 2 * (volume.real K)⁻¹) :=
        ((continuous_innerVec.comp (continuous_const.prodMk continuous_id)).pow 2).mul continuous_const
      have hopen : IsOpen (Metric.ball x₀ r ∩ {x : Vec n | δ / 2 < (innerVec v x) ^ 2 * (volume.real K)⁻¹}) :=
        isOpen_ball.inter (isOpen_lt continuous_const hcont_g)
      have hy_mem : y ∈ Metric.ball x₀ r ∩ {x : Vec n | δ / 2 < (innerVec v x) ^ 2 * (volume.real K)⁻¹} :=
        ⟨hy_ball, by show δ / 2 < δ; linarith⟩
      obtain ⟨s, hs_pos, hs_sub⟩ := Metric.isOpen_iff.mp hopen y hy_mem
      have hs_vol_pos : 0 < volume.real (Metric.ball y s) := by
        rw [Measure.real, Real.volume_pi_ball y hs_pos]
        exact ENNReal.toReal_pos
          (ENNReal.ofReal_pos.mpr (pow_pos (by linarith) _)).ne' ENNReal.ofReal_ne_top
      have hint_v : Integrable (fun x : Vec n => (innerVec v x) ^ 2 * unifDensity K x) volume := by
        have heq : (fun x : Vec n => (innerVec v x) ^ 2 * unifDensity K x) =
            K.indicator (fun x : Vec n => (innerVec v x) ^ 2 * (volume.real K)⁻¹) := by
          funext x
          by_cases hx : x ∈ K <;> simp [unifDensity, hx]
        rw [heq, integrable_indicator_iff hK_meas]
        exact hcont_g.continuousOn.integrableOn_compact hK.compact
      have h1 : (δ / 2) * volume.real (Metric.ball y s) ≤
          ∫ x in Metric.ball y s, (innerVec v x) ^ 2 * unifDensity K x := by
        calc (δ / 2) * volume.real (Metric.ball y s)
            = ∫ _x in Metric.ball y s, (δ / 2) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in Metric.ball y s, (innerVec v x) ^ 2 * unifDensity K x := by
              refine setIntegral_mono_on (integrableOn_const (by
                rw [Real.volume_pi_ball y hs_pos]
                exact ENNReal.ofReal_ne_top))
                hint_v.integrableOn measurableSet_ball ?_
              intro x hx
              have hx_in := hs_sub hx
              have hxK : x ∈ K := hball_sub hx_in.1
              simpa only [unifDensity, Set.indicator_of_mem hxK] using hx_in.2.le
      have h2 : ∫ x in Metric.ball y s, (innerVec v x) ^ 2 * unifDensity K x ≤
          ∫ x, (innerVec v x) ^ 2 * unifDensity K x :=
        setIntegral_le_integral hint_v
          (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hu_nn x))
      exact lt_of_lt_of_le (mul_pos (half_pos hδ_pos) hs_vol_pos) (h1.trans h2)
  exact ⟨hvol_pos, hLaw, hFSM, hmean, hPosDef⟩

theorem whitening_body {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    ∃ ρ' : Measure (PairSpace n),
      AdmissibleMeasure n ρ' ∧
      IsIsotropicBody (sublevelBody ρ') ∧
      isotropicConstant (sublevelBody ρ') = isotropicConstant (sublevelBody ρ) := by
  let K := sublevelBody ρ
  have hK : SymConvexBody K := sublevelBody_isBody hn hρ
  obtain ⟨hvol_pos, hLaw, hFSM, hmean, hPosDef⟩ := symConvexBody_unifDensity_props hK
  obtain ⟨A, hA_cov⟩ := exists_whitening_equiv hPosDef
  obtain ⟨ρ', hρ', hpot'⟩ := admissibleMeasure_pullback hρ A.symm
  have hK' : sublevelBody ρ' = A '' K := by
    ext y
    simp only [sublevelBody, Set.mem_ofPred_eq, hpot', Set.mem_image, K]
    constructor
    · intro h; exact ⟨A.symm y, h, A.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have hvol' : volume.real (sublevelBody ρ') =
      |(A : Vec n →ₗ[ℝ] Vec n).det| * volume.real K := by
    rw [hK']
    exact volume_real_image_linearEquiv A hK.compact.isClosed.measurableSet
  have hunif' : unifDensity (sublevelBody ρ') =
      Entropy.Affine.transform A 0 (unifDensity K) := by
    funext y
    simp only [unifDensity, Entropy.Affine.transform, sub_zero]
    rw [hvol', hK']
    have hy : y ∈ A '' K ↔ A.symm y ∈ K := by
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro h; exact ⟨A.symm y, h, A.apply_symm_apply y⟩
    by_cases h : y ∈ A '' K
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hy.mp h)]
      rw [mul_inv, div_eq_mul_inv, mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hy.mpr h), zero_div]
  have hmean' : Entropy.Affine.mean (unifDensity (sublevelBody ρ')) = 0 := by
    rw [hunif', Entropy.Affine.mean_transform A 0 hLaw hFSM, hmean, map_zero, add_zero]
  have hcov' : Entropy.Affine.cov (unifDensity (sublevelBody ρ')) = 1 := by
    rw [hunif', Entropy.Affine.cov_transform A 0 hLaw hFSM, hA_cov]
  have hiso : isotropicConstant (sublevelBody ρ') = isotropicConstant K := by
    unfold isotropicConstant
    have hdet' : (Entropy.Affine.cov (unifDensity (sublevelBody ρ'))).det =
        |(A : Vec n →ₗ[ℝ] Vec n).det| ^ 2 * (Entropy.Affine.cov (unifDensity K)).det := by
      rw [hunif', Entropy.Affine.det_cov_transform A 0 hLaw hFSM, sq_abs]
    have habs_pos : 0 < |(A : Vec n →ₗ[ℝ] Vec n).det| :=
      abs_pos.mpr (Entropy.Affine.det_ne_zero A)
    have hdetC_nn : 0 ≤ (Entropy.Affine.cov (unifDensity K)).det :=
      hPosDef.posSemidef.det_nonneg
    rw [hdet', hvol', Real.mul_rpow (sq_nonneg _) hdetC_nn,
      Real.mul_rpow habs_pos.le hvol_pos.le]
    have hpow : (|(A : Vec n →ₗ[ℝ] Vec n).det| ^ 2) ^ (1 / (2 * (n : ℝ))) =
        |(A : Vec n →ₗ[ℝ] Vec n).det| ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul habs_pos.le]
      congr 1
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < n).ne'
      push_cast
      field_simp [hn0]
    rw [hpow]
    have hne : |(A : Vec n →ₗ[ℝ] Vec n).det| ^ (1 / (n : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos habs_pos _).ne'
    exact mul_div_mul_left _ _ hne
  exact ⟨ρ', hρ', ⟨sublevelBody_isBody hn hρ', hmean', hcov'⟩, hiso⟩

theorem whitening_exp {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (hρ : AdmissibleMeasure n ρ) :
    ∃ (ρ' : Measure (PairSpace n)) (A : Vec n ≃ₗ[ℝ] Vec n),
      AdmissibleMeasure n ρ' ∧
      expDensity (potential ρ') = Entropy.Affine.transform A 0 (expDensity (potential ρ)) ∧
      IsIsotropicLogConcave (expDensity (potential ρ')) := by
  obtain ⟨hLaw, hFSM, hPosDef, _⟩ := expDensity_law hn hρ
  obtain ⟨A, hA_cov⟩ := exists_whitening_equiv hPosDef
  obtain ⟨ρ', hρ', hpot'⟩ := admissibleMeasure_pullback hρ A.symm
  have hexp_eq : expDensity (potential ρ') =
      Entropy.Affine.transform A 0 (expDensity (potential ρ)) := by
    have hZ_eq : (∫ x, Real.exp (-potential ρ' x)) =
        |(A : Vec n →ₗ[ℝ] Vec n).det| * (∫ x, Real.exp (-potential ρ x)) := by
      have htr := Entropy.Affine.integral_transform A 0 (fun x => Real.exp (-potential ρ x))
      simp only [Entropy.Affine.transform, sub_zero, integral_div] at htr
      have hne : |(A : Vec n →ₗ[ℝ] Vec n).det| ≠ 0 := Entropy.Affine.abs_det_ne_zero A
      have h1 : (∫ y, Real.exp (-potential ρ (A.symm y))) =
          |(A : Vec n →ₗ[ℝ] Vec n).det| * (∫ x, Real.exp (-potential ρ x)) := by
        rw [← htr, mul_div_cancel₀ _ hne]
      simpa only [hpot'] using h1
    funext y
    simp only [expDensity, Entropy.Affine.transform, sub_zero]
    rw [hZ_eq, hpot', div_div, mul_comm]
  obtain ⟨hLaw', hFSM', _, _⟩ := expDensity_law hn hρ'
  have hmean : Entropy.Affine.mean (expDensity (potential ρ)) = 0 :=
    mean_eq_zero_of_even fun x => by simp [expDensity, potential_neg]
  have hmean' : Entropy.Affine.mean (expDensity (potential ρ')) = 0 := by
    rw [hexp_eq, Entropy.Affine.mean_transform A 0 hLaw hFSM, hmean, map_zero, add_zero]
  have hcov' : Entropy.Affine.cov (expDensity (potential ρ')) = 1 := by
    rw [hexp_eq, Entropy.Affine.cov_transform A 0 hLaw hFSM, hA_cov]
  have hZ'_pos : 0 < ∫ x, Real.exp (-potential ρ' x) := expDensity_Z_pos hn hρ'
  have hEvenLC : EvenLogConcaveDensity (expDensity (potential ρ')) := by
    refine ⟨hLaw'.nonneg, fun x => by simp [expDensity, potential_neg],
      ((Real.continuous_exp.comp (potential_continuous hρ').neg).div_const _).measurable,
      hLaw'.integrable, hLaw'.mass, ?_⟩
    intro x y t ht0 ht1
    let Z' := ∫ u, Real.exp (-potential ρ' u)
    have h1t : 0 ≤ 1 - t := by linarith
    have hconv := (potential_convex hρ').2 (Set.mem_univ x) (Set.mem_univ y) h1t ht0.le (by ring)
    simp only [smul_eq_mul] at hconv
    change (Real.exp (-potential ρ' x) / Z') ^ (1 - t) *
        (Real.exp (-potential ρ' y) / Z') ^ t ≤
      Real.exp (-potential ρ' ((1 - t) • x + t • y)) / Z'
    rw [Real.div_rpow (Real.exp_pos _).le hZ'_pos.le,
      Real.div_rpow (Real.exp_pos _).le hZ'_pos.le,
      ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add,
      ← Real.rpow_add hZ'_pos]
    have hexp_sum : (1 - t) + t = 1 := by ring
    rw [hexp_sum, Real.rpow_one]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ'_pos.le
    linarith
  exact ⟨ρ', A, hρ', hexp_eq, ⟨hEvenLC, hFSM', hmean', hcov'⟩⟩

/-! ### Part 5: `lpSubspace_repr` and `zonoidPolar_repr` -/

private theorem support_spans_of_potential_pos {n : ℕ}
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    {ρ : Measure (PairSpace n)} (_hfin : IsFiniteMeasure ρ)
    (h_ae : ∀ᵐ p ∂ρ, AdmissibleFn (evalNonneg p.2))
    (hpos : ∀ z : Vec n, z ≠ 0 → 0 < potential ρ z) :
    Submodule.span ℝ {u : Vec n | ∃ h : innerVec u u = 1,
      (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ).support} = ⊤ := by
  let W : Submodule ℝ (Vec n) :=
    Submodule.span ℝ {u : Vec n | ∃ h : innerVec u u = 1,
      (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ).support}
  by_contra hne
  -- Map `W` into `EuclideanSpace ℝ (Fin n)` to extract a nonzero orthogonal vector `c`
  let e : Vec n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.toLinearMap
  have hW'_ne : W' ≠ ⊤ := by
    intro htop
    apply hne
    rw [eq_top_iff]
    intro x _
    have hx : e x ∈ W' := htop.symm ▸ trivial
    rcases hx with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]
  have horth_ne : W'ᗮ ≠ ⊥ := by
    intro hbot
    exact hW'_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨c', hc'_mem, hc'_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let c : Vec n := e.symm c'
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hc'_ne
    have : c' = e c := (e.apply_symm_apply c').symm
    rw [this, h0, map_zero]
  have hc_orth : ∀ u ∈ (Measure.map Prod.fst ρ).support, innerVec u.1 c = 0 := by
    intro u hu
    have huW : u.1 ∈ W := Submodule.subset_span ⟨u.2, hu⟩
    have huW' : e u.1 ∈ W' := ⟨u.1, huW, rfl⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal huW' hc'_mem
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (e u.1) c' = innerVec u.1 c := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, innerVec, c, e]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rwa [← hinner]
  -- Since `UnitSphere n` is second countable, `(Measure.map Prod.fst ρ).support` is conull
  have hsupp_ae : ∀ᵐ p ∂ρ, p.1 ∈ (Measure.map Prod.fst ρ).support := by
    have h0 : (Measure.map Prod.fst ρ) (Measure.map Prod.fst ρ).supportᶜ = 0 :=
      Measure.measure_compl_support
    have hmeas : MeasurableSet (Measure.map Prod.fst ρ).supportᶜ :=
      Measure.isClosed_support.isOpen_compl.measurableSet
    rw [Measure.map_apply continuous_fst.measurable hmeas] at h0
    exact MeasureTheory.ae_iff.mpr h0
  have hpot0 : potential ρ c = 0 := by
    unfold potential
    have hzero : (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 c|) =ᵐ[ρ]
        fun _ => (0 : ℝ) := by
      filter_upwards [h_ae, hsupp_ae] with p hp hps
      rw [hc_orth p.1 hps, abs_zero, hp.2.2.1]
    rw [integral_congr_ae hzero, integral_zero]
  exact (hpos c hc_ne).ne' hpot0

private def powContFn (p : ℝ) (hp : 0 ≤ p) : NonnegContFn :=
  ⟨fun t => (t : ℝ) ^ p, (Real.continuous_rpow_const hp).comp continuous_subtypeVal⟩

private theorem evalNonneg_powContFn_admissible {p : ℝ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    AdmissibleFn (evalNonneg (powContFn p (by linarith))) := by
  have hp_base := rpow_admissible hp1 hp4
  have heq : ∀ t : ℝ, 0 ≤ t → evalNonneg (powContFn p (by linarith)) t = t ^ p := fun t ht => by
    simp [evalNonneg, powContFn, max_eq_left ht]
  refine ⟨hp_base.1.congr heq, fun t ht => by rw [heq t ht]; exact hp_base.2.1 t ht,
    by rw [heq 0 (le_refl 0)]; exact hp_base.2.2.1,
    by rw [heq 1 zero_le_one]; exact hp_base.2.2.2.1, ?_⟩
  rcases hp_base.2.2.2.2 with hI | hII
  · left
    refine ⟨hI.1.congr (fun t _ => (heq _ (Real.sqrt_nonneg t)).symm), ?_⟩
    rcases hI.2 with ⟨w, hw1, hw2, hw3⟩
    exact ⟨w, hw1, hw2, fun t ht => by rw [heq t ht.le]; exact hw3 t ht⟩
  · right
    refine ⟨hII.1.congr (fun t _ => (heq _ (Real.sqrt_nonneg t)).symm),
      hII.2.congr (fun t ht => (heq _ (Real.rpow_nonneg ht _)).symm)⟩

theorem lpSubspace_repr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4)
    (f : Fin n → Ω → ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hint : ∀ i, Integrable (fun ω => |f i ω| ^ p) μ)
    (hindep : ∀ c : Vec n, c ≠ 0 → 0 < ∫ ω, |∑ i : Fin n, c i * f i ω| ^ p ∂μ)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)] :
    ∃ ρ : Measure (PairSpace n),
      AdmissibleMeasure n ρ ∧ sublevelBody ρ = lpSubspaceBall μ p f := by
  have hp0 : 0 < p := by linarith
  let g : Fin n → Ω → ℝ := fun i => (hmeas i).mk (f i)
  have hg_meas : ∀ i, Measurable (g i) := fun i => (hmeas i).stronglyMeasurable_mk.measurable
  have hg_ae : ∀ i, f i =ᵐ[μ] g i := fun i => (hmeas i).ae_eq_mk
  have hg_ae_all : ∀ᵐ ω ∂μ, ∀ i : Fin n, f i ω = g i ω := ae_all_iff.mpr hg_ae
  let F : Ω → Vec n := fun ω i => g i ω
  have hF_meas : Measurable F := measurable_pi_iff.mpr hg_meas
  let r : Ω → ℝ := fun ω => normVec (F ω)
  have hr_meas : Measurable r := continuous_normVec.measurable.comp hF_meas
  let u0 : UnitSphere n := stdBasisUnit ⟨0, hn⟩
  let uMap : Ω → UnitSphere n := fun ω =>
    if h : r ω = 0 then u0
    else ⟨(r ω)⁻¹ • F ω, by
      rw [innerVec_smul_left, innerVec_smul_right]
      have hsq : innerVec (F ω) (F ω) = (r ω) ^ 2 := (normVec_sq (F ω)).symm
      rw [hsq]
      field_simp [h]⟩
  have huMap_meas : Measurable uMap := by
    have hset : MeasurableSet {ω : Ω | r ω = 0} :=
      measurableSet_eq_fun hr_meas measurable_const
    have hval : Measurable (fun ω => (uMap ω).1) := by
      have heq : (fun ω => (uMap ω).1) =
          Set.piecewise {ω : Ω | r ω = 0} (fun _ => u0.1) (fun ω => (r ω)⁻¹ • F ω) := by
        funext ω
        by_cases h : r ω = 0 <;> simp [uMap, Set.piecewise, h]
      rw [heq]
      exact Measurable.piecewise hset measurable_const (hr_meas.inv.smul hF_meas)
    exact hval.subtype_mk
  let φp : NonnegContFn := powContFn p hp0.le
  let ψ : Ω → PairSpace n := fun ω => (uMap ω, φp)
  have hψ_meas : Measurable ψ :=
    (continuous_id.prodMk continuous_const : Continuous (fun u : UnitSphere n => (u, φp))).measurable.comp
      huMap_meas
  let w : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (r ω ^ p)
  have hw_meas : Measurable w := (hr_meas.pow_const p).ennreal_ofReal
  -- Show `r ω ^ p` is integrable
  have hrp_int : Integrable (fun ω => r ω ^ p) μ := by
    have hsum_int : Integrable (fun ω => (Real.sqrt (n : ℝ)) ^ p * ∑ i : Fin n, |f i ω| ^ p) μ :=
      (integrable_finsetSum _ fun i _ => hint i).const_mul _
    refine hsum_int.mono' (hr_meas.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hg_ae_all] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (normVec_nonneg _) p)]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let M := Finset.univ.sup' hne (fun i : Fin n => |g i ω|)
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |g i ω|) (Finset.mem_univ ⟨0, hn⟩))
    have hr_le : r ω ≤ Real.sqrt (n : ℝ) * M := by
      have hsq : sqNormVec (F ω) ≤ (n : ℝ) * M ^ 2 := by
        calc sqNormVec (F ω) = ∑ i : Fin n, |g i ω| ^ 2 := by
              simp [sqNormVec, innerVec, F, sq]
          _ ≤ ∑ _i : Fin n, M ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact pow_le_pow_left₀ (abs_nonneg _) (Finset.le_sup' (fun j => |g j ω|) (Finset.mem_univ i)) 2
          _ = (n : ℝ) * M ^ 2 := by simp
      calc r ω = Real.sqrt (sqNormVec (F ω)) := rfl
        _ ≤ Real.sqrt ((n : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (n : ℝ) * M := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM_nn]
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin n => |g i ω|)
    have hMp : M ^ p ≤ ∑ i : Fin n, |f i ω| ^ p := by
      dsimp only [M]
      rw [hi₀, ← hω i₀]
      exact Finset.single_le_sum (f := fun i => |f i ω| ^ p)
        (fun i _ => Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀)
    calc r ω ^ p ≤ (Real.sqrt (n : ℝ) * M) ^ p :=
          Real.rpow_le_rpow (normVec_nonneg _) hr_le hp0.le
      _ = (Real.sqrt (n : ℝ)) ^ p * M ^ p := Real.mul_rpow (Real.sqrt_nonneg _) hM_nn
      _ ≤ (Real.sqrt (n : ℝ)) ^ p * ∑ i : Fin n, |f i ω| ^ p :=
          mul_le_mul_of_nonneg_left hMp (Real.rpow_nonneg (Real.sqrt_nonneg _) p)
  let ρw : Measure Ω := μ.withDensity w
  let ρ : Measure (PairSpace n) := Measure.map ψ ρw
  have hfin_ρw : IsFiniteMeasure ρw := by
    refine ⟨?_⟩
    change μ.withDensity w Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 := hrp_int.2
    refine lt_of_le_of_lt ?_ h1
    refine lintegral_mono fun ω => ?_
    exact le_of_eq (Real.eNorm_eq_ofReal (Real.rpow_nonneg (normVec_nonneg _) p)).symm
  have hfin_ρ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map ρw ψ
  have h_ae_adm : ∀ᵐ q ∂ρ, AdmissibleFn (evalNonneg q.2) := by
    rw [MeasureTheory.ae_iff]
    let S : Set (PairSpace n) := {q | q.2 ≠ φp}
    have hS_meas : MeasurableSet S :=
      (isClosed_eq continuous_snd continuous_const).isOpen_compl.measurableSet
    have hsub : {q : PairSpace n | ¬ AdmissibleFn (evalNonneg q.2)} ⊆ S := by
      intro q hq hqeq
      change ¬ AdmissibleFn (evalNonneg q.2) at hq
      rw [hqeq] at hq
      exact hq (evalNonneg_powContFn_admissible hp1 hp4)
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply hψ_meas hS_meas]
    have hemp : ψ ⁻¹' S = ∅ := by ext ω; simp [ψ, S]
    rw [hemp, measure_empty]
  have hpot : ∀ c : Vec n, potential ρ c = ∫ ω, |∑ i : Fin n, c i * f i ω| ^ p ∂μ := by
    intro c
    unfold potential
    rw [integral_map hψ_meas.aemeasurable (continuous_potential_integrand c).aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae_all] with ω hω
    have htoReal : (w ω).toReal = r ω ^ p :=
      ENNReal.toReal_ofReal (Real.rpow_nonneg (normVec_nonneg _) p)
    simp only [smul_eq_mul, htoReal, ψ, φp, evalNonneg, powContFn,
      max_eq_left (abs_nonneg (innerVec (uMap ω).1 c)), ContinuousMap.coe_mk]
    by_cases hr0 : r ω = 0
    · have hF0 : F ω = 0 := (normVec_eq_zero_iff (F ω)).mp hr0
      have hsum0 : ∑ i : Fin n, c i * f i ω = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hgi : g i ω = 0 := congrFun hF0 i
        rw [hω i, hgi, mul_zero]
      rw [hr0, hsum0, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
    · have hr_pos : 0 < r ω := lt_of_le_of_ne (normVec_nonneg _) (Ne.symm hr0)
      have hdot : |innerVec (uMap ω).1 c| = (r ω)⁻¹ * |∑ i : Fin n, c i * f i ω| := by
        simp only [uMap, hr0, ↓reduceDIte]
        rw [innerVec_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        congr 2
        unfold innerVec
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hω i]; dsimp only [F]; ring
      rw [hdot, Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (abs_nonneg _), ← mul_assoc,
        ← Real.mul_rpow hr_pos.le (inv_nonneg.mpr hr_pos.le), mul_inv_cancel₀ hr_pos.ne',
        Real.one_rpow, one_mul]
  have hspans : Submodule.span ℝ {u : Vec n | ∃ h : innerVec u u = 1,
      (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ).support} = ⊤ :=
    support_spans_of_potential_pos hfin_ρ h_ae_adm (fun c hc => by rw [hpot c]; exact hindep c hc)
  refine ⟨ρ, ⟨hfin_ρ, h_ae_adm, hspans⟩, ?_⟩
  ext c
  simp only [sublevelBody, lpSubspaceBall, Set.mem_ofPred_eq, hpot c]

private def idContFn : NonnegContFn :=
  ⟨fun t => (t : ℝ), continuous_subtypeVal⟩

private theorem evalNonneg_idContFn_admissible : AdmissibleFn (evalNonneg idContFn) := by
  have h := evalNonneg_powContFn_admissible (p := 1) (le_refl 1) (by norm_num)
  have heq : evalNonneg idContFn = evalNonneg (powContFn 1 zero_le_one) := by
    funext t
    simp [evalNonneg, idContFn, powContFn]
  rwa [heq]

theorem zonoidPolar_repr {n : ℕ} (hn : 1 ≤ n)
    {Z : Set (Vec n)} (hZ : CenteredZonoid Z)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)] :
    ∃ ρ : Measure (PairSpace n),
      AdmissibleMeasure n ρ ∧ sublevelBody ρ = polarBody Z := by
  -- 1. Show `0 ∈ interior Z`
  have h0_int : (0 : Vec n) ∈ interior Z := by
    obtain ⟨x₀, hx₀⟩ := hZ.body.interiorNonempty
    have hneg_mem : -x₀ ∈ interior Z := by
      have hopen : IsOpen (Neg.neg ⁻¹' interior Z) := isOpen_interior.preimage continuous_neg
      have hsub : Neg.neg ⁻¹' interior Z ⊆ Z := fun x hx => by
        have h1 : -x ∈ Z := interior_subset hx
        simpa using hZ.body.symm (-x) h1
      exact mem_interior.mpr ⟨_, hsub, hopen, by simpa using hx₀⟩
    have hconv_int : Convex ℝ (interior Z) := hZ.body.convex.interior
    have h0 := hconv_int hx₀ hneg_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rwa [heq] at h0
  have h0_Z : (0 : Vec n) ∈ Z := interior_subset h0_int
  have hZ_ne : Z.Nonempty := ⟨0, h0_Z⟩
  -- 2. Basic properties of `supportFn Z`
  have hbdd : ∀ z : Vec n, BddAbove {r : ℝ | ∃ x ∈ Z, r = innerVec z x} := by
    intro z
    have hc : Continuous (fun x : Vec n => innerVec z x) :=
      continuous_innerVec.comp (continuous_const.prodMk continuous_id)
    have hcomp : IsCompact ((fun x : Vec n => innerVec z x) '' Z) := hZ.body.compact.image hc
    have heq : {r : ℝ | ∃ x ∈ Z, r = innerVec z x} = (fun x : Vec n => innerVec z x) '' Z := by
      ext r; simp [eq_comm]
    rw [heq]
    exact hcomp.bddAbove
  have hsup_le_iff : ∀ z : Vec n, supportFn Z z ≤ 1 ↔ z ∈ polarBody Z := fun z => by
    unfold supportFn polarBody
    rw [csSup_le_iff (hbdd z) ⟨innerVec z 0, 0, h0_Z, rfl⟩]
    constructor
    · intro h x hx; exact h (innerVec z x) ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩; exact h x hx
  have hsup_zero : supportFn Z 0 = 0 := by
    unfold supportFn
    have heq : {r : ℝ | ∃ x ∈ Z, r = innerVec (0 : Vec n) x} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, -, rfl⟩; simp [innerVec]
      · rintro rfl; exact ⟨0, h0_Z, by simp [innerVec]⟩
    rw [heq, csSup_singleton]
  have hsup_smul : ∀ (c : ℝ) (z : Vec n), 0 ≤ c → supportFn Z (c • z) = c * supportFn Z z := by
    intro c z hc
    rcases hc.eq_or_lt with rfl | hc'
    · simp [hsup_zero]
    · unfold supportFn
      apply le_antisymm
      · refine csSup_le ⟨innerVec (c • z) 0, 0, h0_Z, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [innerVec_smul_left]
        exact mul_le_mul_of_nonneg_left (le_csSup (hbdd z) ⟨x, hx, rfl⟩) hc'.le
      · rw [← le_div_iff₀' hc']
        refine csSup_le ⟨innerVec z 0, 0, h0_Z, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [le_div_iff₀' hc', ← innerVec_smul_left]
        exact le_csSup (hbdd (c • z)) ⟨x, hx, rfl⟩
  have hsup_pos : ∀ z : Vec n, z ≠ 0 → 0 < supportFn Z z := by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_int
    intro z hz
    have hnz : 0 < normVec z := (normVec_pos_iff z).mpr hz
    let x := ((δ / 2) / normVec z) • z
    have hx_Z : x ∈ Z := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (δ / 2) / normVec z * ‖z‖ ≤ (δ / 2) / normVec z * normVec z :=
            mul_le_mul_of_nonneg_left (norm_le_normVec z) (by positivity)
        _ = δ / 2 := div_mul_cancel₀ _ hnz.ne'
        _ < δ := half_lt_self hδ_pos
    have hle : innerVec z x ≤ supportFn Z z := le_csSup (hbdd z) ⟨x, hx_Z, rfl⟩
    have hval : innerVec z x = (δ / 2) * normVec z := by
      dsimp only [x]
      rw [innerVec_smul_right]
      have hsq : innerVec z z = (normVec z) ^ 2 := (normVec_sq z).symm
      rw [hsq]
      field_simp [hnz.ne']
    linarith [mul_pos (half_pos hδ_pos) hnz]
  -- 3. Extract approximating finite discrete measures on `UnitSphere n`
  have happrox : ∀ k : ℕ, ∃ (m : ℕ) (v : Fin m → Vec n),
      ∀ u : UnitSphere n, |supportFn Z u.1 - (∑ j : Fin m, |innerVec (v j) u.1|)| < 1 / ((k : ℝ) + 1) :=
    fun k => hZ.approx_segments (1 / ((k : ℝ) + 1)) (by positivity)
  choose mk vk hvk using happrox
  let u0 : UnitSphere n := stdBasisUnit ⟨0, hn⟩
  let normDir : Vec n → UnitSphere n := fun w =>
    if h : normVec w = 0 then u0
    else ⟨(normVec w)⁻¹ • w, by
      rw [innerVec_smul_left, innerVec_smul_right]
      have hsq : innerVec w w = (normVec w) ^ 2 := (normVec_sq w).symm
      rw [hsq]
      field_simp [h]⟩
  let ν : ℕ → Measure (UnitSphere n) := fun k =>
    ∑ j : Fin (mk k), ENNReal.ofReal (normVec (vk k j)) • Measure.dirac (normDir (vk k j))
  have hsum_apply : ∀ (k : ℕ) (s : Finset (Fin (mk k))),
      (∑ j ∈ s, ENNReal.ofReal (normVec (vk k j)) • Measure.dirac (normDir (vk k j))) Set.univ =
        ∑ j ∈ s, ENNReal.ofReal (normVec (vk k j)) := by
    intro k s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
      simp
  have hν_fin : ∀ k, IsFiniteMeasure (ν k) := fun k => by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [hsum_apply k Finset.univ]
    exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top
  have hν_int : ∀ (k : ℕ) (z : Vec n),
      (∫ u : UnitSphere n, |innerVec u.1 z| ∂(ν k)) = ∑ j : Fin (mk k), |innerVec (vk k j) z| := by
    intro k z
    have hcont : Continuous (fun u : UnitSphere n => |innerVec u.1 z|) :=
      (continuous_innerVec.comp (continuous_subtypeVal.prodMk continuous_const)).abs
    have hsum : ∀ (s : Finset (Fin (mk k))),
        (∫ u : UnitSphere n, |innerVec u.1 z| ∂(∑ j ∈ s,
          ENNReal.ofReal (normVec (vk k j)) • Measure.dirac (normDir (vk k j)))) =
          ∑ j ∈ s, |innerVec (vk k j) z| := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hint1 : Integrable (fun u : UnitSphere n => |innerVec u.1 z|)
            (ENNReal.ofReal (normVec (vk k a)) • Measure.dirac (normDir (vk k a))) :=
          (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
        have hint2 : Integrable (fun u : UnitSphere n => |innerVec u.1 z|)
            (∑ j ∈ s, ENNReal.ofReal (normVec (vk k j)) • Measure.dirac (normDir (vk k j))) := by
          clear ha ih
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b t hb iht =>
            rw [Finset.sum_insert hb]
            exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure iht
        rw [integral_add_measure hint1 hint2, ih, integral_smul_measure,
          ENNReal.toReal_ofReal (normVec_nonneg _), smul_eq_mul,
          integral_dirac' _ _ hcont.stronglyMeasurable]
        congr 1
        by_cases h0 : normVec (vk k a) = 0
        · have hw0 : vk k a = 0 := (normVec_eq_zero_iff _).mp h0
          rw [h0, hw0]
          simp [innerVec]
        · have hpos : 0 < normVec (vk k a) := lt_of_le_of_ne (normVec_nonneg _) (Ne.symm h0)
          simp only [normDir, h0, ↓reduceDIte]
          rw [innerVec_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hpos),
            ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact hsum Finset.univ
  -- 4. Uniform mass bound via standard basis vectors `stdBasisUnit i`
  let C_real : ℝ := ∑ i : Fin n, (supportFn Z (stdBasisUnit i).1 + 1)
  have hC_nn : 0 ≤ C_real := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hi_ne : (stdBasisUnit i).1 ≠ 0 := by
      intro h0
      have h1 := (stdBasisUnit i).2
      simp [h0, innerVec] at h1
    linarith [hsup_pos _ hi_ne]
  let C_nn : ℝ≥0 := ⟨C_real, hC_nn⟩
  let νF : ℕ → FiniteMeasure (UnitSphere n) := fun k => ⟨ν k, hν_fin k⟩
  have hmass_le : ∀ k : ℕ, (νF k).mass ≤ C_nn := by
    intro k
    rw [← NNReal.coe_le_coe]
    have hmass_eq : ((νF k).mass : ℝ) = ∑ j : Fin (mk k), normVec (vk k j) := by
      have h1 : ((νF k).mass : ℝ) = (ν k Set.univ).toReal := by
        simp only [νF, FiniteMeasure.mass, FiniteMeasure.coeFn_mk]
        rfl
      rw [h1]
      dsimp only [ν]
      rw [hsum_apply k Finset.univ,
        ENNReal.toReal_sum (fun j _ => ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl fun j _ => ENNReal.toReal_ofReal (normVec_nonneg _)
    rw [hmass_eq]
    have hstep1 : ∑ j : Fin (mk k), normVec (vk k j) ≤
        ∑ j : Fin (mk k), ∑ i : Fin n, |innerVec (vk k j) (stdBasisUnit i).1| := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc normVec (vk k j) ≤ ∑ i : Fin n, |vk k j i| := normVec_le_sum_abs _
        _ = ∑ i : Fin n, |innerVec (vk k j) (stdBasisUnit i).1| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [innerVec, stdBasisUnit, Pi.single_apply]
    rw [Finset.sum_comm] at hstep1
    refine hstep1.trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (abs_lt.mp (hvk k (stdBasisUnit i))).1
    have hinv : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  -- 5. Extract a weak cluster point using `isCompact_setOfPred_finiteMeasure_le_of_compactSpace`
  have hcomp : IsCompact {μ : FiniteMeasure (UnitSphere n) | μ.mass ≤ C_nn} :=
    _root_.isCompact_setOfPred_finiteMeasure_le_of_compactSpace (UnitSphere n) C_nn
  obtain ⟨μF, -, hcl⟩ := hcomp.exists_clusterPt (f := Filter.map νF atTop)
    (by
      rw [Filter.le_principal_iff]
      exact Filter.eventually_map.mpr (Filter.Eventually.of_forall hmass_le))
  -- Build a `NeBot` filter `l ≤ atTop` along which `νF → μF`
  have hne_bot : (Filter.comap νF (𝓝 μF) ⊓ atTop).NeBot := by
    rw [ClusterPt] at hcl
    have : (𝓝 μF ⊓ Filter.map νF atTop).NeBot := hcl
    refine Filter.neBot_iff.mpr fun hbot => ?_
    rw [Filter.inf_eq_bot_iff] at hbot
    rcases hbot with ⟨s, hs, t, ht, hdisj⟩
    obtain ⟨U, hU, hUs⟩ := Filter.mem_comap.mp hs
    have hU_mem : U ∈ 𝓝 μF ⊓ Filter.map νF atTop := Filter.mem_inf_of_left hU
    have ht_mem : νF '' t ∈ Filter.map νF atTop := Filter.image_mem_map ht
    have hint_ne := Filter.inter_mem hU_mem (Filter.mem_inf_of_right ht_mem)
    obtain ⟨y, hyU, k, hkt, rfl⟩ := Filter.nonempty_of_mem hint_ne
    have hk_s : k ∈ s := hUs hyU
    have : k ∈ s ∩ t := ⟨hk_s, hkt⟩
    rw [hdisj] at this
    exact this
  let l : Filter ℕ := Filter.comap νF (𝓝 μF) ⊓ atTop
  have : l.NeBot := hne_bot
  have hl_top : l ≤ atTop := inf_le_right
  have hl_tendsto : Tendsto νF l (𝓝 μF) :=
    (Filter.tendsto_comap).mono_left inf_le_left
  let μ : Measure (UnitSphere n) := (μF : Measure (UnitSphere n))
  have hμ_fin : IsFiniteMeasure μ := μF.property
  -- 6. Identify `supportFn Z u = ∫ |u' · u| dμ` for all `u ∈ UnitSphere n`
  have hsup_unit : ∀ u : UnitSphere n, supportFn Z u.1 = ∫ x : UnitSphere n, |innerVec x.1 u.1| ∂μ := by
    intro u
    let gC : ContinuousMap (UnitSphere n) ℝ :=
      ⟨fun x => |innerVec x.1 u.1|,
        (continuous_innerVec.comp (continuous_subtypeVal.prodMk continuous_const)).abs⟩
    have hlim1 : Tendsto (fun k => ∫ x : UnitSphere n, gC x ∂(νF k : Measure (UnitSphere n)))
        l (𝓝 (∫ x : UnitSphere n, gC x ∂μ)) :=
      FiniteMeasure.tendsto_integral_of_compactSpace gC hl_tendsto
    have hlim2 : Tendsto (fun k => ∫ x : UnitSphere n, gC x ∂(νF k : Measure (UnitSphere n)))
        l (𝓝 (supportFn Z u.1)) := by
      have h_atTop : Tendsto (fun k : ℕ => ∫ x : UnitSphere n, |innerVec x.1 u.1| ∂(ν k))
          atTop (𝓝 (supportFn Z u.1)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq, abs_sub_comm, hν_int k u.1]
        have hlt := hvk k u
        have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
        exact lt_trans (lt_of_lt_of_le hlt hle) hN
      exact h_atTop.mono_left hl_top
    exact tendsto_nhds_unique hlim2 hlim1
  -- 7. Extend to all `z : Vec n` by positive homogeneity
  have hsup_all : ∀ z : Vec n, supportFn Z z = ∫ x : UnitSphere n, |innerVec x.1 z| ∂μ := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp [hsup_zero, innerVec]
    · have hr_pos : 0 < normVec z := (normVec_pos_iff z).mpr hz
      let u : UnitSphere n := ⟨(normVec z)⁻¹ • z, by
        rw [innerVec_smul_left, innerVec_smul_right]
        have hsq : innerVec z z = (normVec z) ^ 2 := (normVec_sq z).symm
        rw [hsq]
        field_simp [hr_pos.ne']⟩
      have hz_eq : z = normVec z • u.1 := by
        simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
      calc supportFn Z z = supportFn Z (normVec z • u.1) := by rw [← hz_eq]
        _ = normVec z * supportFn Z u.1 := hsup_smul _ _ hr_pos.le
        _ = normVec z * ∫ x : UnitSphere n, |innerVec x.1 u.1| ∂μ := by rw [hsup_unit u]
        _ = ∫ x : UnitSphere n, normVec z * |innerVec x.1 u.1| ∂μ := (integral_const_mul _ _).symm
        _ = ∫ x : UnitSphere n, |innerVec x.1 z| ∂μ := by
            congr 1; funext x
            conv_rhs => rw [hz_eq, innerVec_smul_right, abs_mul, abs_of_pos hr_pos]
  -- 8. Push `μ` into `PairSpace n` via `u ↦ (u, idContFn)`
  let ι : UnitSphere n → PairSpace n := fun u => (u, idContFn)
  have hι_meas : Measurable ι :=
    (continuous_id.prodMk continuous_const : Continuous ι).measurable
  let ρ : Measure (PairSpace n) := Measure.map ι μ
  have hfin_ρ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map μ ι
  have h_ae_adm : ∀ᵐ q ∂ρ, AdmissibleFn (evalNonneg q.2) := by
    rw [MeasureTheory.ae_iff]
    let S : Set (PairSpace n) := {q | q.2 ≠ idContFn}
    have hS_meas : MeasurableSet S :=
      (isClosed_eq continuous_snd continuous_const).isOpen_compl.measurableSet
    have hsub : {q : PairSpace n | ¬ AdmissibleFn (evalNonneg q.2)} ⊆ S := by
      intro q hq hqeq
      change ¬ AdmissibleFn (evalNonneg q.2) at hq
      rw [hqeq] at hq
      exact hq evalNonneg_idContFn_admissible
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply hι_meas hS_meas]
    have hemp : ι ⁻¹' S = ∅ := by ext u; simp [ι, S]
    rw [hemp, measure_empty]
  have hpot : ∀ z : Vec n, potential ρ z = supportFn Z z := by
    intro z
    unfold potential
    rw [integral_map hι_meas.aemeasurable (continuous_potential_integrand z).aestronglyMeasurable]
    rw [hsup_all z]
    congr 1; funext u
    simp only [ι, evalNonneg, idContFn, ContinuousMap.coe_mk,
      max_eq_left (abs_nonneg (innerVec u.1 z))]
  have hspans : Submodule.span ℝ {u : Vec n | ∃ h : innerVec u u = 1,
      (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ).support} = ⊤ :=
    support_spans_of_potential_pos hfin_ρ h_ae_adm (fun z hz => by rw [hpot z]; exact hsup_pos z hz)
  refine ⟨ρ, ⟨hfin_ρ, h_ae_adm, hspans⟩, ?_⟩
  ext z
  simp only [sublevelBody, Set.mem_ofPred_eq, hpot z, hsup_le_iff z]

end PowersSlicing.Proofs.Potential
