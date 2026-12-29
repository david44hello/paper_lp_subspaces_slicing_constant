-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
public import PowersSlicing.Proofs.Spherical
public import PowersSlicing.Proofs.Cert.Constants

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PowersSlicing.Proofs.SmallDim11_12

/-! # Proposition 4.1 for Dimensions `n = 11` and `n = 12` (§4)

Proves `prop_4_1_lower_11_12` completely from `Spherical.eq_iso_trace`,
`Spherical.scaledGauge_bounds`, `Spherical.scaledGauge_integrable`, and `Cert.dim11_12_arithmetic`.
-/

/-- For `1 ≤ n`, the auxiliary scalar function `g(x) = x + k x^{-n} (1 - z / x^2)` achieves its
minimum on `[a, ∞)` at `h` whenever `0 < a < h`, `0 < z < a^2`,
`k = h^{n+1}/(n - (n+2)z/h^2) > 0`, and `g(a) > g(h)`. -/
theorem tangent_min_on_Ici {n : ℕ} (hn : 1 ≤ n) {a h z k : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hza : z < a ^ 2) (hah : a < h) (hk : 0 < k)
    (hkeq : k = h ^ (n + 1) / ((n : ℝ) - ((n : ℝ) + 2) * z / h ^ 2))
    (hga : h + k * h ^ (-(n : ℤ)) * (1 - z / h ^ 2) <
      a + k * a ^ (-(n : ℤ)) * (1 - z / a ^ 2)) :
    ∀ x : ℝ, a ≤ x →
      h + k * h ^ (-(n : ℤ)) * (1 - z / h ^ 2) ≤
        x + k * x ^ (-(n : ℤ)) * (1 - z / x ^ 2) := by
  let g : ℝ → ℝ := fun x => x + k * x ^ (-(n : ℤ)) * (1 - z / x ^ 2)
  let p : ℝ → ℝ := fun x => x ^ (n + 3) - (n : ℝ) * k * x ^ 2 + ((n : ℝ) + 2) * k * z
  have hh : 0 < h := lt_trans ha hah
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g (p x / x ^ (n + 3)) x := by
    intro x hx
    have hxn : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h2 := hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hxn)
    have h3 := hasDerivAt_zpow (-((n + 2 : ℕ) : ℤ)) x (Or.inl hxn)
    have hcomb := (h1.add (h2.const_mul k)).sub (h3.const_mul (k * z))
    have heq : (fun t : ℝ => t + k * t ^ (-(n : ℤ)) - k * z * t ^ (-((n + 2 : ℕ) : ℤ))) =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      dsimp only [g]
      have ht0 : t ≠ 0 := ht.ne'
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      have hpow : t ^ (n + 2) = t ^ n * t ^ 2 := by ring
      rw [hpow]
      field_simp
      ring
    have hcomb' := hcomb.congr_of_eventuallyEq heq.symm
    convert hcomb' using 1
    dsimp only [p]
    have hpow1 : x ^ (-(n : ℤ) - 1) = (x ^ (n + 1))⁻¹ := by
      have : (-(n : ℤ) - 1 : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    have hpow2 : x ^ (-((n + 2 : ℕ) : ℤ) - 1) = (x ^ (n + 3))⁻¹ := by
      have : (-((n + 2 : ℕ) : ℤ) - 1 : ℤ) = -((n + 3 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow1, hpow2]
    push_cast
    field_simp
    ring
  -- Show p(h) = 0
  have hdenom_pos : 0 < (n : ℝ) - ((n : ℝ) + 2) * z / h ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : h ^ (n + 1) / ((n : ℝ) - ((n : ℝ) + 2) * z / h ^ 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (pow_pos hh (n + 1)).le hle
    linarith
  have hph : p h = 0 := by
    dsimp only [p]
    have hmul : k * ((n : ℝ) - ((n : ℝ) + 2) * z / h ^ 2) = h ^ (n + 1) := by
      rw [hkeq, div_mul_cancel₀ _ hdenom_pos.ne']
    have h1 : h ^ (n + 3) = h ^ (n + 1) * h ^ 2 := by ring
    rw [h1, ← hmul]
    field_simp
    ring
  -- Derivative of p: p'(x) = x * ((n+3) x^(n+1) - 2 n k)
  -- Since x ↦ (n+3) x^(n+1) - 2 n k is strictly increasing on (0, ∞), p'(x) has a unique sign change (- then +).
  -- Let r0 = (2 n k / (n + 3))^(1 / (n + 1)) > 0.
  -- Case 1: p'(h) < 0 would mean p > 0 on (0, h) near h, wait: since p(h) = 0 and p decreases then increases:
  -- For any x > 0, let's check sign of p'(h) = h * ((n+3) h^(n+1) - 2 n k):
  have hderiv_p : ∀ x : ℝ, HasDerivAt p (((n : ℝ) + 3) * x ^ (n + 2) - 2 * (n : ℝ) * k * x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ (n + 3)) (((n + 3 : ℕ) : ℝ) * x ^ (n + 2)) x :=
      hasDerivAt_pow (n + 3) x
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℝ) * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun _ : ℝ => ((n : ℝ) + 2) * k * z) 0 x := hasDerivAt_const x _
    have hc := (h1.sub (h2.const_mul ((n : ℝ) * k))).add h3
    convert hc using 1
    push_cast
    ring
  -- Prove p(x) ≥ 0 for all x ≥ h, and if p(x) ≤ 0 on some subinterval [r, h] with a < r then g(x) ≥ g(h) on [a, h].
  -- In fact: p is strictly convex? Better: p'(x) / x = (n+3) x^(n+1) - 2 n k is strictly increasing on (0, ∞).
  -- Let's check sign of (n+3) h^(n+1) - 2 n k:
  have hcrit_nonneg : 0 ≤ ((n : ℝ) + 3) * h ^ (n + 1) - 2 * (n : ℝ) * k := by
    -- If it were < 0, then for all t ∈ (0, h), p'(t) < 0, so p is strictly decreasing on [a, h],
    -- hence p(t) > p(h) = 0 on [a, h), so g'(t) > 0 on [a, h), so g(a) < g(h), contradicting hga!
    by_contra hlt
    push Not at hlt
    have hp_pos : ∀ t ∈ Set.Ico a h, 0 < p t := by
      intro t ht
      have hdec : StrictAntiOn p (Set.Icc t h) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc t h) ?_ ?_
        · exact fun u _ => (hderiv_p u).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hderiv_p u).deriv]
          have hu0 : 0 < u := lt_of_lt_of_le ha (le_trans ht.1 hu.1.le)
          have hpow : u ^ (n + 1) < h ^ (n + 1) := pow_lt_pow_left₀ hu.2 hu0.le (by omega)
          have hfac : ((n : ℝ) + 3) * u ^ (n + 1) - 2 * (n : ℝ) * k < 0 := by nlinarith
          have hrew : ((n : ℝ) + 3) * u ^ (n + 2) - 2 * (n : ℝ) * k * u =
              u * (((n : ℝ) + 3) * u ^ (n + 1) - 2 * (n : ℝ) * k) := by ring
          rw [hrew]
          exact mul_neg_of_pos_of_neg hu0 hfac
      have := hdec (Set.left_mem_Icc.mpr ht.2.le) (Set.right_mem_Icc.mpr ht.2.le) ht.2
      linarith
    have hg_inc : MonotoneOn g (Set.Icc a h) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a h) ?_ ?_ ?_
      · intro u hu
        exact (hderiv u (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact (hderiv u (lt_trans ha hu.1)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := lt_trans ha hu.1
        rw [(hderiv u hu0).deriv]
        exact div_nonneg (hp_pos u ⟨hu.1.le, hu.2⟩).le (pow_pos hu0 (n + 3)).le
    have hle := hg_inc (Set.left_mem_Icc.mpr hah.le) (Set.right_mem_Icc.mpr hah.le) hah.le
    exact absurd hga (not_lt.mpr hle)
  -- Now for x ≥ h: p'(u) > 0 for all u > h, so p(u) ≥ p(h) = 0 on [h, ∞), hence g'(u) ≥ 0 on [h, ∞), so g(x) ≥ g(h)!
  have hp_nonneg_ge : ∀ u : ℝ, h ≤ u → 0 ≤ p u := by
    intro u hu
    have hinc : MonotoneOn p (Set.Icc h u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc h u) ?_ ?_ ?_
      · exact fun t _ => (hderiv_p t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv_p t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv_p t).deriv]
        have ht0 : 0 < t := lt_trans hh ht.1
        have hpow : h ^ (n + 1) ≤ t ^ (n + 1) := pow_le_pow_left₀ hh.le ht.1.le (n + 1)
        have hrew : ((n : ℝ) + 3) * t ^ (n + 2) - 2 * (n : ℝ) * k * t =
            t * (((n : ℝ) + 3) * t ^ (n + 1) - 2 * (n : ℝ) * k) := by ring
        rw [hrew]
        exact mul_nonneg ht0.le (by nlinarith)
    have := hinc (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    linarith
  -- Now take any x ≥ a!
  intro x hx
  rcases le_total h x with hxh | hxh
  · -- x ≥ h: g is monotone on [h, x]
    have hg_inc : MonotoneOn g (Set.Icc h x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc h x) ?_ ?_ ?_
      · intro u hu
        exact (hderiv u (lt_of_lt_of_le hh hu.1)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact (hderiv u (lt_trans hh hu.1)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := lt_trans hh hu.1
        rw [(hderiv u hu0).deriv]
        exact div_nonneg (hp_nonneg_ge u hu.1.le) (pow_pos hu0 (n + 3)).le
    exact hg_inc (Set.left_mem_Icc.mpr hxh) (Set.right_mem_Icc.mpr hxh) hxh
  · -- a ≤ x ≤ h: suppose for contradiction g(x) < g(h).
    -- Since g is continuous on [a, h], g attains its minimum on [a, h] at some c ∈ (a, h) (since g(x) < g(h) < g(a)).
    -- At an interior local min c ∈ (a, h), g'(c) = 0, so p(c) = 0!
    -- Wait: p(c) = 0 and p(h) = 0 with c < h, and p'(u) has at most one zero r0 (changing sign - to +):
    -- Wait: if p(c) = 0 and p(h) = 0 with c < h, then by Rolle's theorem p'(r0) = 0 for some r0 ∈ (c, h).
    -- Then on (c, r0), p' < 0 so p < 0; on (r0, h), p' > 0 so p < 0 (since p(h) = 0)!
    -- Thus p(u) < 0 on ALL of (c, h), which means g'(u) < 0 on ALL of (c, h), so g(c) > g(h)!! CONTRADICTION!
    by_contra hlt
    push Not at hlt
    have hcont : ContinuousOn g (Set.Icc a h) :=
      fun u hu => (hderiv u (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hah.le) hcont
    have hcg_lt_h : g c < g h := lt_of_le_of_lt (hc_min ⟨hx, hxh⟩) hlt
    have hca : a < c := by
      rcases hc_mem.1.eq_or_lt with rfl | h
      · linarith
      · exact h
    have hch : c < h := by
      rcases hc_mem.2.eq_or_lt with rfl | h
      · exact absurd hcg_lt_h (lt_irrefl _)
      · exact h
    have hc_isMin : IsLocalMin g c :=
      hc_min.isLocalMin (Icc_mem_nhds hca hch)
    have hgc' : deriv g c = 0 := hc_isMin.deriv_eq_zero
    have hc0 : 0 < c := lt_trans ha hca
    rw [(hderiv c hc0).deriv, div_eq_zero_iff] at hgc'
    have hpc : p c = 0 := hgc'.resolve_right (pow_pos hc0 (n + 3)).ne'
    -- By Rolle's theorem on [c, h], ∃ r0 ∈ (c, h) with p'(r0) = 0.
    obtain ⟨r0, ⟨hcr0, hr0h⟩, hpr0⟩ :=
      exists_deriv_eq_zero hch (fun u _ => (hderiv_p u).continuousAt.continuousWithinAt) (by rw [hpc, hph])
    rw [(hderiv_p r0).deriv] at hpr0
    have hr0_pos : 0 < r0 := lt_trans hc0 hcr0
    have hfac0 : ((n : ℝ) + 3) * r0 ^ (n + 1) - 2 * (n : ℝ) * k = 0 := by
      have hrew : ((n : ℝ) + 3) * r0 ^ (n + 2) - 2 * (n : ℝ) * k * r0 =
          r0 * (((n : ℝ) + 3) * r0 ^ (n + 1) - 2 * (n : ℝ) * k) := by ring
      rw [hrew, mul_eq_zero] at hpr0
      exact hpr0.resolve_left hr0_pos.ne'
    -- Therefore p(u) ≤ 0 on ALL of [c, h]!
    have hp_nonpos : ∀ u ∈ Set.Icc c h, p u ≤ 0 := by
      intro u hu
      rcases le_total u r0 with hur | hur
      · -- On [c, u] ⊆ [c, r0], p' ≤ 0, so p(u) ≤ p(c) = 0
        have hdec : AntitoneOn p (Set.Icc c u) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc c u) ?_ ?_ ?_
          · exact fun t _ => (hderiv_p t).continuousAt.continuousWithinAt
          · exact fun t _ => (hderiv_p t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            rw [(hderiv_p t).deriv]
            have ht0 : 0 < t := lt_trans hc0 ht.1
            have hpow : t ^ (n + 1) ≤ r0 ^ (n + 1) := pow_le_pow_left₀ ht0.le (le_trans ht.2.le hur) (n + 1)
            have hrew : ((n : ℝ) + 3) * t ^ (n + 2) - 2 * (n : ℝ) * k * t =
                t * (((n : ℝ) + 3) * t ^ (n + 1) - 2 * (n : ℝ) * k) := by ring
            rw [hrew]
            exact mul_nonpos_of_nonneg_of_nonpos ht0.le (by nlinarith)
        have := hdec (Set.left_mem_Icc.mpr hu.1) (Set.right_mem_Icc.mpr hu.1) hu.1
        linarith
      · -- On [u, h] ⊆ [r0, h], p' ≥ 0, so p(u) ≤ p(h) = 0
        have hinc : MonotoneOn p (Set.Icc u h) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc u h) ?_ ?_ ?_
          · exact fun t _ => (hderiv_p t).continuousAt.continuousWithinAt
          · exact fun t _ => (hderiv_p t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            rw [(hderiv_p t).deriv]
            have ht0 : 0 < t := lt_of_lt_of_le hr0_pos (le_trans hur ht.1.le)
            have hpow : r0 ^ (n + 1) ≤ t ^ (n + 1) := pow_le_pow_left₀ hr0_pos.le (le_trans hur ht.1.le) (n + 1)
            have hrew : ((n : ℝ) + 3) * t ^ (n + 2) - 2 * (n : ℝ) * k * t =
                t * (((n : ℝ) + 3) * t ^ (n + 1) - 2 * (n : ℝ) * k) := by ring
            rw [hrew]
            exact mul_nonneg ht0.le (by nlinarith)
        have := hinc (Set.left_mem_Icc.mpr hu.2) (Set.right_mem_Icc.mpr hu.2) hu.2
        linarith
    -- Hence g is antitone on [c, h], so g(h) ≤ g(c), contradicting g(c) < g(h)!
    have hg_dec : AntitoneOn g (Set.Icc c h) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc c h) ?_ ?_ ?_
      · exact hcont.mono (Set.Icc_subset_Icc hca.le le_rfl)
      · intro u hu
        rw [interior_Icc] at hu
        exact (hderiv u (lt_trans hc0 hu.1)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := lt_trans hc0 hu.1
        rw [(hderiv u hu0).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (hp_nonpos u ⟨hu.1.le, hu.2.le⟩) (pow_pos hu0 (n + 3)).le
    have := hg_dec (Set.left_mem_Icc.mpr hch.le) (Set.right_mem_Icc.mpr hch.le) hch.le
    linarith

/-- **Proposition 4.1 for `n = 11, 12`:** For any origin-symmetric isotropic convex body `K`,
`QVal K ≤ TConst n → AConst n < meanGauge K`. -/
theorem prop_4_1_lower_11_12 {n : ℕ} (hn : n = 11 ∨ n = 12)
    {K : Set (Vec n)} (hiso : IsIsotropicBody K)
    (hQ : QVal K ≤ TConst n) :
    AConst n < meanGauge K := by
  have h3 : 3 ≤ n := by omega
  have ha_pos : 0 < aConst n := by unfold aConst; positivity
  obtain ⟨hz, hza, hah, hk, hkeq, hga, hmain⟩ := Cert.dim11_12_arithmetic hn
  set h : ℝ := (Cert.dim11_12_h n : ℝ)
  set z : ℝ := (Cert.dim11_12_z n : ℝ)
  set k : ℝ := (Cert.dim11_12_k n : ℝ)
  have hmin := tangent_min_on_Ici (by omega) ha_pos hz hza hah hk hkeq hga
  -- Pointwise: g(h) ≤ X(θ) + k X(θ)^(-n) - k z X(θ)^(-(n+2))
  have hpt : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      h + k * h ^ (-(n : ℤ)) * (1 - z / h ^ 2) ≤
        scaledGauge K θ + k * (scaledGauge K θ) ^ (-(n : ℝ)) -
          k * z * (scaledGauge K θ) ^ (-((n : ℝ) + 2)) := by
    intro θ
    have hX := (Spherical.scaledGauge_bounds h3 hiso θ).1
    have hXpos : 0 < scaledGauge K θ := lt_of_lt_of_le ha_pos hX
    have hle := hmin (scaledGauge K θ) hX
    have hr1 : (scaledGauge K θ) ^ (-(n : ℤ)) = (scaledGauge K θ) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_intCast]; norm_cast
    have hr2 : (scaledGauge K θ) ^ (-(n : ℤ)) / (scaledGauge K θ) ^ 2 =
        (scaledGauge K θ) ^ (-((n : ℝ) + 2)) := by
      rw [hr1, show ((scaledGauge K θ) ^ 2 : ℝ) = (scaledGauge K θ) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_sub hXpos]
      congr 1; ring
    have heq : scaledGauge K θ + k * (scaledGauge K θ) ^ (-(n : ℤ)) * (1 - z / (scaledGauge K θ) ^ 2) =
        scaledGauge K θ + k * (scaledGauge K θ) ^ (-(n : ℝ)) -
          k * z * (scaledGauge K θ) ^ (-((n : ℝ) + 2)) := by
      rw [← hr1, ← hr2]
      ring
    linarith
  -- Integrate over sphereProb n (probability measure!)
  obtain ⟨hi1, hi2, hi3⟩ := Spherical.scaledGauge_integrable h3 hiso
  have hprob : IsProbabilityMeasure (sphereProb n) := by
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
  have hi2' : Integrable (fun θ => k * (scaledGauge K θ) ^ (-(n : ℝ))) (sphereProb n) := hi2.const_mul k
  have hi3' : Integrable (fun θ => k * z * (scaledGauge K θ) ^ (-((n : ℝ) + 2))) (sphereProb n) :=
    hi3.const_mul (k * z)
  have hi12 : Integrable (fun θ => scaledGauge K θ + k * (scaledGauge K θ) ^ (-(n : ℝ))) (sphereProb n) :=
    hi1.add hi2'
  have hint_rhs : Integrable (fun θ =>
      scaledGauge K θ + k * (scaledGauge K θ) ^ (-(n : ℝ)) -
        k * z * (scaledGauge K θ) ^ (-((n : ℝ) + 2))) (sphereProb n) :=
    hi12.sub hi3'
  have hint_const : Integrable (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      h + k * h ^ (-(n : ℤ)) * (1 - z / h ^ 2)) (sphereProb n) := integrable_const _
  have hmono := integral_mono hint_const hint_rhs hpt
  rw [integral_const, probReal_univ, one_smul] at hmono
  have hrhs_eq : (∫ θ, (scaledGauge K θ + k * (scaledGauge K θ) ^ (-(n : ℝ)) -
      k * z * (scaledGauge K θ) ^ (-((n : ℝ) + 2))) ∂sphereProb n) =
      meanGauge K + k * QVal K -
        k * z * (∫ θ, (scaledGauge K θ) ^ (-((n : ℝ) + 2)) ∂sphereProb n) := by
    rw [integral_sub hi12 hi3', integral_add hi1 hi2', integral_const_mul, integral_const_mul]
    rfl
  rw [hrhs_eq] at hmono
  have htr := Spherical.eq_iso_trace (by omega) hiso
  rw [htr] at hmono
  have h1z : 0 ≤ 1 - z := by rcases hn with rfl | rfl <;> dsimp [z, Cert.dim11_12_z] <;> norm_num
  have hQmul : k * (1 - z) * QVal K ≤ k * (1 - z) * TConst n :=
    mul_le_mul_of_nonneg_left hQ (mul_nonneg hk.le h1z)
  linarith

end PowersSlicing.Proofs.SmallDim11_12
