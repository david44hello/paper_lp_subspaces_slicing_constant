-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Pointwise

namespace PowersSlicing.Proofs.Moments

/-! # Exact Beta/Gamma Moment Ratios and Quarter-Power Monotonicity (§2–§3)

Proves:
1. `unifIntervalExp_pow4`: `E[I^4] = 9/5` for `I ~ Unif[0, √3]`.
2. `densRef_moment_ratio`: `E[Y_dens^p] / E[D_dens^p] = 1 / Γ(1 + p/2)` for `p ≥ 0`,
   giving `A_dens = 2/√π`, `B_dens^4 = 5/3`, and the quarter-power condition (2.1) at `d = B_dens`.
3. `bodyRef_moment_ratio` (`eq:ratio`): for `n ≥ 3` and `p ≥ 0`,
   `E[Y_body^p] / E[D_body^p] = a_n^p * Γ((n+1+p)/2) / (Γ((n+1)/2) * Γ(1 + p/2))`,
   giving `A_body = AConst n` and `B_body^4 = (BConst n)^4`.
4. `quarter_power_bound` (`eq:quarter`): for `n ≥ 3`,
   `(E[Y_body^{1/4}] / E[D_body^{1/4}]) / A_n^{1/4} ≥ (9/8)/(3/2)^{1/4} > 1.09^{3/16}`
   via Mathlib's `Real.GammaSeq_tendsto_Gamma` (zero digamma library required!).
5. `volume_unitBall_eq_kappa`: `volume.real {x : Vec n | sqNormVec x ≤ 1} = kappa n`.
-/

/-! ### Auxiliary lemmas -/

private lemma Gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  have h : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

private lemma Gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
  have h : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0), Gamma_three_halves]
  ring

private lemma real_beta_integral_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (u - 1) * (1 - x) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  rw [← Complex.ofReal_inj]
  have hC := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ)
    (by simpa using hu) (by simpa using hv)
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_add, ← hC, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0, Complex.ofReal_cpow hx1]
  push_cast
  rfl

private lemma real_beta_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    real_beta_integral_Ioo hu hv]

private lemma integrable_abs_rpow_mul_exp_neg_sq_div_two {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun t : ℝ => |t| ^ p * Real.exp (-(t ^ 2) / 2)) := by
  set N : ℕ := ⌈p⌉₊
  have hpN : p ≤ (2 * N : ℕ) := by
    have h1 : p ≤ (N : ℝ) := Nat.le_ceil p
    have h2 : (N : ℝ) ≤ (2 * N : ℕ) := by push_cast; linarith
    exact h1.trans h2
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |t| ^ p * Real.exp (-(t ^ 2) / 2)) volume := by
    refine ((continuous_abs.measurable.pow_const p).mul ?_).aestronglyMeasurable
    exact (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).measurable
  have hdom : Integrable (fun t : ℝ => (1 + 4 ^ N * (N.factorial : ℝ)) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  have hpos : 0 ≤ |t| ^ p * Real.exp (-(t ^ 2) / 2) := by positivity
  rw [Real.norm_of_nonneg hpos]
  have hsplit : Real.exp (-(t ^ 2) / 2) = Real.exp (-(t ^ 2) / 4) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hpow : |t| ^ p ≤ 1 + (t ^ 2) ^ N := by
    by_cases ht : |t| ≤ 1
    · have : |t| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg t) ht hp
      linarith [pow_nonneg (sq_nonneg t) N]
    · push Not at ht
      have hle : |t| ^ p ≤ |t| ^ ((2 * N : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht.le hpN
      rw [Real.rpow_natCast, pow_mul, sq_abs] at hle
      linarith
  have hexp1 : (1 : ℝ) ≤ Real.exp (t ^ 2 / 4) := Real.one_le_exp (by positivity)
  have hexpN : (t ^ 2 / 4) ^ N / (N.factorial : ℝ) ≤ Real.exp (t ^ 2 / 4) :=
    Real.pow_div_factorial_le_exp (t ^ 2 / 4) (by positivity) N
  have ht2N : (t ^ 2) ^ N ≤ 4 ^ N * (N.factorial : ℝ) * Real.exp (t ^ 2 / 4) := by
    rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at hexpN
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ N)] at hexpN
    linarith
  have hsum : (1 + (t ^ 2) ^ N) * Real.exp (-(t ^ 2) / 4) ≤ 1 + 4 ^ N * (N.factorial : ℝ) := by
    have hinv : Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2) / 4) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    have hle1 : (1 + (t ^ 2) ^ N) ≤ (1 + 4 ^ N * (N.factorial : ℝ)) * Real.exp (t ^ 2 / 4) := by
      nlinarith
    calc (1 + (t ^ 2) ^ N) * Real.exp (-(t ^ 2) / 4)
        ≤ (1 + 4 ^ N * (N.factorial : ℝ)) * Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2) / 4) :=
          mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)
      _ = 1 + 4 ^ N * (N.factorial : ℝ) := by rw [mul_assoc, hinv, mul_one]
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans hsum

/-! ### Section 1: Uniform interval and density reference moments -/

theorem unifIntervalExp_pow4 :
    unifIntervalExp (fun t => t ^ 4) = 9 / 5 := by
  unfold unifIntervalExp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (Real.sqrt_nonneg 3),
    integral_pow]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [hsq]
      _ = 9 := by norm_num
  have h5 : Real.sqrt 3 ^ 5 = Real.sqrt 3 * 9 := by
    calc Real.sqrt 3 ^ 5 = Real.sqrt 3 * Real.sqrt 3 ^ 4 := by ring
      _ = Real.sqrt 3 * 9 := by rw [h4]
  simp only [Nat.reduceAdd, zero_pow (by norm_num : 5 ≠ 0), sub_zero, h5]
  field_simp [h3]
  norm_num

theorem densRefYExp_rpow {p : ℝ} (hp : 0 ≤ p) :
    densRefYExp 1 (fun t => t ^ p) = 2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) / Real.sqrt Real.pi := by
  unfold densRefYExp
  simp_rw [div_one]
  have hpull : (∫ t : ℝ, |t| ^ p * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, |t| ^ p * Real.exp (-(t ^ 2) / 2) := by
    rw [← integral_const_mul]
    congr 1; ext t; ring
  rw [hpull]
  have hint : Integrable (fun t : ℝ => |t| ^ p * Real.exp (-(t ^ 2) / 2)) :=
    integrable_abs_rpow_mul_exp_neg_sq_div_two hp
  have hsplit : (∫ t : ℝ, |t| ^ p * Real.exp (-(t ^ 2) / 2)) =
      2 * ∫ t in Ioi (0 : ℝ), t ^ p * Real.exp (-(1 / 2 : ℝ) * t ^ (2 : ℝ)) := by
    rw [← integral_add_compl measurableSet_Ioi hint]
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := Set.compl_Ioi
    rw [hcompl, integral_Iic_eq_integral_Iio]
    have hneg : (∫ t in Iio (0 : ℝ), |t| ^ p * Real.exp (-(t ^ 2) / 2)) =
        ∫ t in Ioi (0 : ℝ), |t| ^ p * Real.exp (-(t ^ 2) / 2) := by
      have himg : (fun t : ℝ => -t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨t, ht, htx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
        (neg_injective.injOn) (fun t : ℝ => |t| ^ p * Real.exp (-(t ^ 2) / 2))
      rw [himg] at hcov
      simpa [abs_neg, neg_sq] using hcov
    rw [hneg, ← two_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [abs_of_pos ht, Real.rpow_two]
    congr 2; ring
  rw [hsplit]
  have hgamma := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p) (b := 1 / 2)
    (by norm_num) (by linarith) (by norm_num)
  rw [hgamma]
  have h2pow : ((1 / 2 : ℝ) ^ (-(p + 1) / 2)) = 2 ^ (p / 2) * Real.sqrt 2 := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      show -(-(p + 1) / 2) = p / 2 + 1 / 2 by ring,
      Real.rpow_add two_pos, Real.sqrt_eq_rpow]
  rw [h2pow, Real.sqrt_mul zero_le_two]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hsq2, hsqpi]

theorem densRefDExp_rpow {p : ℝ} (hp : 0 ≤ p) :
    densRefDExp (fun t => t ^ p) = 2 ^ (-(p / 2)) * Real.Gamma (p + 1) := by
  unfold densRefDExp
  have hpull : (∫ t in Ioi (0 : ℝ), t ^ p * (Real.sqrt 2 * Real.exp (-(Real.sqrt 2) * t))) =
      Real.sqrt 2 * ∫ t in Ioi (0 : ℝ), t ^ p * Real.exp (-(Real.sqrt 2) * t ^ (1 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.rpow_one]
    ring
  rw [hpull]
  have hgamma := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := p) (b := Real.sqrt 2)
    (by norm_num) (by linarith) (by positivity)
  rw [hgamma]
  simp only [div_one, mul_one]
  rw [← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
  congr 1; ring

theorem densRef_moment_ratio {p : ℝ} (hp : 0 ≤ p) :
    densRefYExp 1 (fun t => t ^ p) / densRefDExp (fun t => t ^ p) =
      1 / Real.Gamma (1 + p / 2) := by
  rw [densRefYExp_rpow hp, densRefDExp_rpow hp]
  have hdup := Real.Gamma_mul_Gamma_add_half ((p + 1) / 2)
  have h1 : (p + 1) / 2 + 1 / 2 = 1 + p / 2 := by ring
  have h3 : 1 - 2 * ((p + 1) / 2) = -p := by ring
  have h2 : 2 * ((p + 1) / 2) = p + 1 := by ring
  rw [h1, h3, h2] at hdup
  have hGp1 : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGp2 : 0 < Real.Gamma (1 + p / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsqpi : 0 < Real.sqrt Real.pi := by positivity
  have h2pos : (0 : ℝ) < 2 ^ (-(p / 2)) := by positivity
  have h2mul : (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (-p) = (2 : ℝ) ^ (-(p / 2)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [div_div, div_eq_div_iff (by positivity) hGp2.ne']
  calc 2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + p / 2)
      = 2 ^ (p / 2) * (Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + p / 2)) := by ring
    _ = 2 ^ (p / 2) * (Real.Gamma (p + 1) * 2 ^ (-p) * Real.sqrt Real.pi) := by rw [hdup]
    _ = (2 ^ (p / 2) * 2 ^ (-p)) * Real.Gamma (p + 1) * Real.sqrt Real.pi := by ring
    _ = 2 ^ (-(p / 2)) * Real.Gamma (p + 1) * Real.sqrt Real.pi := by rw [h2mul]
    _ = 1 * (Real.sqrt Real.pi * (2 ^ (-(p / 2)) * Real.Gamma (p + 1))) := by ring

theorem densRef_A :
    densRefYExp 1 id / densRefDExp id = 2 / Real.sqrt Real.pi := by
  have hfun : (id : ℝ → ℝ) = fun t : ℝ => t ^ (1 : ℝ) := by
    ext t; simp [Real.rpow_one]
  rw [hfun, densRef_moment_ratio zero_le_one]
  have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [h32, Gamma_three_halves]
  have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hsqpi]

theorem densRef_B4 :
    densRefYExp 1 (fun t => t ^ 4) / unifIntervalExp (fun t => t ^ 4) = 5 / 3 := by
  have hfun : (fun t : ℝ => t ^ (4 : ℕ)) = fun t : ℝ => t ^ (4 : ℝ) := by
    ext t; exact (Real.rpow_natCast t 4).symm
  rw [unifIntervalExp_pow4, hfun, densRefYExp_rpow (by norm_num : (0 : ℝ) ≤ 4)]
  have h42 : (4 : ℝ) / 2 = (2 : ℕ) := by norm_num
  have h52 : ((4 : ℝ) + 1) / 2 = 5 / 2 := by norm_num
  rw [h42, Real.rpow_natCast, h52, Gamma_five_halves]
  have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hsqpi]
  norm_num

theorem densRef_quarter_cond :
    let A := 2 / Real.sqrt Real.pi
    let B := (5 / 3 : ℝ) ^ ((1 : ℝ) / 4)
    A < B ∧
    A * B ^ ((1 / 4 : ℝ) - 1) ≤
      densRefYExp 1 (fun t => t ^ (1 / 4 : ℝ)) / densRefDExp (fun t => t ^ (1 / 4 : ℝ)) := by
  intro A B
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hBpos : 0 < B := by dsimp only [B]; positivity
  have hAB : A < B := by
    have h4 : A ^ (4 : ℕ) < B ^ (4 : ℕ) := by
      have hB4 : B ^ (4 : ℕ) = 5 / 3 := by
        dsimp only [B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 3)]
        norm_num
      have hA4 : A ^ (4 : ℕ) = 16 / Real.pi ^ 2 := by
        dsimp only [A]
        rw [div_pow, show (Real.sqrt Real.pi) ^ 4 = ((Real.sqrt Real.pi) ^ 2) ^ 2 by ring,
          Real.sq_sqrt Real.pi_nonneg]
        norm_num
      rw [hA4, hB4, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 4 hBpos.le h4
  refine ⟨hAB, ?_⟩
  rw [densRef_moment_ratio (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hstep1 : A * B ^ ((1 / 4 : ℝ) - 1) ≤ A ^ (1 / 4 : ℝ) := by
    have hle : B ^ ((1 / 4 : ℝ) - 1) ≤ A ^ ((1 / 4 : ℝ) - 1) :=
      Real.rpow_le_rpow_of_nonpos hApos hAB.le (by norm_num)
    calc A * B ^ ((1 / 4 : ℝ) - 1)
        ≤ A * A ^ ((1 / 4 : ℝ) - 1) := mul_le_mul_of_nonneg_left hle hApos.le
      _ = A ^ (1 : ℝ) * A ^ ((1 / 4 : ℝ) - 1) := by rw [Real.rpow_one]
      _ = A ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hApos]; congr 1; ring
  refine hstep1.trans ?_
  have hA_eq : A = (Real.Gamma (3 / 2 : ℝ))⁻¹ := by
    dsimp only [A]
    rw [Gamma_three_halves]
    have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [hsqpi]
  have h98 : (1 : ℝ) + (1 / 4 : ℝ) / 2 = 9 / 8 := by norm_num
  rw [h98, hA_eq, one_div (Real.Gamma (9 / 8 : ℝ))]
  have hG32 : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG98 : 0 < Real.Gamma (9 / 8 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hconv := Real.convexOn_log_Gamma.2
    (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3 / 2))
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1)
  simp only [Function.comp_apply, smul_eq_mul, Real.Gamma_one, Real.log_one, mul_zero,
    zero_add] at hconv
  have hpt : (3 / 4 : ℝ) * 1 + (1 / 4 : ℝ) * (3 / 2) = 9 / 8 := by norm_num
  rw [hpt] at hconv
  have hleG : Real.Gamma (9 / 8 : ℝ) ≤ Real.Gamma (3 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.log_le_log_iff hG98 (Real.rpow_pos_of_pos hG32 _), Real.log_rpow hG32]
    exact hconv
  rw [Real.inv_rpow hG32.le]
  exact inv_anti₀ hG98 hleG

/-! ### Section 2: Volume of Euclidean unit ball and body reference moments -/

theorem volume_unitBall_eq_kappa (n : ℕ) :
    volume.real {x : Vec n | sqNormVec x ≤ 1} = kappa n := by
  cases n with
  | zero =>
    have hset : {x : Vec 0 | sqNormVec x ≤ 1} = Set.univ := by
      ext x; simp [sqNormVec, innerVec]
    rw [hset, Measure.real, Measure.volume_pi_eq_dirac (0 : Vec 0)]
    simp [kappa]
  | succ m =>
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    have hpre : {x : Vec (m + 1) | sqNormVec x ≤ 1} =
        (@WithLp.toLp 2 (Fin (m + 1) → ℝ)) ⁻¹'
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
      simp [sqNormVec, innerVec, sq]
    rw [Measure.real, hpre,
      (PiLp.volume_preserving_toLp (Fin (m + 1))).measure_preimage
        measurableSet_closedBall.nullMeasurableSet,
      EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    unfold kappa
    have hpow : (Real.sqrt Real.pi) ^ (m + 1) = Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
      congr 1; ring
    rw [hpow, add_comm (((m + 1 : ℕ) : ℝ) / 2) 1]

private lemma volume_ball_eq_rpow_mul_kappa (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real {x : Vec n | sqNormVec x ≤ r ^ 2} = r ^ n * kappa n := by
  by_cases hr0 : r = 0
  · subst hr0
    cases n with
    | zero =>
      have hset : {x : Vec 0 | sqNormVec x ≤ 0 ^ 2} = Set.univ := by
        ext x; simp [sqNormVec, innerVec]
      rw [hset, Measure.real, Measure.volume_pi_eq_dirac (0 : Vec 0)]
      simp [kappa]
    | succ m =>
      have hset : {x : Vec (m + 1) | sqNormVec x ≤ 0 ^ 2} = {(0 : Vec (m + 1))} := by
        ext x
        simp only [Set.mem_ofPred_eq, sq, mul_zero, Set.mem_singleton_iff]
        constructor
        · intro hx
          ext i
          have hsum : ∑ j : Fin (m + 1), x j * x j ≤ 0 := hx
          have hnonneg : ∀ j : Fin (m + 1), 0 ≤ x j * x j := fun j => mul_self_nonneg (x j)
          have hzero : x i * x i = 0 :=
            le_antisymm ((Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans hsum)
              (hnonneg i)
          exact mul_self_eq_zero.mp hzero
        · rintro rfl; simp [sqNormVec, innerVec]
      rw [hset, Measure.real]
      simp [zero_pow (Nat.succ_ne_zero m)]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have himg : {x : Vec n | sqNormVec x ≤ r ^ 2} =
        r • {x : Vec n | sqNormVec x ≤ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨r⁻¹ • x, ?_, by simp [hrpos.ne']⟩
        have hsq : sqNormVec (r⁻¹ • x) = (r⁻¹) ^ 2 * sqNormVec x := by
          simp only [sqNormVec, innerVec, Pi.smul_apply, smul_eq_mul, sq]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [hsq, inv_pow]
        calc (r ^ 2)⁻¹ * sqNormVec x ≤ (r ^ 2)⁻¹ * r ^ 2 :=
              mul_le_mul_of_nonneg_left hx (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      · rintro ⟨y, hy, rfl⟩
        have hsq : sqNormVec (r • y) = r ^ 2 * sqNormVec y := by
          simp only [sqNormVec, innerVec, Pi.smul_apply, smul_eq_mul, sq]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [hsq]
        calc r ^ 2 * sqNormVec y ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hy (by positivity)
          _ = r ^ 2 := mul_one _
    rw [himg, Measure.real, Measure.addHaar_smul volume r, abs_of_pos (pow_pos hrpos _)]
    simp only [Module.finrank_pi, Fintype.card_fin]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact congrArg (r ^ n * ·) (volume_unitBall_eq_kappa n)

private lemma bodyRefDExp_rpow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    bodyRefDExp n (fun t => t ^ p) =
      (HConst n) ^ p *
        (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + p + 1)) := by
  unfold bodyRefDExp
  have hH : 0 < HConst n := by unfold HConst; positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => t ^ p * ((n : ℝ) / HConst n * (1 - t / HConst n) ^ (n - 1)))
    (a := 0) (b := 1) hH.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have heq : (∫ t in (0 : ℝ)..HConst n,
        t ^ p * ((n : ℝ) / HConst n * (1 - t / HConst n) ^ (n - 1))) =
      HConst n * ∫ u in (0 : ℝ)..1,
        (HConst n * u) ^ p * ((n : ℝ) / HConst n * (1 - HConst n * u / HConst n) ^ (n - 1)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
  rw [heq]
  have hcongr : (∫ u in (0 : ℝ)..1,
        (HConst n * u) ^ p * ((n : ℝ) / HConst n * (1 - HConst n * u / HConst n) ^ (n - 1))) =
      (HConst n) ^ p * ((n : ℝ) / HConst n) *
        ∫ u in (0 : ℝ)..1, u ^ ((p + 1) - 1) * (1 - u) ^ ((n : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    rw [Real.mul_rpow hH.le hu0, mul_div_cancel_left₀ u hH.ne', add_sub_cancel_right]
    have hpow : (1 - u) ^ (n - 1 : ℕ) = (1 - u) ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    rw [hpow]
    ring
  rw [hcongr, real_beta_integral (by linarith : 0 < p + 1) (by positivity : 0 < (n : ℝ))]
  have hGn : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma n :=
    Real.Gamma_add_one (by positivity : (n : ℝ) ≠ 0)
  rw [hGn, show p + 1 + (n : ℝ) = (n : ℝ) + p + 1 by ring]
  field_simp [hH.ne']

private lemma integral_Ioo_rpow_mul_one_sub_sq {m : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    ∫ s in Ioo (0 : ℝ) 1, s ^ p * (1 - s ^ 2) ^ ((m : ℝ) / 2) =
      (1 / 2 : ℝ) * (Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + (m : ℝ) / 2) /
        Real.Gamma (1 + ((m : ℝ) + 1 + p) / 2)) := by
  have himg : (fun s : ℝ => s ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
      rw [Real.sqrt_lt' one_pos]; simpa using hu1
  have hinj : InjOn (fun s : ℝ => s ^ 2) (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have h1 : x ^ 2 = y ^ 2 := hxy
    nlinarith [hx.1, hy.1]
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * s) (Ioo 0 1) s := by
    intro s _
    simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj
    (fun u : ℝ => (1 / 2 : ℝ) * (u ^ ((p + 1) / 2 - 1) * (1 - u) ^ ((1 + (m : ℝ) / 2) - 1)))
  rw [himg, integral_const_mul,
    real_beta_integral_Ioo (by linarith : 0 < (p + 1) / 2) (by positivity : 0 < 1 + (m : ℝ) / 2)] at hcov
  have hsum : (p + 1) / 2 + (1 + (m : ℝ) / 2) = 1 + ((m : ℝ) + 1 + p) / 2 := by ring
  rw [hsum] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  simp only [smul_eq_mul, abs_of_pos (mul_pos two_pos hs.1), add_sub_cancel_left]
  have hs2 : (s ^ 2) ^ ((p + 1) / 2 - 1) = s ^ (p - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
    congr 1; push_cast; ring
  rw [hs2]
  have hsp : s * s ^ (p - 1) = s ^ p := by
    rw [Real.rpow_sub hs.1, Real.rpow_one, mul_div_cancel₀ _ hs.1.ne']
  calc s ^ p * (1 - s ^ 2) ^ ((m : ℝ) / 2)
      = (s * s ^ (p - 1)) * (1 - s ^ 2) ^ ((m : ℝ) / 2) := by rw [hsp]
    _ = 2 * s * (1 / 2 * (s ^ (p - 1) * (1 - s ^ 2) ^ ((m : ℝ) / 2))) := by ring

private lemma bodyRefYExp_rpow {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    bodyRefYExp n (by omega) 1 (fun t => t ^ p) =
      ((n : ℝ) + 2) ^ (p / 2) * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + (n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (1 + ((n : ℝ) + p) / 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold bodyRefYExp unifDensity
  set R : ℝ := Real.sqrt (((m + 1 : ℕ) : ℝ) + 2)
  have hRpos : 0 < R := by dsimp only [R]; positivity
  have hRsq : R ^ 2 = ((m + 1 : ℕ) : ℝ) + 2 := Real.sq_sqrt (by positivity)
  have hscaled : scaledBall (m + 1) = {x : Vec (m + 1) | sqNormVec x ≤ R ^ 2} := by
    ext x; simp [scaledBall, hRsq]
  have hvol : volume.real (scaledBall (m + 1)) = R ^ (m + 1) * kappa (m + 1) := by
    rw [hscaled, volume_ball_eq_rpow_mul_kappa (m + 1) hRpos.le]
  have hpull : (∫ x : Vec (m + 1),
        (|x ⟨0, Nat.succ_pos m⟩| / 1) ^ p *
          (scaledBall (m + 1)).indicator (fun _ => (volume.real (scaledBall (m + 1)))⁻¹) x) =
      (volume.real (scaledBall (m + 1)))⁻¹ *
        ∫ x : Vec (m + 1), (scaledBall (m + 1)).indicator (fun x => |x 0| ^ p) x := by
    rw [← integral_const_mul]
    congr 1; ext x
    by_cases hx : x ∈ scaledBall (m + 1) <;> simp [hx]
    ring
  rw [hpull, hvol]
  -- Slice via `piFinSuccAbove 0`
  let S : Set (ℝ × Vec m) := {q | q.1 ^ 2 + sqNormVec q.2 ≤ R ^ 2}
  have hcontSq : Continuous (fun y : Vec m => sqNormVec y) := by
    unfold sqNormVec innerVec
    fun_prop
  have hmeasS : MeasurableSet S := by
    have hcont : Continuous (fun q : ℝ × Vec m => q.1 ^ 2 + sqNormVec q.2) :=
      (continuous_pow 2 |>.comp continuous_fst).add (hcontSq.comp continuous_snd)
    exact (isClosed_le hcont continuous_const).measurableSet
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hslice : (∫ x : Vec (m + 1), (scaledBall (m + 1)).indicator (fun x => |x 0| ^ p) x) =
      ∫ q : ℝ × Vec m, S.indicator (fun q => |q.1| ^ p) q := by
    symm
    rw [← he.integral_comp']
    congr 1; ext x
    have hx0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 x).1 = x 0 := rfl
    have hsq : sqNormVec x = (x 0) ^ 2 +
        sqNormVec (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 x).2 := by
      unfold sqNormVec innerVec
      rw [Fin.sum_univ_succ]
      simp [sq, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    have hmem : x ∈ scaledBall (m + 1) ↔
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 x ∈ S := by
      simp only [scaledBall, S, Set.mem_ofPred_eq, hRsq, hsq, hx0]
    by_cases hx : x ∈ scaledBall (m + 1)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx), hx0]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  rw [hslice]
  -- Integrability on ℝ × Vec m for Fubini
  have hintProd : Integrable (S.indicator (fun q : ℝ × Vec m => |q.1| ^ p)) := by
    let B : Set (ℝ × Vec m) := Icc (-R) R ×ˢ {y : Vec m | sqNormVec y ≤ R ^ 2}
    have hSB : S ⊆ B := by
      intro q hq
      have hq' : q.1 ^ 2 + sqNormVec q.2 ≤ R ^ 2 := hq
      have hy0 : 0 ≤ sqNormVec q.2 := by
        unfold sqNormVec innerVec; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (q.2 i)
      have hq1 : q.1 ^ 2 ≤ R ^ 2 := by linarith
      have habs : |q.1| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hRpos.le]
        exact Real.sqrt_le_sqrt hq1
      refine ⟨abs_le.mp habs, ?_⟩
      change sqNormVec q.2 ≤ R ^ 2
      linarith [sq_nonneg q.1]
    have hvolB : volume B < ⊤ := by
      change (volume.prod volume) B < ⊤
      rw [Measure.prod_prod]
      refine ENNReal.mul_lt_top (by simp [Real.volume_Icc]) ?_
      have hball : {y : Vec m | sqNormVec y ≤ R ^ 2} ⊆ Set.univ.pi fun _ : Fin m => Icc (-R) R := by
        intro y hy i _
        have hnonneg : ∀ j : Fin m, 0 ≤ y j * y j := fun j => mul_self_nonneg (y j)
        have hi : (y i) ^ 2 ≤ R ^ 2 := by
          rw [sq]
          exact (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans hy
        have habs : |y i| ≤ R := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hRpos.le]
          exact Real.sqrt_le_sqrt hi
        exact abs_le.mp habs
      refine lt_of_le_of_lt (measure_mono hball) ?_
      change Measure.pi (fun _ : Fin m => (volume : Measure ℝ)) (Set.univ.pi fun _ : Fin m => Icc (-R) R) < ⊤
      rw [Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
    have hdom : Integrable (B.indicator (fun _ : ℝ × Vec m => R ^ p)) :=
      (integrableOn_const (hs := hvolB.ne)).integrable_indicator
        (measurableSet_Icc.prod (isClosed_le hcontSq continuous_const).measurableSet)
    have hmeas : AEStronglyMeasurable (S.indicator (fun q : ℝ × Vec m => |q.1| ^ p)) volume :=
      (((continuous_abs.comp continuous_fst).measurable.pow_const p).indicator hmeasS).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hSB hq),
        Real.norm_of_nonneg (by positivity)]
      have habs : |q.1| ≤ R := abs_le.mpr (hSB hq).1
      exact Real.rpow_le_rpow (abs_nonneg _) habs hp
    · rw [Set.indicator_of_notMem hq, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) q
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hintProd]
  -- Evaluate the inner integral for each t
  have hinner : ∀ t : ℝ, (∫ y : Vec m, S.indicator (fun q => |q.1| ^ p) (t, y)) =
      (Icc (-R) R).indicator (fun t => |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m) t := by
    intro t
    by_cases ht : t ∈ Icc (-R) R
    · rw [Set.indicator_of_mem ht]
      have ht2 : t ^ 2 ≤ R ^ 2 := by
        have habs : |t| ≤ R := abs_le.mpr ht
        nlinarith [sq_abs t, abs_nonneg t, hRpos]
      have hsub : 0 ≤ R ^ 2 - t ^ 2 := sub_nonneg.mpr ht2
      have hsliceSet : {y : Vec m | (t, y) ∈ S} =
          {y : Vec m | sqNormVec y ≤ (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2} := by
        ext y
        simp only [S, Set.mem_ofPred_eq, Real.sq_sqrt hsub]
        constructor <;> intro h <;> linarith
      have hind : (fun y : Vec m => S.indicator (fun q => |q.1| ^ p) (t, y)) =
          {y : Vec m | sqNormVec y ≤ (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2}.indicator
            (fun _ => |t| ^ p) := by
        ext y
        by_cases hy : (t, y) ∈ S
        · have hy' : y ∈ {y : Vec m | sqNormVec y ≤ (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2} := by
            rw [← hsliceSet]; exact hy
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        · have hy' : y ∉ {y : Vec m | sqNormVec y ≤ (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2} := by
            rw [← hsliceSet]; exact hy
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
      rw [hind, integral_indicator_const _ (isClosed_le hcontSq continuous_const).measurableSet,
        smul_eq_mul, volume_ball_eq_rpow_mul_kappa m (Real.sqrt_nonneg _)]
      have hrt : (Real.sqrt (R ^ 2 - t ^ 2)) ^ m = (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hsub]
        congr 1; ring
      rw [hrt]; ring
    · rw [Set.indicator_of_notMem ht]
      have ht2 : R ^ 2 < t ^ 2 := by
        have habs : R < |t| := by
          by_contra h
          push Not at h
          exact ht (abs_le.mp h)
        nlinarith [sq_abs t, abs_nonneg t, hRpos]
      have hzero : (fun y : Vec m => S.indicator (fun q => |q.1| ^ p) (t, y)) = fun _ => 0 := by
        ext y
        have hnot : (t, y) ∉ S := by
          simp only [S, Set.mem_ofPred_eq, not_le]
          have hy0 : 0 ≤ sqNormVec y := by
            unfold sqNormVec innerVec; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
          linarith
        rw [Set.indicator_of_notMem hnot]
      rw [hzero, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  -- Split [-R, R] into [-R, 0] + [0, R] and use evenness
  have hcont : ContinuousOn (fun t : ℝ => |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m)
      (Icc (-R) R) := by
    have h1 : ContinuousOn (fun t : ℝ => |t| ^ p) (Icc (-R) R) := by
      by_cases hp0 : p = 0
      · subst hp0; simp only [Real.rpow_zero]; exact continuousOn_const
      · exact (continuous_abs.rpow_const (fun _ => Or.inr (lt_of_le_of_ne hp (Ne.symm hp0)).le)).continuousOn
    have h2 : ContinuousOn (fun t : ℝ => (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2)) (Icc (-R) R) := by
      refine (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun t _ => ?_
      exact Or.inr (by positivity)
    exact (h1.mul h2).mul continuousOn_const
  have hint1 : IntervalIntegrable (fun t : ℝ => |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m)
      volume (-R) 0 :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hRpos.le)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m)
      volume 0 R :=
    (hcont.mono (by rw [Set.uIcc_of_le hRpos.le]; exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : (∫ t in (-R)..0, |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m) =
      ∫ t in (0 : ℝ)..R, |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m) (a := 0) (b := R)
    simp only [abs_neg, neg_sq, neg_zero] at h
    exact h.symm
  rw [hneg, ← two_mul]
  -- Substitute t = R * s
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m)
    (a := 0) (b := 1) hRpos.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hscaledInt : (∫ t in (0 : ℝ)..R, |t| ^ p * (R ^ 2 - t ^ 2) ^ ((m : ℝ) / 2) * kappa m) =
      R * ∫ s in (0 : ℝ)..1, |(R * s)| ^ p * (R ^ 2 - (R * s) ^ 2) ^ ((m : ℝ) / 2) * kappa m := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
  rw [hscaledInt, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hpullR : (∫ s in Ioo (0 : ℝ) 1,
        |(R * s)| ^ p * (R ^ 2 - (R * s) ^ 2) ^ ((m : ℝ) / 2) * kappa m) =
      R ^ p * R ^ (m : ℝ) * kappa m *
        ∫ s in Ioo (0 : ℝ) 1, s ^ p * (1 - s ^ 2) ^ ((m : ℝ) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [abs_of_pos (mul_pos hRpos hs.1), Real.mul_rpow hRpos.le hs.1.le,
      show R ^ 2 - (R * s) ^ 2 = R ^ 2 * (1 - s ^ 2) by ring,
      Real.mul_rpow (sq_nonneg R) (sub_nonneg.mpr (by nlinarith [hs.1, hs.2]))]
    have hRm : (R ^ 2) ^ ((m : ℝ) / 2) = R ^ (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]; congr 1; push_cast; ring
    rw [hRm]; ring
  rw [hpullR, integral_Ioo_rpow_mul_one_sub_sq hp]
  -- Simplify powers of R, kappa, and pi
  have hGm : 0 < Real.Gamma (1 + (m : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGm1 : 0 < Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGmp : 0 < Real.Gamma (1 + (((m + 1 : ℕ) : ℝ) + p) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsqpi : 0 < Real.sqrt Real.pi := by positivity
  have hRpow : R ^ p = (((m + 1 : ℕ) : ℝ) + 2) ^ (p / 2) := by
    dsimp only [R]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hRcancel : (R ^ (m + 1))⁻¹ * (R * (R ^ p * R ^ (m : ℝ))) = R ^ p := by
    rw [Real.rpow_natCast, pow_succ]
    have hRm0 : R ^ m ≠ 0 := by positivity
    field_simp [hRpos.ne', hRm0]
  have hkappa_ratio : (kappa (m + 1))⁻¹ * (kappa m * Real.Gamma (1 + (m : ℝ) / 2)) =
      Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) / 2) / Real.sqrt Real.pi := by
    unfold kappa
    have hpi : Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) = Real.pi ^ ((m : ℝ) / 2) * Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      congr 1; push_cast; ring
    rw [hpi]
    have hpim : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := by positivity
    field_simp [hGm.ne', hGm1.ne', hsqpi.ne', hpim]
  have harg : (1 : ℝ) + ((m : ℝ) + 1 + p) / 2 = 1 + (((m + 1 : ℕ) : ℝ) + p) / 2 := by
    push_cast; ring
  rw [harg]
  calc (R ^ (m + 1) * kappa (m + 1))⁻¹ *
        (2 * (R * (R ^ p * R ^ (m : ℝ) * kappa m *
          (1 / 2 * (Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + (m : ℝ) / 2) /
            Real.Gamma (1 + (((m + 1 : ℕ) : ℝ) + p) / 2))))))
      = ((R ^ (m + 1))⁻¹ * (R * (R ^ p * R ^ (m : ℝ)))) *
          ((kappa (m + 1))⁻¹ * (kappa m * Real.Gamma (1 + (m : ℝ) / 2))) *
          (Real.Gamma ((p + 1) / 2) / Real.Gamma (1 + (((m + 1 : ℕ) : ℝ) + p) / 2)) := by
            rw [mul_inv]; ring
    _ = R ^ p * (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) / 2) / Real.sqrt Real.pi) *
          (Real.Gamma ((p + 1) / 2) / Real.Gamma (1 + (((m + 1 : ℕ) : ℝ) + p) / 2)) := by
            rw [hRcancel, hkappa_ratio]
    _ = (((m + 1 : ℕ) : ℝ) + 2) ^ (p / 2) * Real.Gamma ((p + 1) / 2) *
          Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + (((m + 1 : ℕ) : ℝ) + p) / 2)) := by
            rw [hRpow]; ring

theorem bodyRef_moment_ratio {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    bodyRefYExp n (by omega) 1 (fun t => t ^ p) / bodyRefDExp n (fun t => t ^ p) =
      (aConst n) ^ p * Real.Gamma (((n : ℝ) + 1 + p) / 2) /
        (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (1 + p / 2)) := by
  rw [bodyRefYExp_rpow hn hp, bodyRefDExp_rpow (by omega) hp]
  -- Ratio of prefactors: (n + 2)^(p/2) / (HConst n)^p = (aConst n)^p
  have hscale : ((n : ℝ) + 2) ^ (p / 2) / (HConst n) ^ p = (aConst n) ^ p := by
    unfold HConst aConst
    have h1 : Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ p =
        (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have h2 : Real.sqrt (2 / ((n : ℝ) + 1)) ^ p = (2 / ((n : ℝ) + 1)) ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [h1, h2, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn1, hn2]
  -- Three applications of Legendre duplication
  have hdup_p := Real.Gamma_mul_Gamma_add_half ((p + 1) / 2)
  rw [show (p + 1) / 2 + 1 / 2 = 1 + p / 2 by ring,
      show 1 - 2 * ((p + 1) / 2) = -p by ring,
      show 2 * ((p + 1) / 2) = p + 1 by ring] at hdup_p
  have hdup_n := Real.Gamma_mul_Gamma_add_half (((n : ℝ) + 1) / 2)
  rw [show ((n : ℝ) + 1) / 2 + 1 / 2 = 1 + (n : ℝ) / 2 by ring,
      show 1 - 2 * (((n : ℝ) + 1) / 2) = -(n : ℝ) by ring,
      show 2 * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 by ring] at hdup_n
  have hdup_np := Real.Gamma_mul_Gamma_add_half (((n : ℝ) + 1 + p) / 2)
  rw [show ((n : ℝ) + 1 + p) / 2 + 1 / 2 = 1 + ((n : ℝ) + p) / 2 by ring,
      show 1 - 2 * (((n : ℝ) + 1 + p) / 2) = -((n : ℝ) + p) by ring,
      show 2 * (((n : ℝ) + 1 + p) / 2) = (n : ℝ) + p + 1 by ring] at hdup_np
  -- Positivity of all Gamma factors and sqrt pi
  have hGp1 : Real.Gamma (p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGnp1 : Real.Gamma ((n : ℝ) + p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGp2 : Real.Gamma (1 + p / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn2 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG1np2 : Real.Gamma (1 + ((n : ℝ) + p) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hHp : (HConst n) ^ p ≠ 0 := by unfold HConst; positivity
  have hgamma_ratio :
      (Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + (n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (1 + ((n : ℝ) + p) / 2))) /
      (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + p + 1)) =
      Real.Gamma (((n : ℝ) + 1 + p) / 2) /
        (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (1 + p / 2)) := by
    have h2 : (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ) ^ (-((n : ℝ) + p)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hprod :
        Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + (n : ℝ) / 2) *
          Real.Gamma ((n : ℝ) + p + 1) *
          (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (1 + p / 2)) =
        Real.Gamma (((n : ℝ) + 1 + p) / 2) *
          (Real.sqrt Real.pi * Real.Gamma (1 + ((n : ℝ) + p) / 2) *
            (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1))) := by
      calc Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + (n : ℝ) / 2) *
            Real.Gamma ((n : ℝ) + p + 1) *
            (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (1 + p / 2))
          = (Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + p / 2)) *
              (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (1 + (n : ℝ) / 2)) *
              Real.Gamma ((n : ℝ) + p + 1) := by ring
        _ = (Real.Gamma (p + 1) * 2 ^ (-p) * Real.sqrt Real.pi) *
              (Real.Gamma ((n : ℝ) + 1) * 2 ^ (-(n : ℝ)) * Real.sqrt Real.pi) *
              Real.Gamma ((n : ℝ) + p + 1) := by rw [hdup_p, hdup_n]
        _ = (Real.Gamma ((n : ℝ) + p + 1) * (2 ^ (-p) * 2 ^ (-(n : ℝ))) * Real.sqrt Real.pi) *
              (Real.sqrt Real.pi * (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1))) := by ring
        _ = (Real.Gamma ((n : ℝ) + p + 1) * 2 ^ (-((n : ℝ) + p)) * Real.sqrt Real.pi) *
              (Real.sqrt Real.pi * (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1))) := by rw [h2]
        _ = (Real.Gamma (((n : ℝ) + 1 + p) / 2) * Real.Gamma (1 + ((n : ℝ) + p) / 2)) *
              (Real.sqrt Real.pi * (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1))) := by
                rw [← hdup_np]
        _ = Real.Gamma (((n : ℝ) + 1 + p) / 2) *
              (Real.sqrt Real.pi * Real.Gamma (1 + ((n : ℝ) + p) / 2) *
                (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1))) := by ring
    rw [div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
    exact hprod
  calc (((n : ℝ) + 2) ^ (p / 2) * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + (n : ℝ) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (1 + ((n : ℝ) + p) / 2))) /
        ((HConst n) ^ p *
          (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + p + 1)))
      = (((n : ℝ) + 2) ^ (p / 2) / (HConst n) ^ p) *
          ((Real.Gamma ((p + 1) / 2) * Real.Gamma (1 + (n : ℝ) / 2) /
            (Real.sqrt Real.pi * Real.Gamma (1 + ((n : ℝ) + p) / 2))) /
          (Real.Gamma (p + 1) * Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + p + 1))) := by
            ring
    _ = (aConst n) ^ p *
          (Real.Gamma (((n : ℝ) + 1 + p) / 2) /
            (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (1 + p / 2))) := by
            rw [hscale, hgamma_ratio]
    _ = (aConst n) ^ p * Real.Gamma (((n : ℝ) + 1 + p) / 2) /
          (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (1 + p / 2)) := by ring

theorem bodyRef_A {n : ℕ} (hn : 3 ≤ n) :
    bodyRefYExp n (by omega) 1 id / bodyRefDExp n id = AConst n := by
  have hfun : (id : ℝ → ℝ) = fun t : ℝ => t ^ (1 : ℝ) := by
    ext t; simp [Real.rpow_one]
  rw [hfun, bodyRef_moment_ratio hn zero_le_one, Real.rpow_one]
  unfold AConst betaConst
  have harg1 : ((n : ℝ) + 1 + 1) / 2 = (n : ℝ) / 2 + 1 := by ring
  have harg2 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [harg1, harg2, Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0), Gamma_three_halves]
  have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hGn : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hsqpi, hGn]

theorem bodyRef_B4 {n : ℕ} (hn : 3 ≤ n) :
    bodyRefYExp n (by omega) 1 (fun t => t ^ 4) / unifIntervalExp (fun t => t ^ 4) =
      (BConst n) ^ 4 := by
  have hfun : (fun t : ℝ => t ^ (4 : ℕ)) = fun t : ℝ => t ^ (4 : ℝ) := by
    ext t; exact (Real.rpow_natCast t 4).symm
  rw [unifIntervalExp_pow4, hfun, bodyRefYExp_rpow hn (by norm_num : (0 : ℝ) ≤ 4)]
  have hB4 : (BConst n) ^ 4 = 5 * ((n : ℝ) + 2) / (3 * ((n : ℝ) + 4)) := by
    unfold BConst
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hB4]
  have h42 : (4 : ℝ) / 2 = (2 : ℕ) := by norm_num
  have h52 : ((4 : ℝ) + 1) / 2 = 5 / 2 := by norm_num
  have hstep1 : 1 + ((n : ℝ) + 4) / 2 = (1 + (n : ℝ) / 2 + 1) + 1 := by ring
  have hG1 : Real.Gamma (1 + ((n : ℝ) + 4) / 2) =
      ((n : ℝ) + 4) / 2 * (((n : ℝ) + 2) / 2) * Real.Gamma (1 + (n : ℝ) / 2) := by
    rw [hstep1, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
    ring
  rw [h42, Real.rpow_natCast, h52, Gamma_five_halves, hG1]
  have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hGn : Real.Gamma (1 + (n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hsqpi, hGn, hn2, hn4]
  ring

/-! ### Section 3: Quarter-power monotonicity via Gauss's product (`Real.GammaSeq`) -/

private def RQuarter (z : ℝ) : ℝ :=
  Real.Gamma (z + 1 / 8) / (Real.Gamma z ^ (3 / 4 : ℝ) * Real.Gamma (z + 1 / 2) ^ (1 / 4 : ℝ))

private def RQuarterSeq (z : ℝ) (N : ℕ) : ℝ :=
  Real.GammaSeq (z + 1 / 8) N /
    (Real.GammaSeq z N ^ (3 / 4 : ℝ) * Real.GammaSeq (z + 1 / 2) N ^ (1 / 4 : ℝ))

private lemma g_antitoneOn :
    AntitoneOn (fun t : ℝ => (1 + t) ^ (1 / 4 : ℝ) / (1 + (1 / 4 : ℝ) * t)) (Ioi 0) := by
  let g : ℝ → ℝ := fun t => (1 + t) ^ (1 / 4 : ℝ) / (1 + (1 / 4 : ℝ) * t)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g
        ((1 / 4 : ℝ) * ((1 / 4 : ℝ) - 1) * t * (1 + t) ^ ((1 / 4 : ℝ) - 1) /
          (1 + (1 / 4 : ℝ) * t) ^ 2) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
    have ht4 : 0 < 1 + (1 / 4 : ℝ) * t := by linarith [mem_Ioi.mp ht]
    have hnum : HasDerivAt (fun s : ℝ => (1 + s) ^ (1 / 4 : ℝ))
        ((1 / 4 : ℝ) * (1 + t) ^ ((1 / 4 : ℝ) - 1)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      simpa using h1.rpow_const (Or.inl ht1.ne')
    have hden : HasDerivAt (fun s : ℝ => 1 + (1 / 4 : ℝ) * s) (1 / 4 : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 / 4 : ℝ)).const_add 1
    convert hnum.div hden ht4.ne' using 1
    have hpow : (1 + t) ^ (1 / 4 : ℝ) = (1 + t) ^ ((1 / 4 : ℝ) - 1) * (1 + t) := by
      rw [Real.rpow_sub ht1, Real.rpow_one, div_mul_cancel₀ _ ht1.ne']
    rw [hpow]
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Ioi (0 : ℝ) := interior_subset ht
    rw [(hderiv t ht').deriv]
    have htpos : 0 < t := ht'
    have h1t : 0 < 1 + t := by linarith
    have hpow : 0 < (1 + t) ^ ((1 / 4 : ℝ) - 1) := Real.rpow_pos_of_pos h1t _
    have hden : 0 < (1 + (1 / 4 : ℝ) * t) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le

private lemma RQuarter_factor_monotoneOn :
    MonotoneOn (fun u : ℝ => u ^ (3 / 4 : ℝ) * (u + 1 / 2) ^ (1 / 4 : ℝ) / (u + 1 / 8)) (Ioi 0) := by
  have heq : ∀ u ∈ Ioi (0 : ℝ),
      u ^ (3 / 4 : ℝ) * (u + 1 / 2) ^ (1 / 4 : ℝ) / (u + 1 / 8) =
        (1 + 1 / (2 * u)) ^ (1 / 4 : ℝ) / (1 + (1 / 4 : ℝ) * (1 / (2 * u))) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hnum : (1 + 1 / (2 * u)) ^ (1 / 4 : ℝ) = (u + 1 / 2) ^ (1 / 4 : ℝ) / u ^ (1 / 4 : ℝ) := by
      rw [← Real.div_rpow (by linarith) hu0.le]
      congr 1; field_simp [hu0.ne']
    have hden : 1 + (1 / 4 : ℝ) * (1 / (2 * u)) = (u + 1 / 8) / u := by
      field_simp [hu0.ne']; ring
    rw [hnum, hden, div_div_div_eq]
    have hup : u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u := by
      rw [← Real.rpow_add hu0]; norm_num
    have hu14 : u ^ (1 / 4 : ℝ) ≠ 0 := by positivity
    have hu18 : u + 1 / 8 ≠ 0 := by linarith
    rw [div_eq_div_iff hu18 (mul_ne_zero hu14 hu18)]
    calc u ^ (3 / 4 : ℝ) * (u + 1 / 2) ^ (1 / 4 : ℝ) * (u ^ (1 / 4 : ℝ) * (u + 1 / 8))
        = (u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) * (u + 1 / 2) ^ (1 / 4 : ℝ) * (u + 1 / 8) := by ring
      _ = (u + 1 / 2) ^ (1 / 4 : ℝ) * u * (u + 1 / 8) := by rw [hup]; ring
  intro u₁ hu₁ u₂ hu₂ hle
  dsimp only
  rw [heq u₁ hu₁, heq u₂ hu₂]
  have hu1 : 0 < u₁ := hu₁
  have hu2 : 0 < u₂ := hu₂
  have ht1 : 0 < 1 / (2 * u₁) := by positivity
  have ht2 : 0 < 1 / (2 * u₂) := by positivity
  have htle : 1 / (2 * u₂) ≤ 1 / (2 * u₁) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact g_antitoneOn ht2 ht1 htle

private lemma RQuarterSeq_eq_prod {z : ℝ} (hz : 0 < z) {N : ℕ} (hN : 1 ≤ N) :
    RQuarterSeq z N =
      ∏ k ∈ Finset.range (N + 1),
        ((z + k) ^ (3 / 4 : ℝ) * (z + 1 / 2 + k) ^ (1 / 4 : ℝ) / (z + 1 / 8 + k)) := by
  unfold RQuarterSeq Real.GammaSeq
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfact : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hP0 : ∀ k ∈ Finset.range (N + 1), 0 < z + (k : ℝ) := fun k _ => by positivity
  have hP1 : ∀ k ∈ Finset.range (N + 1), 0 < z + 1 / 2 + (k : ℝ) := fun k _ => by positivity
  have hP2 : ∀ k ∈ Finset.range (N + 1), 0 < z + 1 / 8 + (k : ℝ) := fun k _ => by positivity
  have hprod0 : 0 < ∏ k ∈ Finset.range (N + 1), (z + (k : ℝ)) := Finset.prod_pos hP0
  have hprod1 : 0 < ∏ k ∈ Finset.range (N + 1), (z + 1 / 2 + (k : ℝ)) := Finset.prod_pos hP1
  have hprod2 : 0 < ∏ k ∈ Finset.range (N + 1), (z + 1 / 8 + (k : ℝ)) := Finset.prod_pos hP2
  rw [Real.div_rpow (by positivity) hprod0.le,
      Real.div_rpow (by positivity) hprod1.le,
      Real.mul_rpow (by positivity) hfact.le,
      Real.mul_rpow (by positivity) hfact.le,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le]
  have hNcancel : (N : ℝ) ^ (z * (3 / 4 : ℝ)) * (N : ℝ) ^ ((z + 1 / 2) * (1 / 4 : ℝ)) =
      (N : ℝ) ^ (z + 1 / 8) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hFcancel : (N.factorial : ℝ) ^ (3 / 4 : ℝ) * (N.factorial : ℝ) ^ (1 / 4 : ℝ) = (N.factorial : ℝ) := by
    rw [← Real.rpow_add hfact]; norm_num
  have hnum : ((N : ℝ) ^ (z * (3 / 4 : ℝ)) * (N.factorial : ℝ) ^ (3 / 4 : ℝ)) *
      ((N : ℝ) ^ ((z + 1 / 2) * (1 / 4 : ℝ)) * (N.factorial : ℝ) ^ (1 / 4 : ℝ)) =
      (N : ℝ) ^ (z + 1 / 8) * (N.factorial : ℝ) := by
    calc _ = ((N : ℝ) ^ (z * (3 / 4 : ℝ)) * (N : ℝ) ^ ((z + 1 / 2) * (1 / 4 : ℝ))) *
              ((N.factorial : ℝ) ^ (3 / 4 : ℝ) * (N.factorial : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (N : ℝ) ^ (z + 1 / 8) * (N.factorial : ℝ) := by rw [hNcancel, hFcancel]
  rw [div_mul_div_comm, hnum, div_div_div_eq]
  have hC0 : (N : ℝ) ^ (z + 1 / 8) * (N.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_comm (∏ j ∈ Finset.range (N + 1), (z + 1 / 8 + (j : ℝ))) _,
      mul_div_mul_left _ _ hC0]
  have hprod_rpow : ∀ (f : ℕ → ℝ) (e : ℝ), (∀ k, 0 ≤ f k) →
      (∏ k ∈ Finset.range (N + 1), f k) ^ e = ∏ k ∈ Finset.range (N + 1), (f k) ^ e := by
    intro f e hf
    induction (N + 1) with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
          Real.mul_rpow (Finset.prod_nonneg fun k _ => hf k) (hf M), ih]
  rw [hprod_rpow _ _ (fun k => by positivity),
      hprod_rpow _ _ (fun k => by positivity),
      ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]

private lemma RQuarter_monotoneOn : MonotoneOn RQuarter (Ioi 0) := by
  intro z₁ hz₁ z₂ hz₂ hle
  have htend : ∀ z : ℝ, 0 < z → Tendsto (RQuarterSeq z) atTop (𝓝 (RQuarter z)) := by
    intro z hz
    unfold RQuarterSeq RQuarter
    have h0 := Real.GammaSeq_tendsto_Gamma z
    have h1 := Real.GammaSeq_tendsto_Gamma (z + 1 / 2)
    have h2 := Real.GammaSeq_tendsto_Gamma (z + 1 / 8)
    have hG0 : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hz
    have hG1 : 0 < Real.Gamma (z + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hden : Tendsto (fun N => Real.GammaSeq z N ^ (3 / 4 : ℝ) *
        Real.GammaSeq (z + 1 / 2) N ^ (1 / 4 : ℝ)) atTop
        (𝓝 (Real.Gamma z ^ (3 / 4 : ℝ) * Real.Gamma (z + 1 / 2) ^ (1 / 4 : ℝ))) :=
      (h0.rpow_const (Or.inl hG0.ne')).mul (h1.rpow_const (Or.inl hG1.ne'))
    exact h2.div hden (by positivity)
  refine le_of_tendsto_of_tendsto (htend z₁ hz₁) (htend z₂ hz₂)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  rw [RQuarterSeq_eq_prod hz₁ hN, RQuarterSeq_eq_prod hz₂ hN]
  have hterm : ∀ k : ℕ,
      0 ≤ (z₁ + (k : ℝ)) ^ (3 / 4 : ℝ) * (z₁ + 1 / 2 + (k : ℝ)) ^ (1 / 4 : ℝ) / (z₁ + 1 / 8 + (k : ℝ)) ∧
      (z₁ + (k : ℝ)) ^ (3 / 4 : ℝ) * (z₁ + 1 / 2 + (k : ℝ)) ^ (1 / 4 : ℝ) / (z₁ + 1 / 8 + (k : ℝ)) ≤
        (z₂ + (k : ℝ)) ^ (3 / 4 : ℝ) * (z₂ + 1 / 2 + (k : ℝ)) ^ (1 / 4 : ℝ) / (z₂ + 1 / 8 + (k : ℝ)) := by
    intro k
    have hk1 : z₁ + (k : ℝ) ∈ Ioi (0 : ℝ) := by
      change 0 < z₁ + (k : ℝ); linarith [mem_Ioi.mp hz₁, Nat.cast_nonneg (α := ℝ) k]
    have hk2 : z₂ + (k : ℝ) ∈ Ioi (0 : ℝ) := by
      change 0 < z₂ + (k : ℝ); linarith [mem_Ioi.mp hz₂, Nat.cast_nonneg (α := ℝ) k]
    refine ⟨?_, ?_⟩
    · have h1 : 0 < z₁ + (k : ℝ) := hk1
      have h2 : 0 < z₁ + 1 / 2 + (k : ℝ) := by linarith
      have h3 : 0 < z₁ + 1 / 8 + (k : ℝ) := by linarith
      positivity
    · have hmono := RQuarter_factor_monotoneOn hk1 hk2 (by linarith)
      simpa only [add_right_comm] using hmono
  clear hN
  induction (N + 1) with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul ih (hterm M).2 (hterm M).1 ?_
    exact Finset.prod_nonneg fun k _ => (hterm k).1.trans (hterm k).2

theorem quarter_power_bound {n : ℕ} (hn : 3 ≤ n) :
    (109 / 100 : ℝ) ^ ((3 : ℝ) / 16) < (9 / 8 : ℝ) / ((3 / 2 : ℝ) ^ ((1 : ℝ) / 4)) ∧
    (9 / 8 : ℝ) / ((3 / 2 : ℝ) ^ ((1 : ℝ) / 4)) ≤
      (bodyRefYExp n (by omega) 1 (fun t => t ^ (1 / 4 : ℝ)) /
        bodyRefDExp n (fun t => t ^ (1 / 4 : ℝ))) /
      (AConst n) ^ ((1 : ℝ) / 4) := by
  constructor
  · have h16 : ((109 / 100 : ℝ) ^ ((3 : ℝ) / 16)) ^ (16 : ℕ) <
        ((9 / 8 : ℝ) / ((3 / 2 : ℝ) ^ ((1 : ℝ) / 4))) ^ (16 : ℕ) := by
      have hlhs : ((109 / 100 : ℝ) ^ ((3 : ℝ) / 16)) ^ (16 : ℕ) = (109 / 100 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 109 / 100)]
        norm_num
      have hrhs : ((9 / 8 : ℝ) / ((3 / 2 : ℝ) ^ ((1 : ℝ) / 4))) ^ (16 : ℕ) =
          (9 / 8 : ℝ) ^ 16 / (3 / 2 : ℝ) ^ 4 := by
        rw [div_pow, ← Real.rpow_natCast ((3 / 2 : ℝ) ^ ((1 : ℝ) / 4)) 16,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        norm_num
      rw [hlhs, hrhs]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 16 (by positivity) h16
  · rw [bodyRef_moment_ratio hn (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    set z : ℝ := ((n : ℝ) + 1) / 2
    have hz : 2 ≤ z := by
      dsimp only [z]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hAeq : AConst n =
        aConst n * Real.Gamma (z + 1 / 2) / (Real.Gamma z * Real.Gamma (3 / 2 : ℝ)) := by
      unfold AConst betaConst
      have harg : z + 1 / 2 = (n : ℝ) / 2 + 1 := by dsimp only [z]; ring
      rw [harg, Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0), Gamma_three_halves]
      have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
      have hGz : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp [hsqpi, hGz]
      rfl
    have hrew :
        ((aConst n) ^ (1 / 4 : ℝ) * Real.Gamma (((n : ℝ) + 1 + 1 / 4) / 2) /
          (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (1 + (1 / 4 : ℝ) / 2))) /
        (AConst n) ^ ((1 : ℝ) / 4) =
        (Real.Gamma (3 / 2 : ℝ) ^ (1 / 4 : ℝ) / Real.Gamma (9 / 8 : ℝ)) * RQuarter z := by
      have ha : 0 < aConst n := by unfold aConst; positivity
      have hGz : 0 < Real.Gamma z := Real.Gamma_pos_of_pos (by linarith)
      have hGz1 : 0 < Real.Gamma (z + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hG32 : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      have hG98 : 0 < Real.Gamma (9 / 8 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      rw [hAeq,
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow ha.le hGz1.le,
          Real.mul_rpow hGz.le hG32.le]
      have harg1 : ((n : ℝ) + 1 + 1 / 4) / 2 = z + 1 / 8 := by dsimp only [z]; ring
      have harg2 : (1 : ℝ) + (1 / 4 : ℝ) / 2 = 9 / 8 := by norm_num
      have harg3 : ((n : ℝ) + 1) / 2 = z := rfl
      rw [harg1, harg2, harg3]
      unfold RQuarter
      have hGzsplit : Real.Gamma z ^ (3 / 4 : ℝ) * Real.Gamma z ^ (1 / 4 : ℝ) = Real.Gamma z := by
        rw [← Real.rpow_add hGz]; norm_num
      have hap : (aConst n) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      have hGz34 : Real.Gamma z ^ (3 / 4 : ℝ) ≠ 0 := by positivity
      have hGz14 : Real.Gamma z ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      have hGz114 : Real.Gamma (z + 1 / 2) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      have hG3214 : Real.Gamma (3 / 2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      field_simp [hap, hGz.ne', hGz34, hGz14, hGz114, hG3214, hG98.ne']
      calc Real.Gamma z ^ (1 / 4 : ℝ) * Real.Gamma z ^ (3 / 4 : ℝ)
          = Real.Gamma z ^ (3 / 4 : ℝ) * Real.Gamma z ^ (1 / 4 : ℝ) := by ring
        _ = Real.Gamma z := hGzsplit
    rw [hrew]
    have hR2 : (Real.Gamma (3 / 2 : ℝ) ^ (1 / 4 : ℝ) / Real.Gamma (9 / 8 : ℝ)) * RQuarter 2 =
        (9 / 8 : ℝ) / ((3 / 2 : ℝ) ^ ((1 : ℝ) / 4)) := by
      unfold RQuarter
      have h17 : (2 : ℝ) + 1 / 8 = 9 / 8 + 1 := by norm_num
      have h52 : (2 : ℝ) + 1 / 2 = 3 / 2 + 1 := by norm_num
      rw [h17, h52, Real.Gamma_two, Real.one_rpow, one_mul,
          Real.Gamma_add_one (by norm_num : (9 / 8 : ℝ) ≠ 0),
          Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).le]
      have hG32 : Real.Gamma (3 / 2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num)) _).ne'
      have hG98 : Real.Gamma (9 / 8 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have h32 : (3 / 2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
      field_simp [hG32, hG98, h32]
    rw [← hR2]
    have hcoeff : 0 ≤ Real.Gamma (3 / 2 : ℝ) ^ (1 / 4 : ℝ) / Real.Gamma (9 / 8 : ℝ) := by
      exact div_nonneg (Real.rpow_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le _)
        (Real.Gamma_pos_of_pos (by norm_num)).le
    exact mul_le_mul_of_nonneg_left
      (RQuarter_monotoneOn (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
        (mem_Ioi.mpr (by linarith)) hz) hcoeff

end PowersSlicing.Proofs.Moments
