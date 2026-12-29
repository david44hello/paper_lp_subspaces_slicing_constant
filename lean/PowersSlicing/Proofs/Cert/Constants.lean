-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs

@[expose] public section

open Real

namespace PowersSlicing.Cert

/-! # Rational Enclosures and §5 Short Constant Checks (`n = 3..14` and `n = 11, 12`)

Uses Mathlib's `Real.pi_gt_d20` and `Real.pi_lt_d20` together with precomputed `10^{-8}`
square-root witnesses to certify:
1. Exact rational recurrences for `kappa n`, `betaConst n`, and `cConst n = 2 * kappa (n - 1) / kappa n`.
2. All inequalities in (3.4) (`eq:constants`) for `3 ≤ n ≤ 12`.
3. The high-dimensional starting bounds at `n = 13, 14`.
4. The scalar tangent arithmetic inequalities for `n = 11, 12`.
-/

/-- 20-digit rational lower bound on `π` from Mathlib's `Real.pi_gt_d20`. -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20

/-- 20-digit rational upper bound on `π` from Mathlib's `Real.pi_lt_d20`. -/
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

theorem piLo_pos : (0 : ℚ) < piLo := by norm_num [piLo]
theorem piHi_pos : (0 : ℚ) < piHi := by norm_num [piHi]

theorem piLo_lt_pi : (piLo : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  unfold piLo
  push_cast
  linarith

theorem pi_lt_piHi : Real.pi < (piHi : ℝ) := by
  have h := Real.pi_lt_d20
  unfold piHi
  push_cast
  linarith

/-- Soundness of rational lower witness for `√x`. -/
theorem sqrt_lo_le {q x : ℚ} (hq : 0 ≤ q) (h : q ^ 2 ≤ x) :
    (q : ℝ) ≤ Real.sqrt (x : ℝ) := by
  rw [Real.le_sqrt (by exact_mod_cast hq) (by
    have hx : (0 : ℚ) ≤ x := le_trans (sq_nonneg q) h
    exact_mod_cast hx)]
  exact_mod_cast h

/-- Soundness of rational upper witness for `√x`. -/
theorem sqrt_le_hi {q x : ℚ} (hq : 0 ≤ q) (h : x ≤ q ^ 2) :
    Real.sqrt (x : ℝ) ≤ (q : ℝ) := by
  rw [Real.sqrt_le_left (by exact_mod_cast hq)]
  exact_mod_cast h

/-- Exact recurrence for `betaConst`: `β_2 = 2 / π`, `β_3 = 1 / 2`, `β_{n+2} = n/(n+1) β_n`. -/
theorem betaConst_two : betaConst 2 = 2 / Real.pi := by
  unfold betaConst
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h2 : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [h1, h2, Real.Gamma_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  field_simp
  linarith

theorem betaConst_three : betaConst 3 = 1 / 2 := by
  unfold betaConst
  have h1 : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have h2 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp [Nat.factorial]
  field_simp

theorem betaConst_add_two {n : ℕ} (hn : 1 ≤ n) :
    betaConst (n + 2) = (n : ℝ) / ((n : ℝ) + 1) * betaConst n := by
  unfold betaConst
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (((n + 2 : ℕ) : ℝ)) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
  have h2 : (((n + 2 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 := by push_cast; ring
  rw [h1, h2, Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]
  have hgn : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- Exact recurrence for `kappa`: `κ_0 = 1`, `κ_1 = 2`, `κ_{n+2} = 2π/(n+2) κ_n`. -/
theorem kappa_zero : kappa 0 = 1 := by
  unfold kappa
  simp

theorem kappa_one : kappa 1 = 2 := by
  unfold kappa
  have h1 : (1 : ℝ) + ((1 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have h2 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

theorem kappa_add_two (n : ℕ) :
    kappa (n + 2) = 2 * Real.pi / ((n : ℝ) + 2) * kappa n := by
  unfold kappa
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (((n + 2 : ℕ) : ℝ)) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
  have h2 : 1 + ((n : ℝ) / 2 + 1) = (1 + (n : ℝ) / 2) + 1 := by ring
  rw [h1, h2, Real.rpow_add hpi, Real.rpow_one,
    Real.Gamma_add_one (by positivity)]
  have hg : Real.Gamma (1 + (n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp
  ring

theorem kappa_pos (n : ℕ) : 0 < kappa n := by
  unfold kappa
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

theorem betaConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < betaConst n := by
  unfold betaConst
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))

theorem AConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < AConst n := by
  unfold AConst aConst
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hn0) (betaConst_pos hn)

theorem BConst_pos (n : ℕ) : 0 < BConst n := by
  unfold BConst
  exact Real.rpow_pos_of_pos (by positivity) _

theorem TConst_pos (n : ℕ) : 0 < TConst n := by
  unfold TConst
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)) (kappa_pos n)

/-- Rational `β_n` recurrence evaluated at a rational approximation `p` of `π`. -/
def betaRat (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 2 / p
  | 3 => 1 / 2
  | n + 2 => ((n : ℚ) / ((n : ℚ) + 1)) * betaRat p n

/-- Rational `κ_n` recurrence evaluated at a rational approximation `p` of `π`. -/
def kappaRat (p : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | n + 2 => (2 * p / ((n : ℚ) + 2)) * kappaRat p n

theorem betaRat_hi_le_betaConst : ∀ n, 2 ≤ n → (betaRat piHi n : ℝ) ≤ betaConst n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 2 =>
      simp only [betaRat, Rat.cast_div, Rat.cast_ofNat]
      rw [betaConst_two]
      exact div_le_div_of_nonneg_left (by norm_num) Real.pi_pos pi_lt_piHi.le
    | 3 =>
      simp only [betaRat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
      rw [betaConst_three]
    | m + 4 =>
      have hm2 : 2 ≤ m + 2 := by omega
      have hrec : betaRat piHi (m + 4) = (((m + 2 : ℕ) : ℚ) / (((m + 2 : ℕ) : ℚ) + 1)) * betaRat piHi (m + 2) := by
        simp [betaRat]
      rw [hrec, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        betaConst_add_two (by omega)]
      exact mul_le_mul_of_nonneg_left (ih (m + 2) (by omega) hm2) (by positivity)

theorem betaConst_le_betaRat_lo : ∀ n, 2 ≤ n → betaConst n ≤ (betaRat piLo n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 2 =>
      simp only [betaRat, Rat.cast_div, Rat.cast_ofNat]
      rw [betaConst_two]
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast piLo_pos) piLo_lt_pi.le
    | 3 =>
      simp only [betaRat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
      rw [betaConst_three]
    | m + 4 =>
      have hm2 : 2 ≤ m + 2 := by omega
      have hrec : betaRat piLo (m + 4) = (((m + 2 : ℕ) : ℚ) / (((m + 2 : ℕ) : ℚ) + 1)) * betaRat piLo (m + 2) := by
        simp [betaRat]
      rw [hrec, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        betaConst_add_two (by omega)]
      exact mul_le_mul_of_nonneg_left (ih (m + 2) (by omega) hm2) (by positivity)

theorem kappaRat_lo_pos : ∀ n, (0 : ℚ) < kappaRat piLo n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [kappaRat]
    | 1 => simp [kappaRat]
    | m + 2 =>
      simp only [kappaRat]
      exact mul_pos (div_pos (mul_pos (by decide) piLo_pos) (by positivity)) (ih m (by omega))

theorem kappaRat_lo_le_kappa : ∀ n, (kappaRat piLo n : ℝ) ≤ kappa n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [kappaRat, kappa_zero]
    | 1 => simp [kappaRat, kappa_one]
    | m + 2 =>
      simp only [kappaRat, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast]
      rw [kappa_add_two]
      have h1 : (2 * (piLo : ℝ) / ((m : ℝ) + 2)) ≤ 2 * Real.pi / ((m : ℝ) + 2) := by
        gcongr; exact piLo_lt_pi.le
      have h2 := ih m (by omega)
      have hkl : (0 : ℝ) ≤ (kappaRat piLo m : ℝ) := by exact_mod_cast (kappaRat_lo_pos m).le
      exact mul_le_mul h1 h2 hkl (by positivity)

theorem kappa_le_kappaRat_hi : ∀ n, kappa n ≤ (kappaRat piHi n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [kappaRat, kappa_zero]
    | 1 => simp [kappaRat, kappa_one]
    | m + 2 =>
      simp only [kappaRat, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast]
      rw [kappa_add_two]
      have h1 : 2 * Real.pi / ((m : ℝ) + 2) ≤ 2 * (piHi : ℝ) / ((m : ℝ) + 2) := by
        gcongr; exact pi_lt_piHi.le
      have hpiHi : (0 : ℝ) < (piHi : ℝ) := by exact_mod_cast piHi_pos
      exact mul_le_mul h1 (ih m (by omega)) (kappa_pos m).le (by positivity)

/-- Precomputed `10^{-8}` rational lower witnesses for `a_n = √(2/(n+1))`, `3 ≤ n ≤ 14`. -/
def aLo (n : ℕ) : ℚ :=
  match n with
  | 3 => 70710678 / 10 ^ 8
  | 4 => 63245553 / 10 ^ 8
  | 5 => 57735026 / 10 ^ 8
  | 6 => 53452248 / 10 ^ 8
  | 7 => 50000000 / 10 ^ 8
  | 8 => 47140452 / 10 ^ 8
  | 9 => 44721359 / 10 ^ 8
  | 10 => 42640143 / 10 ^ 8
  | 11 => 40824829 / 10 ^ 8
  | 12 => 39223227 / 10 ^ 8
  | 13 => 37796447 / 10 ^ 8
  | 14 => 36514837 / 10 ^ 8
  | _ => 0

/-- Precomputed `10^{-8}` rational upper witnesses for `a_n = √(2/(n+1))`, `3 ≤ n ≤ 14`. -/
def aHi (n : ℕ) : ℚ :=
  match n with
  | 3 => 70710679 / 10 ^ 8
  | 4 => 63245554 / 10 ^ 8
  | 5 => 57735027 / 10 ^ 8
  | 6 => 53452249 / 10 ^ 8
  | 7 => 50000000 / 10 ^ 8
  | 8 => 47140453 / 10 ^ 8
  | 9 => 44721360 / 10 ^ 8
  | 10 => 42640144 / 10 ^ 8
  | 11 => 40824830 / 10 ^ 8
  | 12 => 39223228 / 10 ^ 8
  | 13 => 37796448 / 10 ^ 8
  | 14 => 36514838 / 10 ^ 8
  | _ => 1

/-- Precomputed `10^{-8}` rational upper witnesses for `√(12/(n+2))` (odd `n` in `3..14`). -/
def twelveSqrtHi (n : ℕ) : ℚ :=
  match n with
  | 3 => 154919334 / 10 ^ 8
  | 5 => 130930735 / 10 ^ 8
  | 7 => 115470054 / 10 ^ 8
  | 9 => 104446594 / 10 ^ 8
  | 11 => 96076893 / 10 ^ 8
  | 13 => 89442720 / 10 ^ 8
  | _ => 1

/-- Rational upper bound on `(12/(n+2))^{n/2}` for `3 ≤ n ≤ 14`. -/
def twelvePowHi (n : ℕ) : ℚ :=
  (12 / ((n : ℚ) + 2)) ^ (n / 2) * if n % 2 = 1 then twelveSqrtHi n else 1

/-- Rational upper bound `T_+` on `TConst n`. -/
def THi (n : ℕ) : ℚ :=
  (50001 / 50000 : ℚ) * twelvePowHi n / kappaRat piLo n

/-- Rational lower and upper bounds `A_-` and `A_+` on `AConst n`. -/
def ALo (n : ℕ) : ℚ := aLo n * (n : ℚ) * betaRat piHi n
def AHi (n : ℕ) : ℚ := aHi n * (n : ℚ) * betaRat piLo n

/-- Exact rational `v_n = B_n^4 = 5(n+2)/(3(n+4))`. -/
def B4Rat (n : ℕ) : ℚ := 5 * ((n : ℚ) + 2) / (3 * ((n : ℚ) + 4))

/-- Kernel check of all witnesses and (3.4) / high-dim / dim 11-12 inequalities for `3 ≤ n ≤ 14`. -/
private def checkAllShort : Bool :=
  (List.range' 3 12).all fun n =>
    let aOk := (0 < aLo n) && (aLo n ^ 2 ≤ 2 / ((n : ℚ) + 1)) &&
               (2 / ((n : ℚ) + 1) ≤ aHi n ^ 2) && (0 < aHi n)
    let tOk := if n % 2 = 1 then
        (0 < twelveSqrtHi n) && (12 / ((n : ℚ) + 2) ≤ twelveSqrtHi n ^ 2)
      else true
    let mainOk :=
      if n ≤ 12 then
        (B4Rat n ≤ ALo n ^ 4) &&
        (THi n * AHi n ^ n < 109 / 100) &&
        (THi n ^ 3 * B4Rat n ^ (n + 1) < (94 / 100) * ALo n ^ (n + 4))
      else
        (THi n * AHi n ^ n < 99 / 100) &&
        (THi n ^ 4 * B4Rat n ^ n < (99 / 100) ^ 4)
    aOk && tOk && mainOk

private theorem checkAllShort_true : checkAllShort = true := by
  unfold checkAllShort
  simp only [List.range', List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  norm_num [aLo, aHi, twelveSqrtHi, twelvePowHi, THi, ALo, AHi, B4Rat, betaRat, kappaRat, piLo, piHi]

theorem aLo_le_aConst {n : ℕ} (h3 : 3 ≤ n) (h14 : n ≤ 14) :
    (aLo n : ℝ) ≤ aConst n := by
  have hmem : n ∈ List.range' 3 12 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  have h := List.all_eq_true.mp checkAllShort_true n hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold aConst
  have hcast : (2 : ℝ) / ((n : ℝ) + 1) = ((2 / ((n : ℚ) + 1) : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact sqrt_lo_le h.1.1.1.1.1.le h.1.1.1.1.2

theorem aConst_le_aHi {n : ℕ} (h3 : 3 ≤ n) (h14 : n ≤ 14) :
    aConst n ≤ (aHi n : ℝ) := by
  have hmem : n ∈ List.range' 3 12 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  have h := List.all_eq_true.mp checkAllShort_true n hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold aConst
  have hcast : (2 : ℝ) / ((n : ℝ) + 1) = ((2 / ((n : ℚ) + 1) : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact sqrt_le_hi h.1.1.2.le h.1.1.1.2

theorem ALo_le_AConst {n : ℕ} (h3 : 3 ≤ n) (h14 : n ≤ 14) :
    (ALo n : ℝ) ≤ AConst n := by
  unfold ALo AConst
  push_cast
  have hmem : n ∈ List.range' 3 12 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  have h := List.all_eq_true.mp checkAllShort_true n hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have ha0 : (0 : ℝ) ≤ (aLo n : ℝ) := by exact_mod_cast h.1.1.1.1.1.le
  have hb0 : (0 : ℝ) ≤ (betaRat piHi n : ℝ) := by
    have : ∀ m, 2 ≤ m → (0 : ℚ) ≤ betaRat piHi m := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        match m with
        | 2 => exact div_nonneg (by decide) piHi_pos.le
        | 3 => norm_num [betaRat]
        | k + 4 =>
          have hrec : betaRat piHi (k + 4) = (((k + 2 : ℕ) : ℚ) / (((k + 2 : ℕ) : ℚ) + 1)) * betaRat piHi (k + 2) := by
            simp [betaRat]
          rw [hrec]
          exact mul_nonneg (by positivity) (ih (k + 2) (by omega) (by omega))
    exact_mod_cast this n (by omega)
  have h1 : (aLo n : ℝ) * (n : ℝ) ≤ aConst n * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (aLo_le_aConst h3 h14) (by positivity)
  exact mul_le_mul h1 (betaRat_hi_le_betaConst n (by omega)) hb0 (by unfold aConst; positivity)

theorem AConst_le_AHi {n : ℕ} (h3 : 3 ≤ n) (h14 : n ≤ 14) :
    AConst n ≤ (AHi n : ℝ) := by
  unfold AHi AConst
  push_cast
  have h1 : aConst n * (n : ℝ) ≤ (aHi n : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (aConst_le_aHi h3 h14) (by positivity)
  have ha0 : (0 : ℝ) ≤ (aHi n : ℝ) * (n : ℝ) := by
    have hmem : n ∈ List.range' 3 12 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
    have h := List.all_eq_true.mp checkAllShort_true n hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact mul_nonneg (by exact_mod_cast h.1.1.2.le) (by positivity)
  exact mul_le_mul h1 (betaConst_le_betaRat_lo n (by omega)) (betaConst_pos (by omega)).le ha0

theorem TConst_le_THi {n : ℕ} (h3 : 3 ≤ n) (h14 : n ≤ 14) :
    TConst n ≤ (THi n : ℝ) := by
  have hmem : n ∈ List.range' 3 12 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  have h := List.all_eq_true.mp checkAllShort_true n hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold TConst THi twelvePowHi
  push_cast
  have hpow : (12 / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) ≤
      (12 / ((n : ℝ) + 2)) ^ (n / 2) * (if n % 2 = 1 then (twelveSqrtHi n : ℝ) else 1) := by
    have hb : 0 < (12 : ℝ) / ((n : ℝ) + 2) := by positivity
    by_cases hodd : n % 2 = 1
    · rw [if_pos hodd]
      have hn_eq : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) + 1 / 2 := by
        have hnat : n = 2 * (n / 2) + 1 := by omega
        have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      rw [hn_eq, Real.rpow_add hb, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      have htok := h.1.2
      rw [if_pos hodd] at htok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have hcast : (12 : ℝ) / ((n : ℝ) + 2) = ((12 / ((n : ℚ) + 2) : ℚ) : ℝ) := by push_cast; rfl
      rw [hcast]
      exact mul_le_mul_of_nonneg_left (sqrt_le_hi htok.1.le htok.2) (by positivity)
    · rw [if_neg hodd, mul_one]
      have hn_eq : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) := by
        have hnat : n = 2 * (n / 2) := by omega
        have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hn_eq, Real.rpow_natCast]
  have hnum : (50001 / 50000 : ℝ) * (12 / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) ≤
      (50001 / 50000 : ℝ) * ((12 / ((n : ℝ) + 2)) ^ (n / 2) *
        if n % 2 = 1 then (twelveSqrtHi n : ℝ) else 1) :=
    mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hkl : (0 : ℝ) < (kappaRat piLo n : ℝ) := by exact_mod_cast kappaRat_lo_pos n
  calc (50001 / 50000 : ℝ) * (12 / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) / kappa n
      ≤ (50001 / 50000 : ℝ) * ((12 / ((n : ℝ) + 2)) ^ (n / 2) *
          if n % 2 = 1 then (twelveSqrtHi n : ℝ) else 1) / kappa n :=
        div_le_div_of_nonneg_right hnum (kappa_pos n).le
    _ ≤ (50001 / 50000 : ℝ) * ((12 / ((n : ℝ) + 2)) ^ (n / 2) *
          if n % 2 = 1 then (twelveSqrtHi n : ℝ) else 1) / (kappaRat piLo n : ℝ) :=
        div_le_div_of_nonneg_left (by
          have : (0 : ℝ) ≤ (50001 / 50000 : ℝ) * (12 / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) := by positivity
          exact this.trans hnum) hkl (kappaRat_lo_le_kappa n)
    _ = _ := by split_ifs <;> push_cast <;> ring

theorem BConst_pow_four (n : ℕ) : (BConst n) ^ 4 = (B4Rat n : ℝ) := by
  unfold BConst B4Rat
  have h0 : 0 ≤ 5 * ((n : ℝ) + 2) / (3 * ((n : ℝ) + 4)) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- **Equation (3.4) (`eq:constants`):** All three spherical constant bounds for `3 ≤ n ≤ 12`. -/
theorem spherical_constants_small {n : ℕ} (h3 : 3 ≤ n) (h12 : n ≤ 12) :
    BConst n ≤ AConst n ∧
    TConst n * (AConst n) ^ n < 109 / 100 ∧
    (TConst n) ^ 3 * (BConst n) ^ (4 * (n + 1)) < (94 / 100 : ℝ) * (AConst n) ^ (n + 4) := by
  have h14 : n ≤ 14 := by omega
  have hmem : n ∈ List.range' 3 12 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  have h := List.all_eq_true.mp checkAllShort_true n hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hmain := h.2
  rw [if_pos h12] at hmain
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain
  have hALo := ALo_le_AConst h3 h14
  have hAHi := AConst_le_AHi h3 h14
  have hTHi := TConst_le_THi h3 h14
  have hALo_nn : (0 : ℝ) ≤ (ALo n : ℝ) := by
    have : 0 ≤ (B4Rat n : ℝ) := by unfold B4Rat; positivity
    -- ALo n ≥ 0 directly
    unfold ALo
    have ha0 : (0 : ℝ) ≤ (aLo n : ℝ) := by exact_mod_cast h.1.1.1.1.1.le
    have hb0 : (0 : ℝ) ≤ (betaRat piHi n : ℝ) := by
      have : ∀ m, 2 ≤ m → (0 : ℚ) ≤ betaRat piHi m := by
        intro m; induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm; match m with
          | 2 => exact div_nonneg (by decide) piHi_pos.le
          | 3 => norm_num [betaRat]
          | k + 4 =>
            have hrec : betaRat piHi (k + 4) = (((k + 2 : ℕ) : ℚ) / (((k + 2 : ℕ) : ℚ) + 1)) * betaRat piHi (k + 2) := by simp [betaRat]
            rw [hrec]; exact mul_nonneg (by positivity) (ih (k + 2) (by omega) (by omega))
      exact_mod_cast this n (by omega)
    push_cast
    exact mul_nonneg (mul_nonneg ha0 (by positivity)) hb0
  refine ⟨?_, ?_, ?_⟩
  · have h4 : (BConst n) ^ 4 ≤ (AConst n) ^ 4 := by
      rw [BConst_pow_four]
      exact le_trans (by exact_mod_cast hmain.1.1) (pow_le_pow_left₀ hALo_nn hALo 4)
    exact le_of_pow_le_pow_left₀ (by norm_num) (AConst_pos (by omega)).le h4
  · have hcast : (THi n : ℝ) * (AHi n : ℝ) ^ n < 109 / 100 := by
      have hq := Rat.cast_lt (K := ℝ).mpr hmain.1.2
      simpa using hq
    calc TConst n * (AConst n) ^ n
        ≤ (THi n : ℝ) * (AHi n : ℝ) ^ n :=
          mul_le_mul hTHi (pow_le_pow_left₀ (AConst_pos (by omega)).le hAHi n)
            (pow_nonneg (AConst_pos (by omega)).le n) (TConst_pos n |>.le.trans hTHi)
      _ < 109 / 100 := hcast
  · have hcast : (THi n : ℝ) ^ 3 * (B4Rat n : ℝ) ^ (n + 1) < (94 / 100 : ℝ) * (ALo n : ℝ) ^ (n + 4) := by
      have hq := Rat.cast_lt (K := ℝ).mpr hmain.2
      simpa using hq
    rw [pow_mul, BConst_pow_four]
    calc (TConst n) ^ 3 * (B4Rat n : ℝ) ^ (n + 1)
        ≤ (THi n : ℝ) ^ 3 * (B4Rat n : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (TConst_pos n).le hTHi 3)
            (pow_nonneg (by unfold B4Rat; positivity) _)
      _ < (94 / 100 : ℝ) * (ALo n : ℝ) ^ (n + 4) := hcast
      _ ≤ (94 / 100 : ℝ) * (AConst n) ^ (n + 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hALo_nn hALo (n + 4)) (by norm_num)

/-- High-dimensional base cases `n = 13, 14`: `T_n A_n^n < 99/100` and `T_n B_n^n < 99/100`. -/
theorem spherical_constants_start {n : ℕ} (hn : n = 13 ∨ n = 14) :
    TConst n * (AConst n) ^ n < 99 / 100 ∧
    TConst n * (BConst n) ^ n < 99 / 100 := by
  have h3 : 3 ≤ n := by omega
  have h14 : n ≤ 14 := by omega
  have hn12 : ¬ n ≤ 12 := by omega
  have hmem : n ∈ List.range' 3 12 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  have h := List.all_eq_true.mp checkAllShort_true n hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hmain := h.2
  rw [if_neg hn12] at hmain
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain
  have hAHi := AConst_le_AHi h3 h14
  have hTHi := TConst_le_THi h3 h14
  refine ⟨?_, ?_⟩
  · have hcast : (THi n : ℝ) * (AHi n : ℝ) ^ n < 99 / 100 := by
      have hq : ((THi n * AHi n ^ n : ℚ) : ℝ) < ((99 / 100 : ℚ) : ℝ) := Rat.cast_lt.mpr hmain.1
      simpa using hq
    calc TConst n * (AConst n) ^ n
        ≤ (THi n : ℝ) * (AHi n : ℝ) ^ n :=
          mul_le_mul hTHi (pow_le_pow_left₀ (AConst_pos (by omega)).le hAHi n)
            (pow_nonneg (AConst_pos (by omega)).le n) ((TConst_pos n).le.trans hTHi)
      _ < 99 / 100 := hcast
  · have hcast : (THi n : ℝ) ^ 4 * (B4Rat n : ℝ) ^ n < (99 / 100 : ℝ) ^ 4 := by
      have hq : ((THi n ^ 4 * B4Rat n ^ n : ℚ) : ℝ) < (((99 / 100 : ℚ) ^ 4 : ℚ) : ℝ) := Rat.cast_lt.mpr hmain.2
      simpa using hq
    have h4 : (TConst n * (BConst n) ^ n) ^ 4 < (99 / 100 : ℝ) ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm n 4, pow_mul, BConst_pow_four]
      calc (TConst n) ^ 4 * (B4Rat n : ℝ) ^ n
          ≤ (THi n : ℝ) ^ 4 * (B4Rat n : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (TConst_pos n).le hTHi 4)
              (pow_nonneg (by unfold B4Rat; positivity) _)
        _ < (99 / 100 : ℝ) ^ 4 := hcast
    have hpos : 0 < TConst n * (BConst n) ^ n :=
      mul_pos (TConst_pos n) (pow_pos (BConst_pos n) n)
    nlinarith [sq_nonneg ((TConst n * (BConst n) ^ n) ^ 2 - (99 / 100 : ℝ) ^ 2),
      sq_nonneg (TConst n * (BConst n) ^ n - 99 / 100)]

/-- Exact parameters `(h, z)` for dimensions `11` and `12` (§4–§5). -/
def dim11_12_h (n : ℕ) : ℚ := match n with | 11 => 11061 / 10 ^ 4 | _ => 11096 / 10 ^ 4
def dim11_12_z (n : ℕ) : ℚ := match n with | 11 => 166646 / 10 ^ 6 | _ => 153840 / 10 ^ 6
def dim11_12_k (n : ℕ) : ℚ :=
  let h := dim11_12_h n
  let z := dim11_12_z n
  h ^ (n + 1) / ((n : ℚ) - ((n : ℚ) + 2) * z / h ^ 2)

private def checkDim11_12 : Bool :=
  [11, 12].all fun n =>
    let h := dim11_12_h n
    let z := dim11_12_z n
    let k := dim11_12_k n
    let g_a_lo := aLo n + k * (1 - z / aLo n ^ 2) / aHi n ^ n
    let g_h := h + k * (1 - z / h ^ 2) / h ^ n
    (0 < z) && (z < aLo n ^ 2) && (aHi n < h) && (0 < k) &&
    (g_h < g_a_lo) && (AHi n + 9 / 10000 < g_h - k * (1 - z) * THi n)

private theorem checkDim11_12_true : checkDim11_12 = true := by
  unfold checkDim11_12
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  norm_num [dim11_12_h, dim11_12_z, dim11_12_k, aLo, aHi, AHi, THi, twelvePowHi, twelveSqrtHi,
    betaRat, kappaRat, piLo, piHi]

/-- Verified §5 arithmetic bounds for the scalar tangent in dimensions `n = 11, 12`. -/
theorem dim11_12_arithmetic {n : ℕ} (hn : n = 11 ∨ n = 12) :
    let h : ℝ := dim11_12_h n
    let z : ℝ := dim11_12_z n
    let k : ℝ := dim11_12_k n
    0 < z ∧ z < (aConst n) ^ 2 ∧ aConst n < h ∧ 0 < k ∧
    k = h ^ (n + 1) / ((n : ℝ) - ((n : ℝ) + 2) * z / h ^ 2) ∧
    h + k * h ^ (-(n : ℤ)) * (1 - z / h ^ 2) <
      aConst n + k * (aConst n) ^ (-(n : ℤ)) * (1 - z / (aConst n) ^ 2) ∧
    AConst n + 9 / 10000 < h + k * h ^ (-(n : ℤ)) * (1 - z / h ^ 2) - k * (1 - z) * TConst n := by
  have h3 : 3 ≤ n := by omega
  have h14 : n ≤ 14 := by omega
  have hmem : n ∈ ([11, 12] : List ℕ) := by rcases hn with rfl | rfl <;> simp
  have hc := List.all_eq_true.mp checkDim11_12_true n hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hALo := aLo_le_aConst h3 h14
  have hAHi := aConst_le_aHi h3 h14
  have hACHi := AConst_le_AHi h3 h14
  have hTHi := TConst_le_THi h3 h14
  have haLo_pos : (0 : ℝ) < (aLo n : ℝ) := by rcases hn with rfl | rfl <;> unfold aLo <;> norm_num
  have ha_pos : 0 < aConst n := lt_of_lt_of_le haLo_pos hALo
  have hh_pos : (0 : ℝ) < (dim11_12_h n : ℝ) := by rcases hn with rfl | rfl <;> unfold dim11_12_h <;> norm_num
  have hz_pos : (0 : ℝ) < (dim11_12_z n : ℝ) := by exact_mod_cast hc.1.1.1.1.1
  have hz_lt : (dim11_12_z n : ℝ) < (aConst n) ^ 2 :=
    lt_of_lt_of_le (by exact_mod_cast hc.1.1.1.1.2) (pow_le_pow_left₀ haLo_pos.le hALo 2)
  have ha_lt_h : aConst n < (dim11_12_h n : ℝ) :=
    lt_of_le_of_lt hAHi (by exact_mod_cast hc.1.1.1.2)
  have hk_pos : (0 : ℝ) < (dim11_12_k n : ℝ) := by exact_mod_cast hc.1.1.2
  have hk_eq : (dim11_12_k n : ℝ) =
      (dim11_12_h n : ℝ) ^ (n + 1) / ((n : ℝ) - ((n : ℝ) + 2) * (dim11_12_z n : ℝ) / (dim11_12_h n : ℝ) ^ 2) := by
    unfold dim11_12_k; push_cast; rfl
  refine ⟨hz_pos, hz_lt, ha_lt_h, hk_pos, hk_eq, ?_, ?_⟩
  · have hga : ((aLo n : ℝ) + (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ) / (aLo n : ℝ) ^ 2) / (aHi n : ℝ) ^ n) ≤
        aConst n + (dim11_12_k n : ℝ) * (aConst n) ^ (-(n : ℤ)) * (1 - (dim11_12_z n : ℝ) / (aConst n) ^ 2) := by
      have hrew_rhs : (dim11_12_k n : ℝ) * (aConst n) ^ (-(n : ℤ)) * (1 - (dim11_12_z n : ℝ) / (aConst n) ^ 2) =
          (dim11_12_k n : ℝ) * ((1 - (dim11_12_z n : ℝ) / (aConst n) ^ 2) / (aConst n) ^ n) := by
        rw [zpow_neg, zpow_natCast]; ring
      rw [hrew_rhs]
      have h1 : 0 ≤ 1 - (dim11_12_z n : ℝ) / (aLo n : ℝ) ^ 2 := by
        have hlt : (dim11_12_z n : ℝ) < (aLo n : ℝ) ^ 2 := by exact_mod_cast hc.1.1.1.1.2
        have hdiv : (dim11_12_z n : ℝ) / (aLo n : ℝ) ^ 2 < 1 := (div_lt_one (pow_pos haLo_pos 2)).mpr hlt
        linarith
      have h2 : 1 - (dim11_12_z n : ℝ) / (aLo n : ℝ) ^ 2 ≤ 1 - (dim11_12_z n : ℝ) / (aConst n) ^ 2 := by
        have : (dim11_12_z n : ℝ) / (aConst n) ^ 2 ≤ (dim11_12_z n : ℝ) / (aLo n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hz_pos.le (pow_pos haLo_pos 2) (pow_le_pow_left₀ haLo_pos.le hALo 2)
        linarith
      have h3' : (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ) / (aLo n : ℝ) ^ 2) / (aHi n : ℝ) ^ n ≤
          (dim11_12_k n : ℝ) * ((1 - (dim11_12_z n : ℝ) / (aConst n) ^ 2) / (aConst n) ^ n) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
        calc (1 - (dim11_12_z n : ℝ) / (aLo n : ℝ) ^ 2) / (aHi n : ℝ) ^ n
            ≤ (1 - (dim11_12_z n : ℝ) / (aConst n) ^ 2) / (aHi n : ℝ) ^ n :=
              div_le_div_of_nonneg_right h2 (pow_nonneg (ha_pos.le.trans hAHi) n)
          _ ≤ (1 - (dim11_12_z n : ℝ) / (aConst n) ^ 2) / (aConst n) ^ n :=
              div_le_div_of_nonneg_left (h1.trans h2) (pow_pos ha_pos n) (pow_le_pow_left₀ ha_pos.le hAHi n)
      linarith
    have hgh : (dim11_12_h n : ℝ) + (dim11_12_k n : ℝ) * (dim11_12_h n : ℝ) ^ (-(n : ℤ)) *
        (1 - (dim11_12_z n : ℝ) / (dim11_12_h n : ℝ) ^ 2) =
        (dim11_12_h n : ℝ) + (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ) / (dim11_12_h n : ℝ) ^ 2) / (dim11_12_h n : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast]; ring
    rw [hgh]
    have hcast : (dim11_12_h n : ℝ) + (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ) / (dim11_12_h n : ℝ) ^ 2) / (dim11_12_h n : ℝ) ^ n <
        (aLo n : ℝ) + (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ) / (aLo n : ℝ) ^ 2) / (aHi n : ℝ) ^ n := by
      have hq := Rat.cast_lt (K := ℝ).mpr hc.1.2
      simpa using hq
    exact lt_of_lt_of_le hcast hga
  · have hgh : (dim11_12_h n : ℝ) + (dim11_12_k n : ℝ) * (dim11_12_h n : ℝ) ^ (-(n : ℤ)) *
        (1 - (dim11_12_z n : ℝ) / (dim11_12_h n : ℝ) ^ 2) =
        (dim11_12_h n : ℝ) + (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ) / (dim11_12_h n : ℝ) ^ 2) / (dim11_12_h n : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast]; ring
    rw [hgh]
    have h1z : 0 ≤ 1 - (dim11_12_z n : ℝ) := by rcases hn with rfl | rfl <;> dsimp [dim11_12_z] <;> norm_num
    have hT : (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ)) * TConst n ≤
        (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ)) * (THi n : ℝ) :=
      mul_le_mul_of_nonneg_left hTHi (mul_nonneg hk_pos.le h1z)
    have hstrict : (AHi n : ℝ) + 9 / 10000 <
        (dim11_12_h n : ℝ) + (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ) / (dim11_12_h n : ℝ) ^ 2) / (dim11_12_h n : ℝ) ^ n -
        (dim11_12_k n : ℝ) * (1 - (dim11_12_z n : ℝ)) * (THi n : ℝ) := by
      have hq := Rat.cast_lt (K := ℝ).mpr hc.2
      simpa using hq
    linarith

end PowersSlicing.Cert
