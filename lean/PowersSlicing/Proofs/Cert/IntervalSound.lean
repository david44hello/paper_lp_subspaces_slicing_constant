-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
public import PowersSlicing.Proofs.Cert.Constants
public import PowersSlicing.Proofs.ParallelSections
public import PowersSlicing.Proofs.EquatorialVar

@[expose] public section

open Real PowersSlicing.Proofs

namespace PowersSlicing.Cert.IA

/-! # Fixed-Scale (`S = 10^12`) Directed Integer Interval Arithmetic & §5 Soundness

All kernel interval checks run on pure `Int` arithmetic at fixed scale `S = 10^12`,
with zero `ℚ` division, zero `Nat.gcd`, zero `Nat.sqrt`, and zero bisection in the kernel.
-/

/-- Fixed scale `S = 10^12`. An integer `x` represents the real number `x / S`. -/
def S : Int := 1000000000000

theorem S_pos_int : (0 : Int) < S := by decide
theorem S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

/-- Real value represented by scaled integer `x`. -/
noncomputable def val (x : Int) : ℝ := (x : ℝ) / (S : ℝ)

theorem val_nonneg {x : Int} (h : 0 ≤ x) : 0 ≤ val x :=
  div_nonneg (by exact_mod_cast h) S_pos.le

theorem val_pos {x : Int} (h : 0 < x) : 0 < val x :=
  div_pos (by exact_mod_cast h) S_pos

theorem val_mono {a b : Int} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

theorem val_lt {a b : Int} (h : a < b) : val a < val b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) S_pos

theorem val_S : val S = 1 := by unfold val; exact div_self S_pos.ne'
theorem val_zero : val 0 = 0 := by unfold val; simp
theorem val_add (a b : Int) : val (a + b) = val a + val b := by
  unfold val; push_cast; ring
theorem val_sub (a b : Int) : val (a - b) = val a - val b := by
  unfold val; push_cast; ring
theorem val_neg (a : Int) : val (-a) = -val a := by
  unfold val; push_cast; ring

/-- Floor division by positive integer `b` (`Int.ediv` floors toward `-∞` for `b > 0`). -/
def fdiv (a b : Int) : Int := a / b

/-- Ceiling division by positive integer `b`. -/
def cdiv (a b : Int) : Int := -((-a) / b)

theorem fdiv_le_div {a b : Int} (hb : 0 < b) :
    (fdiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmul : (a / b) * b ≤ a := Int.ediv_mul_le a hb.ne'
  exact_mod_cast hmul

theorem div_le_cdiv {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have h := fdiv_le_div (a := -a) hb
  unfold cdiv
  unfold fdiv at h
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-- Directed lower and upper multiplication of scaled integers (`val (mulLo a b) ≤ val a * val b`). -/
def mulLo (a b : Int) : Int := fdiv (a * b) S
def mulHi (a b : Int) : Int := cdiv (a * b) S

theorem val_mulLo_le (a b : Int) : val (mulLo a b) ≤ val a * val b := by
  unfold val mulLo
  have h := fdiv_le_div (a := a * b) S_pos_int
  have hdiv := div_le_div_of_nonneg_right h S_pos.le
  push_cast at hdiv
  calc ((fdiv (a * b) S : Int) : ℝ) / (S : ℝ)
      ≤ ((a : ℝ) * (b : ℝ) / (S : ℝ)) / (S : ℝ) := hdiv
    _ = (a : ℝ) / (S : ℝ) * ((b : ℝ) / (S : ℝ)) := by ring

theorem le_val_mulHi (a b : Int) : val a * val b ≤ val (mulHi a b) := by
  unfold val mulHi
  have h := div_le_cdiv (a := a * b) S_pos_int
  have hdiv := div_le_div_of_nonneg_right h S_pos.le
  push_cast at hdiv
  calc (a : ℝ) / (S : ℝ) * ((b : ℝ) / (S : ℝ))
      = ((a : ℝ) * (b : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
    _ ≤ ((cdiv (a * b) S : Int) : ℝ) / (S : ℝ) := hdiv

/-- Directed lower and upper division by a positive scaled integer `b > 0`. -/
def divLoPos (a b : Int) : Int := fdiv (a * S) b
def divHiPos (a b : Int) : Int := cdiv (a * S) b

theorem val_divLoPos_le {a b : Int} (hb : 0 < b) : val (divLoPos a b) ≤ val a / val b := by
  unfold val divLoPos
  have h := fdiv_le_div (a := a * S) hb
  have hdiv := div_le_div_of_nonneg_right h S_pos.le
  push_cast at hdiv
  have hS : (S : ℝ) ≠ 0 := S_pos.ne'
  calc ((fdiv (a * S) b : Int) : ℝ) / (S : ℝ)
      ≤ ((a : ℝ) * (S : ℝ) / (b : ℝ)) / (S : ℝ) := hdiv
    _ = ((a : ℝ) / (S : ℝ)) / ((b : ℝ) / (S : ℝ)) := by field_simp [hS]

theorem le_val_divHiPos {a b : Int} (hb : 0 < b) : val a / val b ≤ val (divHiPos a b) := by
  unfold val divHiPos
  have h := div_le_cdiv (a := a * S) hb
  have hdiv := div_le_div_of_nonneg_right h S_pos.le
  push_cast at hdiv
  have hS : (S : ℝ) ≠ 0 := S_pos.ne'
  calc ((a : ℝ) / (S : ℝ)) / ((b : ℝ) / (S : ℝ))
      = ((a : ℝ) * (S : ℝ) / (b : ℝ)) / (S : ℝ) := by field_simp [hS]
    _ ≤ ((cdiv (a * S) b : Int) : ℝ) / (S : ℝ) := hdiv

/-- Directed lower and upper powers for nonnegative scaled integers. -/
def powLo (a : Int) : Nat → Int
  | 0 => S
  | k + 1 => mulLo (powLo a k) a

def powHi (a : Int) : Nat → Int
  | 0 => S
  | k + 1 => mulHi (powHi a k) a

theorem powLo_nonneg {a : Int} (ha : 0 ≤ a) : ∀ k, 0 ≤ powLo a k
  | 0 => S_pos_int.le
  | k + 1 => Int.ediv_nonneg (Int.mul_nonneg (powLo_nonneg ha k) ha) S_pos_int.le

theorem val_powLo_le {a : Int} (ha : 0 ≤ a) : ∀ k, val (powLo a k) ≤ (val a) ^ k
  | 0 => by simp [powLo, val_S]
  | k + 1 => by
    simp only [powLo, pow_succ]
    exact le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_right (val_powLo_le ha k) (val_nonneg ha))

theorem le_val_powHi {a : Int} (ha : 0 ≤ a) : ∀ k, (val a) ^ k ≤ val (powHi a k)
  | 0 => by simp [powHi, val_S]
  | k + 1 => by
    simp only [powHi, pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right (le_val_powHi ha k) (val_nonneg ha)) (le_val_mulHi _ _)

/-- Soundness of scaled integer square-root lower witness: `0 ≤ s ∧ s * s ≤ x * S → val s ≤ √(val x)`. -/
theorem val_sqrtLo_le {s x : Int} (hs : 0 ≤ s) (hsq : s * s ≤ x * S) :
    val s ≤ Real.sqrt (val x) := by
  have hx : 0 ≤ val x := by
    have h0 : (0 : Int) ≤ x * S := le_trans (Int.mul_nonneg hs hs) hsq
    have hx0 : (0 : Int) ≤ x := by nlinarith [S_pos_int]
    exact val_nonneg hx0
  rw [Real.le_sqrt (val_nonneg hs) hx]
  unfold val
  rw [div_pow, div_le_div_iff₀ (pow_pos S_pos 2) S_pos]
  have hcast : ((s : ℝ) * (s : ℝ)) ≤ (x : ℝ) * (S : ℝ) := by exact_mod_cast hsq
  have hS : 0 < (S : ℝ) := S_pos
  nlinarith

def maxI (a b : Int) : Int := if a ≤ b then b else a
def minI (a b : Int) : Int := if a ≤ b then a else b
def absI (a : Int) : Int := if 0 ≤ a then a else -a

theorem val_maxI (a b : Int) : val (maxI a b) = max (val a) (val b) := by
  unfold maxI
  split_ifs with h
  · exact (max_eq_right (val_mono h)).symm
  · exact (max_eq_left (val_mono (le_of_not_ge h))).symm

theorem val_minI (a b : Int) : val (minI a b) = min (val a) (val b) := by
  unfold minI
  split_ifs with h
  · exact (min_eq_left (val_mono h)).symm
  · exact (min_eq_right (val_mono (le_of_not_ge h))).symm

theorem val_absI (a : Int) : val (absI a) = |val a| := by
  unfold absI
  split_ifs with h
  · exact (abs_of_nonneg (val_nonneg h)).symm
  · rw [val_neg]; exact (abs_of_neg (by rw [← val_zero]; exact val_lt (lt_of_not_ge h))).symm

/-! ## Unimodality of the Polynomial Term and of `D_t(u)` -/

/-- The function `f(u) = lin * u^(n+1) - pwr * u^n` (`lin > 0, pwr > 0, n ≥ 1`) is antitone on
`[0, u*]` and monotone on `[u*, ∞)` where `u* = n * pwr / ((n+1) * lin)`. -/
theorem poly_term_lower {n : ℕ} (hn : 1 ≤ n) {lin pwr L R u : ℝ}
    (hlin : 0 < lin) (hpwr : 0 < pwr) (hL0 : 0 ≤ L) (hLu : L ≤ u) (huR : u ≤ R) :
    let ustar := (n : ℝ) * pwr / (((n : ℝ) + 1) * lin)
    (((n : ℝ) + 1) * lin * R ≤ (n : ℝ) * pwr →
      lin * R ^ (n + 1) - pwr * R ^ n ≤ lin * u ^ (n + 1) - pwr * u ^ n) ∧
    ((n : ℝ) * pwr ≤ ((n : ℝ) + 1) * lin * L →
      lin * L ^ (n + 1) - pwr * L ^ n ≤ lin * u ^ (n + 1) - pwr * u ^ n) ∧
    (∀ uLo uHi : ℝ, 0 ≤ uLo → uLo ≤ ustar → ustar ≤ uHi →
      lin * uLo ^ (n + 1) - pwr * uHi ^ n ≤ lin * u ^ (n + 1) - pwr * u ^ n) := by
  let f : ℝ → ℝ := fun x => lin * x ^ (n + 1) - pwr * x ^ n
  let ustar : ℝ := (n : ℝ) * pwr / (((n : ℝ) + 1) * lin)
  have hderiv : ∀ x : ℝ, HasDerivAt f (x ^ (n - 1) * (((n : ℝ) + 1) * lin * x - (n : ℝ) * pwr)) x := by
    intro x
    have h1 := (hasDerivAt_pow (n + 1) x).const_mul lin
    have h2 := (hasDerivAt_pow n x).const_mul pwr
    have hc := h1.sub h2
    convert hc using 1
    have hsub : n + 1 - 1 = n := by omega
    have hpow : x ^ n = x ^ (n - 1) * x := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hsub, hpow]
    push_cast
    ring
  have hant : AntitoneOn f (Set.Icc 0 ustar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ustar) ?_ ?_ ?_
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have hfac : ((n : ℝ) + 1) * lin * x - (n : ℝ) * pwr ≤ 0 := by
        have hxle : x ≤ ustar := hx.2.le
        dsimp [ustar] at hxle
        have hpos : 0 < ((n : ℝ) + 1) * lin := by positivity
        rw [le_div_iff₀ hpos] at hxle
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1.le _) hfac
  have hmon : MonotoneOn f (Set.Ici ustar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici ustar) ?_ ?_ ?_
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      have hu0 : 0 ≤ ustar := by dsimp [ustar]; positivity
      have hx0 : 0 ≤ x := le_trans hu0 hx.le
      have hfac : 0 ≤ ((n : ℝ) + 1) * lin * x - (n : ℝ) * pwr := by
        have hge : ustar ≤ x := hx.le
        dsimp [ustar] at hge
        have hpos : 0 < ((n : ℝ) + 1) * lin := by positivity
        rw [div_le_iff₀ hpos] at hge
        linarith
      exact mul_nonneg (pow_nonneg hx0 _) hfac
  have hustar_nn : 0 ≤ ustar := by dsimp [ustar]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hR
    have hRu : R ≤ ustar := by
      dsimp [ustar]; rw [le_div_iff₀ (by positivity)]; linarith
    exact hant ⟨le_trans hL0 hLu, le_trans huR hRu⟩ ⟨le_trans hL0 (le_trans hLu huR), hRu⟩ huR
  · intro hL
    have huL : ustar ≤ L := by
      dsimp [ustar]; rw [div_le_iff₀ (by positivity)]; linarith
    exact hmon huL (le_trans huL hLu) hLu
  · intro uLo uHi huLo0 hLo hHi
    have hmin_ustar : f ustar ≤ f u := by
      rcases le_total u ustar with h | h
      · exact hant ⟨le_trans hL0 hLu, h⟩ ⟨hustar_nn, le_rfl⟩ h
      · exact hmon le_rfl h h
    have hlo_le : lin * uLo ^ (n + 1) - pwr * uHi ^ n ≤ f ustar := by
      dsimp [f]
      have h1 : lin * uLo ^ (n + 1) ≤ lin * ustar ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ huLo0 hLo _) hlin.le
      have h2 : pwr * ustar ^ n ≤ pwr * uHi ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hustar_nn hHi _) hpwr.le
      linarith
    exact le_trans hlo_le hmin_ustar

/-- `DtFn n t u = c_n * u * max(0, 1 - t^2 u^2)^((n-1)/2)` is unimodal on `[0, ∞)` (`n ≥ 3, t > 0`),
so on any `[L, R] ⊆ [0, ∞)` its minimum is attained at an endpoint: `min(Dt(L), Dt(R)) ≤ Dt(u)`. -/
theorem DtFn_min_on_Icc {n : ℕ} (hn : 3 ≤ n) {t L R u : ℝ}
    (ht : 0 < t) (hL0 : 0 ≤ L) (hLu : L ≤ u) (huR : u ≤ R) :
    min (ParallelSections.DtFn n t L) (ParallelSections.DtFn n t R) ≤
      ParallelSections.DtFn n t u := by
  have hc0 : 0 < ParallelSections.cConst n := by
    unfold ParallelSections.cConst
    exact div_pos (mul_pos (by norm_num) (Cert.kappa_pos (n - 1))) (Cert.kappa_pos n)
  have hDt_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ ParallelSections.DtFn n t x := by
    intro x hx
    unfold ParallelSections.DtFn
    exact mul_nonneg (mul_nonneg hc0.le hx) (Real.rpow_nonneg (le_max_left _ _) _)
  -- If 1 ≤ t * R, then Dt(R) = 0 ≤ Dt(u)
  by_cases hR1 : 1 ≤ t * R
  · have hDtR : ParallelSections.DtFn n t R = 0 := by
      unfold ParallelSections.DtFn
      have hle : 1 - t ^ 2 * R ^ 2 ≤ 0 := by nlinarith
      rw [max_eq_left hle, Real.zero_rpow (by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)]
      ring
    exact le_trans (min_le_right _ _) (by rw [hDtR]; exact hDt_nn u (le_trans hL0 hLu))
  push Not at hR1
  -- Now 0 ≤ L ≤ u ≤ R < 1 / t, so 1 - t^2 x^2 > 0 on [L, R]!
  -- Consider g(x) = x^2 * (1 - t^2 x^2)^(n-1) = (x * (1 - t^2 x^2)^((n-1)/2))^2
  -- It suffices to show min(g(L), g(R)) ≤ g(u)!
  let g : ℝ → ℝ := fun x => x ^ 2 * (1 - t ^ 2 * x ^ 2) ^ (n - 1)
  have hsq : ∀ x : ℝ, 0 ≤ x → t * x < 1 →
      (ParallelSections.DtFn n t x) ^ 2 = (ParallelSections.cConst n) ^ 2 * g x := by
    intro x hx hx1
    unfold ParallelSections.DtFn
    have hpos : 0 < 1 - t ^ 2 * x ^ 2 := by nlinarith [mul_nonneg ht.le hx]
    rw [max_eq_right hpos.le, mul_pow, mul_pow,
      ← Real.rpow_natCast ((1 - t ^ 2 * x ^ 2) ^ (((n : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul hpos.le]
    have hexp : ((n : ℝ) - 1) / 2 * (2 : ℕ) = ((n - 1 : ℕ) : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [this]; norm_num
    rw [hexp, Real.rpow_natCast]
    dsimp [g]; ring
  -- Derivative of g: g'(x) = 2 x (1 - t^2 x^2)^(n-2) * (1 - n t^2 x^2)
  have hderiv_g : ∀ x : ℝ, HasDerivAt g
      (2 * x * (1 - t ^ 2 * x ^ 2) ^ (n - 2) * (1 - (n : ℝ) * t ^ 2 * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hinner : HasDerivAt (fun y : ℝ => 1 - t ^ 2 * y ^ 2) (-(2 * t ^ 2 * x)) x := by
      have ha := (hasDerivAt_pow 2 x).const_mul (t ^ 2)
      have hb := (hasDerivAt_const x (1 : ℝ)).sub ha
      convert hb using 1; ring
    have h2 : HasDerivAt (fun y : ℝ => (1 - t ^ 2 * y ^ 2) ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * (1 - t ^ 2 * x ^ 2) ^ (n - 2) * (-(2 * t ^ 2 * x))) x := by
      have hp := (hasDerivAt_pow (n - 1) (1 - t ^ 2 * x ^ 2)).comp x hinner
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub] at hp
      exact hp
    have hm := h1.mul h2
    convert hm using 1
    have hpow : (1 - t ^ 2 * x ^ 2) ^ (n - 1) = (1 - t ^ 2 * x ^ 2) ^ (n - 2) * (1 - t ^ 2 * x ^ 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hpow, hcast]
    ring
  -- Let x0 = 1 / (t * √n). Then g is increasing on [0, x0] and decreasing on [x0, 1/t].
  let x0 : ℝ := 1 / (t * Real.sqrt (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
  have hx0_sq : (n : ℝ) * t ^ 2 * x0 ^ 2 = 1 := by
    dsimp [x0]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [ht.ne', hn_pos.ne']
  have hinc : MonotoneOn g (Set.Icc 0 (min x0 (1 / t))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun x _ => (hderiv_g x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv_g x).deriv]
      have hx1 : x ≤ 1 / t := le_trans hx.2.le (min_le_right _ _)
      have hx_x0 : x ≤ x0 := le_trans hx.2.le (min_le_left _ _)
      have htx : t * x ≤ 1 := by rwa [le_div_iff₀ ht, mul_comm] at hx1
      have h1 : 0 ≤ 1 - t ^ 2 * x ^ 2 := by nlinarith [mul_nonneg ht.le hx.1.le]
      have h2 : 0 ≤ 1 - (n : ℝ) * t ^ 2 * x ^ 2 := by
        have hsqle : x ^ 2 ≤ x0 ^ 2 := pow_le_pow_left₀ hx.1.le hx_x0 2
        have : (n : ℝ) * t ^ 2 * x ^ 2 ≤ (n : ℝ) * t ^ 2 * x0 ^ 2 :=
          mul_le_mul_of_nonneg_left hsqle (by positivity)
        linarith
      exact mul_nonneg (mul_nonneg (by linarith [hx.1]) (pow_nonneg h1 _)) h2
  have hdec : AntitoneOn g (Set.Icc x0 (1 / t)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun x _ => (hderiv_g x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv_g x).deriv]
      have htx : t * x ≤ 1 := by
        have := hx.2.le; rwa [le_div_iff₀ ht, mul_comm] at this
      have hx0_le : x0 ≤ x := hx.1.le
      have hx_nn : 0 ≤ x := le_trans hx0_pos.le hx0_le
      have h1 : 0 ≤ 1 - t ^ 2 * x ^ 2 := by nlinarith [mul_nonneg ht.le hx_nn]
      have h2 : 1 - (n : ℝ) * t ^ 2 * x ^ 2 ≤ 0 := by
        have hsqle : x0 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx0_pos.le hx0_le 2
        have : (n : ℝ) * t ^ 2 * x0 ^ 2 ≤ (n : ℝ) * t ^ 2 * x ^ 2 :=
          mul_le_mul_of_nonneg_left hsqle (by positivity)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (pow_nonneg h1 _)) h2
  have hx0_lt : x0 ≤ 1 / t := by
    dsimp [x0]
    have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast (show 1 ≤ n by omega)
    rw [div_le_div_iff₀ (mul_pos ht (Real.sqrt_pos.mpr hn_pos)) ht]
    nlinarith
  have hmin_eq : min x0 (1 / t) = x0 := min_eq_left hx0_lt
  rw [hmin_eq] at hinc
  have hR_le : R ≤ 1 / t := by rw [le_div_iff₀ ht, mul_comm]; exact hR1.le
  have hg_min : min (g L) (g R) ≤ g u := by
    rcases le_total u x0 with hux | hux
    · exact le_trans (min_le_left _ _) (hinc ⟨hL0, le_trans hLu hux⟩ ⟨le_trans hL0 hLu, hux⟩ hLu)
    · exact le_trans (min_le_right _ _) (hdec ⟨hux, le_trans huR hR_le⟩ ⟨le_trans hux huR, hR_le⟩ huR)
  have hL1 : t * L < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans hLu huR) ht.le) hR1
  have hu1 : t * u < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left huR ht.le) hR1
  rcases le_total (ParallelSections.DtFn n t L) (ParallelSections.DtFn n t R) with hLR | hLR
  · rw [min_eq_left hLR]
    -- Show Dt(L) ≤ Dt(u) from (Dt(L))^2 ≤ (Dt(u))^2? Wait: g(L) ≤ g(u) or g(R) ≤ g(u)!
    -- Actually, min(Dt(L), Dt(R))^2 = min(Dt(L)^2, Dt(R)^2) = c^2 * min(g(L), g(R)) ≤ c^2 * g(u) = Dt(u)^2!
    have hsq_le : (ParallelSections.DtFn n t L) ^ 2 ≤ (ParallelSections.DtFn n t u) ^ 2 := by
      have hmin_sq : min ((ParallelSections.DtFn n t L) ^ 2) ((ParallelSections.DtFn n t R) ^ 2) =
          (ParallelSections.DtFn n t L) ^ 2 :=
        min_eq_left (pow_le_pow_left₀ (hDt_nn L hL0) hLR 2)
      rw [← hmin_sq, hsq L hL0 hL1, hsq R (le_trans hL0 (le_trans hLu huR)) hR1,
        hsq u (le_trans hL0 hLu) hu1, ← mul_min_of_nonneg _ _ (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hg_min (sq_nonneg _)
    nlinarith [hDt_nn L hL0, hDt_nn u (le_trans hL0 hLu)]
  · rw [min_eq_right hLR]
    have hsq_le : (ParallelSections.DtFn n t R) ^ 2 ≤ (ParallelSections.DtFn n t u) ^ 2 := by
      have hmin_sq : min ((ParallelSections.DtFn n t L) ^ 2) ((ParallelSections.DtFn n t R) ^ 2) =
          (ParallelSections.DtFn n t R) ^ 2 :=
        min_eq_right (pow_le_pow_left₀ (hDt_nn R (le_trans hL0 (le_trans hLu huR))) hLR 2)
      rw [← hmin_sq, hsq L hL0 hL1, hsq R (le_trans hL0 (le_trans hLu huR)) hR1,
        hsq u (le_trans hL0 hLu) hu1, ← mul_min_of_nonneg _ _ (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hg_min (sq_nonneg _)
    nlinarith [hDt_nn R (le_trans hL0 (le_trans hLu huR)), hDt_nn u (le_trans hL0 hLu)]

/-! ## Interval Cover Soundness -/

/-- Checks a directional chain condition on a list of intervals: the first satisfies
`getL x ≤ start`, each successor satisfies `getL next ≤ getR prev`, and the last satisfies
`stop ≤ getR last` (sufficient to cover `[start, stop]` via `checkChain_covers`). -/
def checkChain {α : Type} (getL getR : α → Int) (start stop : Int) : List α → Bool
  | [] => false
  | x :: xs => decide (getL x ≤ start) && go (getR x) xs
where
  go (curR : Int) : List α → Bool
    | [] => decide (stop ≤ curR)
    | y :: ys => decide (getL y ≤ curR) && go (getR y) ys

theorem checkChain_append {α : Type} (getL getR : α → Int) {a b c : Int}
    {xs ys : List α}
    (hx : checkChain getL getR a b xs = true)
    (hy : checkChain getL getR b c ys = true) :
    checkChain getL getR a c (xs ++ ys) = true := by
  cases xs with
  | nil => simp [checkChain] at hx
  | cons x0 xs =>
    cases ys with
    | nil => simp [checkChain] at hy
    | cons y0 ys =>
      simp only [List.cons_append, checkChain, Bool.and_eq_true, decide_eq_true_eq] at hx hy ⊢
      refine ⟨hx.1, ?_⟩
      have hgo : ∀ (curR : Int) (rest : List α),
          checkChain.go getL getR b curR rest = true →
          checkChain.go getL getR c curR (rest ++ y0 :: ys) = true := by
        intro curR rest
        induction rest generalizing curR with
        | nil =>
          intro h
          simp only [List.nil_append, checkChain.go, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          exact ⟨le_trans hy.1 h, hy.2⟩
        | cons z zs ih =>
          intro h
          simp only [List.cons_append, checkChain.go, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          exact ⟨h.1, ih (getR z) h.2⟩
      exact hgo (getR x0) xs hx.2

theorem checkChain_covers {α : Type} (getL getR : α → Int) {start stop : Int}
    {xs : List α} (h : checkChain getL getR start stop xs = true)
    {u : ℝ} (hu1 : val start ≤ u) (hu2 : u ≤ val stop) :
    ∃ x ∈ xs, val (getL x) ≤ u ∧ u ≤ val (getR x) := by
  cases xs with
  | nil => simp [checkChain] at h
  | cons x0 xs =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    have hgo : ∀ (cur : α) (rest : List α),
        val (getL cur) ≤ u →
        checkChain.go getL getR stop (getR cur) rest = true →
        ∃ x ∈ cur :: rest, val (getL x) ≤ u ∧ u ≤ val (getR x) := by
      intro cur rest
      induction rest generalizing cur with
      | nil =>
        intro hL hR
        simp only [checkChain.go, decide_eq_true_eq] at hR
        exact ⟨cur, List.mem_cons_self .., hL, le_trans hu2 (val_mono hR)⟩
      | cons y ys ih =>
        intro hL hR
        simp only [checkChain.go, Bool.and_eq_true, decide_eq_true_eq] at hR
        by_cases hle : u ≤ val (getR cur)
        · exact ⟨cur, List.mem_cons_self .., hL, hle⟩
        · push Not at hle
          have hyL : val (getL y) ≤ u := le_trans (val_mono hR.1) hle.le
          obtain ⟨z, hz, h1, h2⟩ := ih y hyL hR.2
          exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩
    exact hgo x0 xs (le_trans (val_mono h.1) hu1) h.2

/-! ## `polyM`, Universal Witness, and Plateau Witness Checkers -/

/-- Rational coefficient `((n-1)! / (n+i)!) * ((j+i)! / j!)` as integer numerator & denominator. -/
def polyMNum (n i j : Nat) : Int :=
  ((Nat.factorial (n - 1) * (Nat.factorial (j + i) / Nat.factorial j) : Nat) : Int)

def polyMDen (n i : Nat) : Int :=
  ((Nat.factorial (n + i) : Nat) : Int)

/-- Lower and upper bounds on `polyM n i (val zS)` for `0 ≤ zS`. -/
def polyMLo (n i : Nat) (zS : Int) : Int :=
  let sumLo := (List.range n).foldl (fun acc j => acc + polyMNum n i j * powLo zS j) 0
  fdiv sumLo (polyMDen n i)

def polyMHi (n i : Nat) (zS : Int) : Int :=
  let sumHi := (List.range n).foldl (fun acc j => acc + polyMNum n i j * powHi zS j) 0
  cdiv sumHi (polyMDen n i)

private lemma foldl_add_eq_sum {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma list_range_sum_eq_finset_sum (n : Nat) (f : Nat → ℝ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma polyM_term_eq (n i j : Nat) (z : ℝ) :
    ((Nat.factorial (n - 1) : ℝ) / (Nat.factorial (n + i) : ℝ)) *
      (((Nat.factorial (j + i) : ℝ) / (Nat.factorial j : ℝ)) * z ^ j) =
    ((polyMNum n i j : ℝ) * z ^ j) / (polyMDen n i : ℝ) := by
  unfold polyMNum polyMDen
  have hdvd : Nat.factorial j ∣ Nat.factorial (j + i) := Nat.factorial_dvd_factorial (Nat.le_add_right j i)
  have hcast : ((Nat.factorial (j + i) / Nat.factorial j : Nat) : ℝ) =
      (Nat.factorial (j + i) : ℝ) / (Nat.factorial j : ℝ) := Nat.cast_div hdvd (by positivity)
  rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, hcast]
  ring

theorem val_polyMLo_le {n i : Nat} {zS : Int} (hz : 0 ≤ zS) :
    val (polyMLo n i zS) ≤ ParallelSections.polyM n i (val zS) := by
  unfold polyMLo ParallelSections.polyM
  rw [foldl_add_eq_sum, zero_add]
  have hden_pos : (0 : Int) < polyMDen n i := by
    unfold polyMDen; exact_mod_cast Nat.factorial_pos (n + i)
  have hf := fdiv_le_div (a := ((List.range n).map fun j => polyMNum n i j * powLo zS j).sum) hden_pos
  have hf' := div_le_div_of_nonneg_right hf S_pos.le
  unfold val at hf' ⊢
  rw [Finset.mul_sum]
  have hsum_eq : ∑ j ∈ Finset.range n,
      (Nat.factorial (n - 1) : ℝ) / (Nat.factorial (n + i) : ℝ) *
        ((Nat.factorial (j + i) : ℝ) / (Nat.factorial j : ℝ) * ((zS : ℝ) / (S : ℝ)) ^ j) =
      (∑ j ∈ Finset.range n, (polyMNum n i j : ℝ) * ((zS : ℝ) / (S : ℝ)) ^ j) / (polyMDen n i : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => polyM_term_eq n i j _
  rw [hsum_eq]
  have hmap : ((((List.range n).map fun j => polyMNum n i j * powLo zS j).sum : Int) : ℝ) / (S : ℝ) =
      ∑ j ∈ Finset.range n, (polyMNum n i j : ℝ) * val (powLo zS j) := by
    rw [Int.cast_list_sum, List.map_map, list_range_sum_eq_finset_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Int.cast_mul, val]
    ring
  have hdenR : (0 : ℝ) < (polyMDen n i : ℝ) := by exact_mod_cast hden_pos
  have hstep : (((((List.range n).map fun j => polyMNum n i j * powLo zS j).sum : Int) : ℝ) /
      (polyMDen n i : ℝ)) / (S : ℝ) =
      (((((List.range n).map fun j => polyMNum n i j * powLo zS j).sum : Int) : ℝ) / (S : ℝ)) /
        (polyMDen n i : ℝ) := by ring
  refine le_trans hf' ?_
  rw [hstep, hmap]
  refine div_le_div_of_nonneg_right ?_ hdenR.le
  refine Finset.sum_le_sum fun j _ => ?_
  have hnum_nn : (0 : ℝ) ≤ (polyMNum n i j : ℝ) := by unfold polyMNum; positivity
  exact mul_le_mul_of_nonneg_left (val_powLo_le hz j) hnum_nn

theorem le_val_polyMHi {n i : Nat} {zS : Int} (hz : 0 ≤ zS) :
    ParallelSections.polyM n i (val zS) ≤ val (polyMHi n i zS) := by
  unfold polyMHi ParallelSections.polyM
  rw [foldl_add_eq_sum, zero_add]
  have hden_pos : (0 : Int) < polyMDen n i := by
    unfold polyMDen; exact_mod_cast Nat.factorial_pos (n + i)
  have hc := div_le_cdiv (a := ((List.range n).map fun j => polyMNum n i j * powHi zS j).sum) hden_pos
  have hc' := div_le_div_of_nonneg_right hc S_pos.le
  unfold val at hc' ⊢
  rw [Finset.mul_sum]
  have hsum_eq : ∑ j ∈ Finset.range n,
      (Nat.factorial (n - 1) : ℝ) / (Nat.factorial (n + i) : ℝ) *
        ((Nat.factorial (j + i) : ℝ) / (Nat.factorial j : ℝ) * ((zS : ℝ) / (S : ℝ)) ^ j) =
      (∑ j ∈ Finset.range n, (polyMNum n i j : ℝ) * ((zS : ℝ) / (S : ℝ)) ^ j) / (polyMDen n i : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => polyM_term_eq n i j _
  rw [hsum_eq]
  have hmap : ((((List.range n).map fun j => polyMNum n i j * powHi zS j).sum : Int) : ℝ) / (S : ℝ) =
      ∑ j ∈ Finset.range n, (polyMNum n i j : ℝ) * val (powHi zS j) := by
    rw [Int.cast_list_sum, List.map_map, list_range_sum_eq_finset_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Int.cast_mul, val]
    ring
  have hdenR : (0 : ℝ) < (polyMDen n i : ℝ) := by exact_mod_cast hden_pos
  have hstep : (((((List.range n).map fun j => polyMNum n i j * powHi zS j).sum : Int) : ℝ) /
      (polyMDen n i : ℝ)) / (S : ℝ) =
      (((((List.range n).map fun j => polyMNum n i j * powHi zS j).sum : Int) : ℝ) / (S : ℝ)) /
        (polyMDen n i : ℝ) := by ring
  refine le_trans ?_ hc'
  rw [hstep, hmap]
  refine div_le_div_of_nonneg_right ?_ hdenR.le
  refine Finset.sum_le_sum fun j _ => ?_
  have hnum_nn : (0 : ℝ) ≤ (polyMNum n i j : ℝ) := by unfold polyMNum; positivity
  exact mul_le_mul_of_nonneg_left (le_val_powHi hz j) hnum_nn

/-- Pure `Int` checker for a universal density witness `(tPct, zS, bndHi)` in dimension `n`. -/
def checkUnivWitness (n : Nat) (tPct : Nat) (zS bndHi : Int) : Bool :=
  let tS : Int := (tPct : Int) * (S / 100)
  let m0Lo := polyMLo n 0 zS
  let m0Hi := polyMHi n 0 zS
  let m2Lo := polyMLo n 2 zS
  let t2Lo := mulLo tS tS
  let lhsHi := m0Hi * 2
  let rhsLo := (((n + 1) * (n + 2) : Nat) : Int) * mulLo t2Lo m2Lo
  let denomLo := mulLo tS m0Lo
  let numHi := powHi zS (n - 1)
  decide (0 < tPct) && decide (tPct < 100) &&
  decide (6 * S * S < ((n + 1) * (n + 2) : Int) * tS * tS) &&
  decide (0 < zS) && decide (zS < S) &&
  decide (0 < m0Lo) && decide (0 < denomLo) &&
  decide (lhsHi < rhsLo) &&
  decide (divHiPos numHi denomLo ≤ bndHi)

theorem checkUnivWitness_sound {n tPct : Nat} {zS bndHi : Int} (hn : 3 ≤ n)
    (hc : checkUnivWitness n tPct zS bndHi = true)
    {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ParallelSections.sectionDensity K v ((tPct : ℝ) / 100) ≤ val bndHi := by
  simp only [checkUnivWitness, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨ht0, ht100⟩, htD⟩, hz0⟩, hz1⟩, hm0_pos⟩, hden_pos⟩, hw⟩, hbnd⟩
  have htS_eq : val ((tPct : Int) * (S / 100)) = (tPct : ℝ) / 100 := by
    unfold val S; push_cast; ring
  have ht_pos : (0 : ℝ) < (tPct : ℝ) / 100 := by positivity
  have ht_lt1 : (tPct : ℝ) / 100 < 1 := by
    have : (tPct : ℝ) < 100 := by exact_mod_cast ht100
    linarith
  have ht_gt_invD : 1 / (HConst n / Real.sqrt 3) < (tPct : ℝ) / 100 := by
    have hH2 : (HConst n) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
      unfold HConst; exact Real.sq_sqrt (by positivity)
    have hD_pos : 0 < HConst n / Real.sqrt 3 := by unfold HConst; positivity
    rw [div_lt_iff₀ hD_pos]
    have hsq : 1 < ((tPct : ℝ) / 100 * (HConst n / Real.sqrt 3)) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, hH2, Real.sq_sqrt (by norm_num)]
      have hcast : (6 : ℝ) * (S : ℝ) * (S : ℝ) <
          (((n + 1) * (n + 2) : Nat) : ℝ) * ((tPct : ℝ) * ((S / 100 : Int) : ℝ)) *
            ((tPct : ℝ) * ((S / 100 : Int) : ℝ)) := by exact_mod_cast htD
      have hSval : ((S / 100 : Int) : ℝ) = (S : ℝ) / 100 := by unfold S; norm_num
      rw [hSval] at hcast
      push_cast at hcast
      have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := pow_pos S_pos 2
      have hcalc : (tPct : ℝ) ^ 2 / 100 ^ 2 * ((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / 3) =
          (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((tPct : ℝ) * ((S : ℝ) / 100)) *
            ((tPct : ℝ) * ((S : ℝ) / 100))) / (6 * (S : ℝ) * (S : ℝ)) := by
        field_simp [S_pos.ne']
        ring
      rw [hcalc, one_lt_div (mul_pos (mul_pos (by norm_num) S_pos) S_pos)]
      linarith
    have hnn : 0 ≤ (tPct : ℝ) / 100 * (HConst n / Real.sqrt 3) := by positivity
    nlinarith
  have hz_pos : 0 < val zS := val_pos hz0
  have hz_lt1 : val zS < 1 := by rw [← val_S]; exact val_lt hz1
  have hm0_le : ParallelSections.polyM n 0 (val zS) ≤ val (polyMHi n 0 zS) := le_val_polyMHi hz0.le
  have hm0_ge : val (polyMLo n 0 zS) ≤ ParallelSections.polyM n 0 (val zS) := val_polyMLo_le hz0.le
  have hm2_ge : val (polyMLo n 2 zS) ≤ ParallelSections.polyM n 2 (val zS) := val_polyMLo_le hz0.le
  have hH2 : (HConst n) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
    unfold HConst; exact Real.sq_sqrt (by positivity)
  have hw_real : ParallelSections.polyM n 0 (val zS) / (HConst n) ^ 2 <
      ((tPct : ℝ) / 100) ^ 2 * ParallelSections.polyM n 2 (val zS) := by
    rw [hH2, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hw_val : val (polyMHi n 0 zS) * 2 <
        (((n + 1) * (n + 2) : Nat) : ℝ) * val (mulLo (mulLo ((tPct : Int) * (S / 100)) ((tPct : Int) * (S / 100))) (polyMLo n 2 zS)) := by
      have hcast : ((polyMHi n 0 zS * 2 : Int) : ℝ) <
          ((((n + 1) * (n + 2) : Nat) : Int) * mulLo (mulLo ((tPct : Int) * (S / 100)) ((tPct : Int) * (S / 100))) (polyMLo n 2 zS) : ℝ) := by
        exact_mod_cast hw
      unfold val
      have hdiv := div_lt_div_of_pos_right hcast S_pos
      push_cast at hdiv ⊢
      have hL : (polyMHi n 0 zS : ℝ) / (S : ℝ) * 2 = ((polyMHi n 0 zS : ℝ) * 2) / (S : ℝ) := by ring
      have hR : ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          ((mulLo (mulLo ((tPct : Int) * (S / 100)) ((tPct : Int) * (S / 100))) (polyMLo n 2 zS) : Int) : ℝ) / (S : ℝ) =
          ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          (((mulLo (mulLo ((tPct : Int) * (S / 100)) ((tPct : Int) * (S / 100))) (polyMLo n 2 zS) : Int) : ℝ) / (S : ℝ)) := by ring
      linarith
    have hm2_lo_nn : 0 ≤ val (polyMLo n 2 zS) := by
      unfold polyMLo
      rw [foldl_add_eq_sum, zero_add]
      have hden_pos : (0 : Int) < polyMDen n 2 := by unfold polyMDen; exact_mod_cast Nat.factorial_pos (n + 2)
      refine val_nonneg (Int.ediv_nonneg ?_ hden_pos.le)
      have hsum_nn : ∀ l : List Nat, (0 : Int) ≤ (l.map fun j => polyMNum n 2 j * powLo zS j).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          have hnum : (0 : Int) ≤ polyMNum n 2 a := by unfold polyMNum; exact_mod_cast Nat.zero_le _
          exact Int.add_nonneg (Int.mul_nonneg hnum (powLo_nonneg hz0.le a)) ih
      exact hsum_nn (List.range n)
    have ht2_le : val (mulLo ((tPct : Int) * (S / 100)) ((tPct : Int) * (S / 100))) ≤ ((tPct : ℝ) / 100) ^ 2 := by
      rw [sq, ← htS_eq]; exact val_mulLo_le _ _
    have hprod_le : val (mulLo (mulLo ((tPct : Int) * (S / 100)) ((tPct : Int) * (S / 100))) (polyMLo n 2 zS)) ≤
        ((tPct : ℝ) / 100) ^ 2 * ParallelSections.polyM n 2 (val zS) := by
      refine le_trans (val_mulLo_le _ _) ?_
      exact mul_le_mul ht2_le hm2_ge hm2_lo_nn (sq_nonneg _)
    have hnn_n : (0 : ℝ) ≤ (((n + 1) * (n + 2) : Nat) : ℝ) := by positivity
    push_cast at hw_val ⊢
    nlinarith
  have hsec := ParallelSections.sectionDensity_universal_witness hn hK v ht_gt_invD ht_lt1 hz_pos hz_lt1 hw_real
  refine le_trans hsec ?_
  have hnum_le : (val zS) ^ (n - 1) ≤ val (powHi zS (n - 1)) := le_val_powHi hz0.le (n - 1)
  have hden_le : val (mulLo ((tPct : Int) * (S / 100)) (polyMLo n 0 zS)) ≤
      ((tPct : ℝ) / 100) * ParallelSections.polyM n 0 (val zS) := by
    refine le_trans (val_mulLo_le _ _) ?_
    rw [htS_eq]
    exact mul_le_mul_of_nonneg_left hm0_ge ht_pos.le
  have hden_posR : 0 < val (mulLo ((tPct : Int) * (S / 100)) (polyMLo n 0 zS)) := val_pos hden_pos
  calc (val zS) ^ (n - 1) / (((tPct : ℝ) / 100) * ParallelSections.polyM n 0 (val zS))
      ≤ val (powHi zS (n - 1)) / val (mulLo ((tPct : Int) * (S / 100)) (polyMLo n 0 zS)) :=
        div_le_div₀ (le_trans (pow_nonneg hz_pos.le _) hnum_le) hnum_le hden_posR hden_le
    _ ≤ val (divHiPos (powHi zS (n - 1)) (mulLo ((tPct : Int) * (S / 100)) (polyMLo n 0 zS))) :=
        le_val_divHiPos hden_pos
    _ ≤ val bndHi := val_mono hbnd

/-- Pure `Int` checker for a plateau witness `(tPct, hS, zS, capHi)` in dimension `n`. -/
def checkPlateauWitness (n tPct : Nat) (hS zS capHi : Int) : Bool :=
  let tS : Int := (tPct : Int) * (S / 100)
  let m0Lo := polyMLo n 0 zS
  let m0Hi := polyMHi n 0 zS
  let m1Lo := polyMLo n 1 zS
  let m2Lo := polyMLo n 2 zS
  let invHLo := divLoPos S hS
  let invHHi := divHiPos S hS
  let sNumLo := invHLo - mulHi tS m0Hi
  let sNumHi := invHHi - mulLo tS m0Lo
  let oneSubM0Hi := S - m0Lo
  let oneSubM0Lo := S - m0Hi
  let sLo := divLoPos sNumLo oneSubM0Hi
  let sHi := divHiPos sNumHi oneSubM0Lo
  let lLo := tS - sHi
  let s3Lo := fdiv (mulLo (mulLo sLo sLo) sLo) 3
  let term0 := mulLo (mulLo sLo sLo) m0Lo
  let term1 := 2 * mulLo (mulLo sLo lLo) m1Lo
  let term2 := mulLo (mulLo lLo lLo) m2Lo
  let innerLo := s3Lo + mulLo lLo (term0 + term1 + term2)
  let costLo := mulLo hS innerLo
  decide (0 < tPct) && decide (0 < hS) &&
  decide (S < mulLo hS tS) &&
  decide (0 ≤ zS) && decide (zS < S) &&
  decide (0 < m0Lo) && decide (m0Hi < S) &&
  decide (0 ≤ m1Lo) && decide (0 ≤ m2Lo) &&
  decide (0 ≤ sNumLo) && decide (0 ≤ sLo) && decide (sHi < tS) &&
  decide (0 ≤ lLo) &&
  decide (2 * S ≤ (((n + 1) * (n + 2) : Nat) : Int) * costLo) &&
  decide (mulHi hS (powHi zS (n - 1)) ≤ capHi)

theorem checkPlateauWitness_sound {n tPct : Nat} {hS zS capHi : Int} (hn : 3 ≤ n)
    (hc : checkPlateauWitness n tPct hS zS capHi = true)
    {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hC : ParallelSections.centralVal K v ≤ val hS) :
    ParallelSections.sectionDensity K v ((tPct : ℝ) / 100) ≤ val capHi := by
  simp only [checkPlateauWitness, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht0, hh0⟩, hht⟩, hz0⟩, hz1⟩, hm0_pos⟩, hm0_lt1⟩, hm1_nn⟩, hm2_nn⟩,
    hsNum_nn⟩, hsLo_nn⟩, hsHi_lt⟩, hlLo_nn⟩, hcost⟩, hcap⟩
  set tS : Int := (tPct : Int) * (S / 100)
  have htS_eq : val tS = (tPct : ℝ) / 100 := by dsimp [tS]; unfold val S; push_cast; ring
  have ht_pos : 0 < val tS := by rw [htS_eq]; positivity
  have hh_pos : 0 < val hS := val_pos hh0
  have hhtR : 1 < val hS * ((tPct : ℝ) / 100) := by
    rw [← val_S, ← htS_eq]
    exact lt_of_lt_of_le (val_lt hht) (val_mulLo_le hS tS)
  have hz_nn : 0 ≤ val zS := val_nonneg hz0
  have hz_lt1 : val zS < 1 := by rw [← val_S]; exact val_lt hz1
  set m0 := ParallelSections.polyM n 0 (val zS)
  set m1 := ParallelSections.polyM n 1 (val zS)
  set m2 := ParallelSections.polyM n 2 (val zS)
  have hm0_lo : val (polyMLo n 0 zS) ≤ m0 := val_polyMLo_le hz0
  have hm0_hi : m0 ≤ val (polyMHi n 0 zS) := le_val_polyMHi hz0
  have hm1_lo : val (polyMLo n 1 zS) ≤ m1 := val_polyMLo_le hz0
  have hm2_lo : val (polyMLo n 2 zS) ≤ m2 := val_polyMLo_le hz0
  have h1m0_lo_pos : (0 : Int) < S - polyMHi n 0 zS := by omega
  have h1m0_hi_pos : (0 : Int) < S - polyMLo n 0 zS := by
    have : polyMLo n 0 zS ≤ polyMHi n 0 zS := by
      have := le_trans hm0_lo hm0_hi
      unfold val at this
      have hdiv := (div_le_div_iff_of_pos_right S_pos).mp this
      exact_mod_cast hdiv
    omega
  have h1m0_pos : 0 < 1 - m0 := by
    have hlt : m0 < 1 := lt_of_le_of_lt hm0_hi (by rw [← val_S]; exact val_lt hm0_lt1)
    linarith
  have h1m0_le : 1 - m0 ≤ val (S - polyMLo n 0 zS) := by
    rw [val_sub, val_S]; linarith
  have h1m0_ge : val (S - polyMHi n 0 zS) ≤ 1 - m0 := by
    rw [val_sub, val_S]; linarith
  set s : ℝ := (1 / val hS - ((tPct : ℝ) / 100) * m0) / (1 - m0)
  have hinv_lo : val (divLoPos S hS) ≤ 1 / val hS := by
    rw [← val_S]; exact val_divLoPos_le hh0
  have hinv_hi : 1 / val hS ≤ val (divHiPos S hS) := by
    rw [← val_S]; exact le_val_divHiPos hh0
  have hsNum_lo : val (divLoPos S hS - mulHi tS (polyMHi n 0 zS)) ≤ 1 / val hS - ((tPct : ℝ) / 100) * m0 := by
    rw [val_sub]
    have hmul : ((tPct : ℝ) / 100) * m0 ≤ val (mulHi tS (polyMHi n 0 zS)) := by
      rw [← htS_eq]
      exact le_trans (mul_le_mul_of_nonneg_left hm0_hi ht_pos.le) (le_val_mulHi _ _)
    linarith
  have hsNum_hi : 1 / val hS - ((tPct : ℝ) / 100) * m0 ≤ val (divHiPos S hS - mulLo tS (polyMLo n 0 zS)) := by
    rw [val_sub]
    have hmul : val (mulLo tS (polyMLo n 0 zS)) ≤ ((tPct : ℝ) / 100) * m0 := by
      refine le_trans (val_mulLo_le _ _) ?_
      rw [htS_eq]; exact mul_le_mul_of_nonneg_left hm0_lo (by rw [← htS_eq]; exact ht_pos.le)
    linarith
  set sLo := divLoPos (divLoPos S hS - mulHi tS (polyMHi n 0 zS)) (S - polyMLo n 0 zS)
  set sHi := divHiPos (divHiPos S hS - mulLo tS (polyMLo n 0 zS)) (S - polyMHi n 0 zS)
  have hs_ge : val sLo ≤ s := by
    dsimp [sLo, s]
    refine le_trans (val_divLoPos_le h1m0_hi_pos) ?_
    have hnum_nn : 0 ≤ val (divLoPos S hS - mulHi tS (polyMHi n 0 zS)) := val_nonneg hsNum_nn
    exact div_le_div₀ (le_trans hnum_nn hsNum_lo) hsNum_lo h1m0_pos h1m0_le
  have hs_le : s ≤ val sHi := by
    dsimp [sHi, s]
    refine le_trans ?_ (le_val_divHiPos h1m0_lo_pos)
    have hnum_nn : 0 ≤ 1 / val hS - ((tPct : ℝ) / 100) * m0 :=
      le_trans (val_nonneg hsNum_nn) hsNum_lo
    exact div_le_div₀ (le_trans hnum_nn hsNum_hi) hsNum_hi (val_pos h1m0_lo_pos) h1m0_ge
  have hs0 : 0 ≤ s := le_trans (val_nonneg hsLo_nn) hs_ge
  have hst : s < (tPct : ℝ) / 100 := lt_of_le_of_lt hs_le (by rw [← htS_eq]; exact val_lt hsHi_lt)
  set l : ℝ := (tPct : ℝ) / 100 - s
  set lLo := tS - sHi
  have hl_ge : val lLo ≤ l := by
    dsimp [lLo, l]; rw [val_sub, htS_eq]; linarith
  have hlLo_nnR : 0 ≤ val lLo := val_nonneg hlLo_nn
  have hsLo_nnR : 0 ≤ val sLo := val_nonneg hsLo_nn
  -- Lower bound cost!
  have hs2_ge : val (mulLo sLo sLo) ≤ s ^ 2 := by
    rw [sq]; exact le_trans (val_mulLo_le _ _) (mul_le_mul hs_ge hs_ge hsLo_nnR hs0)
  have hs2_nn : 0 ≤ val (mulLo sLo sLo) := val_nonneg (Int.ediv_nonneg (Int.mul_nonneg hsLo_nn hsLo_nn) S_pos_int.le)
  have hs3_ge : val (fdiv (mulLo (mulLo sLo sLo) sLo) 3) ≤ s ^ 3 / 3 := by
    unfold val
    have hf := fdiv_le_div (a := mulLo (mulLo sLo sLo) sLo) (by decide : (0 : Int) < 3)
    have hf' := div_le_div_of_nonneg_right hf S_pos.le
    push_cast at hf'
    have h3 : val (mulLo (mulLo sLo sLo) sLo) ≤ s ^ 3 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
      exact le_trans (val_mulLo_le _ _) (mul_le_mul hs2_ge hs_ge hsLo_nnR (sq_nonneg s))
    unfold val at h3
    have hcomm : ((mulLo (mulLo sLo sLo) sLo : Int) : ℝ) / 3 / (S : ℝ) =
        ((mulLo (mulLo sLo sLo) sLo : Int) : ℝ) / (S : ℝ) / 3 := by ring
    linarith
  have ht0_ge : val (mulLo (mulLo sLo sLo) (polyMLo n 0 zS)) ≤ s ^ 2 * m0 :=
    le_trans (val_mulLo_le _ _) (mul_le_mul hs2_ge hm0_lo (val_pos hm0_pos).le (sq_nonneg s))
  have hsl_ge : val (mulLo sLo lLo) ≤ s * l :=
    le_trans (val_mulLo_le _ _) (mul_le_mul hs_ge hl_ge hlLo_nnR hs0)
  have ht1_ge : val (2 * mulLo (mulLo sLo lLo) (polyMLo n 1 zS)) ≤ 2 * s * l * m1 := by
    have hrew : val (2 * mulLo (mulLo sLo lLo) (polyMLo n 1 zS)) =
        2 * val (mulLo (mulLo sLo lLo) (polyMLo n 1 zS)) := by unfold val; push_cast; ring
    rw [hrew]
    have hm := le_trans (val_mulLo_le _ _) (mul_le_mul hsl_ge hm1_lo (val_nonneg hm1_nn) (mul_nonneg hs0 (le_trans hlLo_nnR hl_ge)))
    linarith
  have hl2_ge : val (mulLo lLo lLo) ≤ l ^ 2 := by
    rw [sq]; exact le_trans (val_mulLo_le _ _) (mul_le_mul hl_ge hl_ge hlLo_nnR (le_trans hlLo_nnR hl_ge))
  have ht2_ge : val (mulLo (mulLo lLo lLo) (polyMLo n 2 zS)) ≤ l ^ 2 * m2 :=
    le_trans (val_mulLo_le _ _) (mul_le_mul hl2_ge hm2_lo (val_nonneg hm2_nn) (sq_nonneg l))
  have hsum_nn : 0 ≤ val (mulLo (mulLo sLo sLo) (polyMLo n 0 zS) +
      2 * mulLo (mulLo sLo lLo) (polyMLo n 1 zS) + mulLo (mulLo lLo lLo) (polyMLo n 2 zS)) := by
    have a0 : (0 : Int) ≤ mulLo (mulLo sLo sLo) (polyMLo n 0 zS) :=
      Int.ediv_nonneg (Int.mul_nonneg (Int.ediv_nonneg (Int.mul_nonneg hsLo_nn hsLo_nn) S_pos_int.le) hm0_pos.le) S_pos_int.le
    have a1 : (0 : Int) ≤ 2 * mulLo (mulLo sLo lLo) (polyMLo n 1 zS) :=
      Int.mul_nonneg (by decide) (Int.ediv_nonneg (Int.mul_nonneg (Int.ediv_nonneg (Int.mul_nonneg hsLo_nn hlLo_nn) S_pos_int.le) hm1_nn) S_pos_int.le)
    have a2 : (0 : Int) ≤ mulLo (mulLo lLo lLo) (polyMLo n 2 zS) :=
      Int.ediv_nonneg (Int.mul_nonneg (Int.ediv_nonneg (Int.mul_nonneg hlLo_nn hlLo_nn) S_pos_int.le) hm2_nn) S_pos_int.le
    exact val_nonneg (by omega)
  have hinner_ge : val (fdiv (mulLo (mulLo sLo sLo) sLo) 3 +
      mulLo lLo (mulLo (mulLo sLo sLo) (polyMLo n 0 zS) +
        2 * mulLo (mulLo sLo lLo) (polyMLo n 1 zS) + mulLo (mulLo lLo lLo) (polyMLo n 2 zS))) ≤
      s ^ 3 / 3 + l * (s ^ 2 * m0 + 2 * s * l * m1 + l ^ 2 * m2) := by
    rw [val_add]
    have hmul : val (mulLo lLo (mulLo (mulLo sLo sLo) (polyMLo n 0 zS) +
        2 * mulLo (mulLo sLo lLo) (polyMLo n 1 zS) + mulLo (mulLo lLo lLo) (polyMLo n 2 zS))) ≤
        l * (s ^ 2 * m0 + 2 * s * l * m1 + l ^ 2 * m2) := by
      refine le_trans (val_mulLo_le _ _) ?_
      refine mul_le_mul hl_ge ?_ hsum_nn (le_trans hlLo_nnR hl_ge)
      rw [val_add, val_add]
      linarith
    linarith
  have hcost_ge : val (mulLo hS (fdiv (mulLo (mulLo sLo sLo) sLo) 3 +
      mulLo lLo (mulLo (mulLo sLo sLo) (polyMLo n 0 zS) +
        2 * mulLo (mulLo sLo lLo) (polyMLo n 1 zS) + mulLo (mulLo lLo lLo) (polyMLo n 2 zS)))) ≤
      val hS * (s ^ 3 / 3 + l * (s ^ 2 * m0 + 2 * s * l * m1 + l ^ 2 * m2)) :=
    le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left hinner_ge hh_pos.le)
  have hsec_cond : (HConst n) ^ (-2 : ℤ) ≤
      val hS * (s ^ 3 / 3 + l * (s ^ 2 * m0 + 2 * s * l * m1 + l ^ 2 * m2)) := by
    have hH2 : (HConst n) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
      unfold HConst; exact Real.sq_sqrt (by positivity)
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, hH2, inv_div]
    rw [div_le_iff₀ (by positivity)]
    have hcast : (2 : ℝ) * (S : ℝ) ≤
        (((n + 1) * (n + 2) : Nat) : ℝ) *
          (mulLo hS (fdiv (mulLo (mulLo sLo sLo) sLo) 3 +
            mulLo lLo (mulLo (mulLo sLo sLo) (polyMLo n 0 zS) +
              2 * mulLo (mulLo sLo lLo) (polyMLo n 1 zS) + mulLo (mulLo lLo lLo) (polyMLo n 2 zS))) : ℝ) := by
      exact_mod_cast hcost
    have hdiv := div_le_div_of_nonneg_right hcast S_pos.le
    rw [mul_div_cancel_right₀ _ S_pos.ne', mul_div_assoc] at hdiv
    change 2 ≤ (((n + 1) * (n + 2) : Nat) : ℝ) * val _ at hdiv
    push_cast at hdiv
    nlinarith
  have hplat := ParallelSections.sectionDensity_plateau hn hK v hC hhtR hz_nn hz_lt1 hs0 hst hsec_cond
  refine le_trans hplat ?_
  calc val hS * (val zS) ^ (n - 1)
      ≤ val hS * val (powHi zS (n - 1)) := mul_le_mul_of_nonneg_left (le_val_powHi hz0 (n - 1)) hh_pos.le
    _ ≤ val (mulHi hS (powHi zS (n - 1))) := le_val_mulHi _ _
    _ ≤ val capHi := val_mono hcap

/-! ## `DtFn` Lower Bound Checker (with Square-Root Witness for Even `n`) -/

/-- Pure `Int` lower bound on `DtFn n (tPct/100) (val uS)` using sqrt witness `sw` (used when `n` is even). -/
def dtValLo (n tPct : Nat) (cLo uS sw : Int) : Int :=
  let tuHi := cdiv (uS * (tPct : Int)) 100
  let tu2Hi := mulHi tuHi tuHi
  let remLo := maxI 0 (S - tu2Hi)
  let pLo :=
    if (n - 1) % 2 = 0 then powLo remLo ((n - 1) / 2)
    else mulLo (powLo remLo ((n - 1) / 2)) sw
  mulLo (mulLo cLo uS) pLo

def checkDtWitness (n tPct : Nat) (uS sw : Int) : Bool :=
  if (n - 1) % 2 = 0 then true
  else
    let tuHi := cdiv (uS * (tPct : Int)) 100
    let tu2Hi := mulHi tuHi tuHi
    let remLo := maxI 0 (S - tu2Hi)
    decide (0 ≤ sw) && decide (sw * sw ≤ remLo * S)

theorem val_dtValLo_le {n tPct : Nat} {cLo uS sw : Int} (hn : 3 ≤ n)
    (hc0 : 0 ≤ cLo) (hc : val cLo ≤ ParallelSections.cConst n)
    (hu0 : 0 ≤ uS) (hsw : checkDtWitness n tPct uS sw = true) :
    val (dtValLo n tPct cLo uS sw) ≤ ParallelSections.DtFn n ((tPct : ℝ) / 100) (val uS) := by
  unfold dtValLo ParallelSections.DtFn
  set tuHi := cdiv (uS * (tPct : Int)) 100
  set tu2Hi := mulHi tuHi tuHi
  set remLo := maxI 0 (S - tu2Hi)
  have htu_ge : ((tPct : ℝ) / 100) * val uS ≤ val tuHi := by
    have hc1 := div_le_cdiv (a := uS * (tPct : Int)) (by decide : (0 : Int) < 100)
    have hc2 := div_le_div_of_nonneg_right hc1 S_pos.le
    unfold val at hc2 ⊢
    push_cast at hc2 ⊢
    have hcomm : (uS : ℝ) * (tPct : ℝ) / 100 / (S : ℝ) = (tPct : ℝ) / 100 * ((uS : ℝ) / (S : ℝ)) := by ring
    linarith
  have htu_nn : 0 ≤ ((tPct : ℝ) / 100) * val uS := mul_nonneg (by positivity) (val_nonneg hu0)
  have htu2_ge : ((tPct : ℝ) / 100) ^ 2 * (val uS) ^ 2 ≤ val tu2Hi := by
    have h1 : (((tPct : ℝ) / 100) * val uS) ^ 2 ≤ (val tuHi) ^ 2 :=
      pow_le_pow_left₀ htu_nn htu_ge 2
    rw [mul_pow] at h1
    exact le_trans h1 (by rw [sq]; exact le_val_mulHi tuHi tuHi)
  have hrem_le : val remLo ≤ max 0 (1 - ((tPct : ℝ) / 100) ^ 2 * (val uS) ^ 2) := by
    dsimp [remLo]
    rw [val_maxI, val_zero, val_sub, val_S]
    exact max_le_max_left 0 (by linarith)
  have hrem_nn : 0 ≤ remLo := by
    dsimp [remLo, maxI]; split_ifs with h <;> omega
  have hpow_le : val (if (n - 1) % 2 = 0 then powLo remLo ((n - 1) / 2)
      else mulLo (powLo remLo ((n - 1) / 2)) sw) ≤
      (max 0 (1 - ((tPct : ℝ) / 100) ^ 2 * (val uS) ^ 2)) ^ (((n : ℝ) - 1) / 2) := by
    by_cases hev : (n - 1) % 2 = 0
    · rw [if_pos hev]
      have hexp : ((n : ℝ) - 1) / 2 = (((n - 1) / 2 : Nat) : ℝ) := by
        have hnat : n - 1 = 2 * ((n - 1) / 2) := by omega
        have h1 : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [← h1]
        have : ((n - 1 : Nat) : ℝ) = 2 * (((n - 1) / 2 : Nat) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hexp, Real.rpow_natCast]
      exact le_trans (val_powLo_le hrem_nn _) (pow_le_pow_left₀ (val_nonneg hrem_nn) hrem_le _)
    · rw [if_neg hev]
      simp only [checkDtWitness, if_neg hev, Bool.and_eq_true, decide_eq_true_eq] at hsw
      have hsq_le : val sw ≤ Real.sqrt (max 0 (1 - ((tPct : ℝ) / 100) ^ 2 * (val uS) ^ 2)) :=
        le_trans (val_sqrtLo_le hsw.1 hsw.2) (Real.sqrt_le_sqrt hrem_le)
      have hexp : ((n : ℝ) - 1) / 2 = (((n - 1) / 2 : Nat) : ℝ) + 1 / 2 := by
        have hnat : n - 1 = 2 * ((n - 1) / 2) + 1 := by omega
        have h1 : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [← h1]
        have : ((n - 1 : Nat) : ℝ) = 2 * (((n - 1) / 2 : Nat) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      rw [hexp]
      set m := max (0 : ℝ) (1 - ((tPct : ℝ) / 100) ^ 2 * (val uS) ^ 2)
      have hm_nn : 0 ≤ m := le_max_left _ _
      rcases hm_nn.eq_or_lt with hm0 | hmpos
      · rw [← hm0, Real.zero_rpow (by positivity)]
        have hrem0 : val remLo ≤ 0 := hm0 ▸ hrem_le
        have hsw0 : val sw ≤ 0 := by rw [← hm0, Real.sqrt_zero] at hsq_le; exact hsq_le
        have hsw_eq0 : val sw = 0 := le_antisymm hsw0 (val_nonneg hsw.1)
        have hmul0 : val (mulLo (powLo remLo ((n - 1) / 2)) sw) ≤ 0 := by
          refine le_trans (val_mulLo_le _ _) ?_
          rw [hsw_eq0, mul_zero]
        exact hmul0
      · rw [Real.rpow_add hmpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        refine le_trans (val_mulLo_le _ _) ?_
        exact mul_le_mul
          (le_trans (val_powLo_le hrem_nn _) (pow_le_pow_left₀ (val_nonneg hrem_nn) hrem_le _))
          hsq_le (val_nonneg hsw.1) (pow_nonneg hmpos.le _)
  have hcu_le : val (mulLo cLo uS) ≤ ParallelSections.cConst n * val uS :=
    le_trans (val_mulLo_le cLo uS) (mul_le_mul_of_nonneg_right hc (val_nonneg hu0))
  have hcu_nn : 0 ≤ val (mulLo cLo uS) :=
    val_nonneg (Int.ediv_nonneg (Int.mul_nonneg hc0 hu0) S_pos_int.le)
  have hp_nn : 0 ≤ val (if (n - 1) % 2 = 0 then powLo remLo ((n - 1) / 2)
      else mulLo (powLo remLo ((n - 1) / 2)) sw) := by
    by_cases hev : (n - 1) % 2 = 0
    · rw [if_pos hev]; exact val_nonneg (powLo_nonneg hrem_nn _)
    · rw [if_neg hev]
      simp only [checkDtWitness, if_neg hev, Bool.and_eq_true, decide_eq_true_eq] at hsw
      exact val_nonneg (Int.ediv_nonneg (Int.mul_nonneg (powLo_nonneg hrem_nn _) hsw.1) S_pos_int.le)
  refine le_trans (val_mulLo_le _ _) ?_
  exact mul_le_mul hcu_le hpow_le hp_nn (mul_nonneg (le_trans (val_nonneg hc0) hc) (val_nonneg hu0))

end PowersSlicing.Cert.IA