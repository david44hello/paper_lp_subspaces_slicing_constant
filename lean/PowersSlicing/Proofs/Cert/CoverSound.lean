-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Proofs.Cert.IntervalSound

@[expose] public section

open Real PowersSlicing.Proofs

namespace PowersSlicing.Cert.IA

/-! # §5 Cover Soundness for Single-Threshold (`7 ≤ n ≤ 10`) and Multi-Threshold (`3 ≤ n ≤ 6`)

Proves:
- `checkSingleCover_sound` (`7 ≤ n ≤ 10`): `∀ u ∈ [1, H_n/√3], 0 < P_single(u)`
- `checkRadCover_sound` (`3 ≤ n ≤ 6`): `∀ u ∈ [1, H_n/√3], val P.tr < P_rad(u)`
- `checkCenCover_sound` (`3 ≤ n ≤ 6`): `∀ v ∈ S^{n-1}, val P.tc < F_cen(v)`
-/

/-- Scaled-integer (`S = 10^12`) dimension constants for dimension `n`. -/
structure DimConsts where
  n : Nat
  aLo : Int
  aHi : Int
  DLo : Int
  DHi : Int
  THi : Int
  invTLo : Int
  ALo : Int
  AHi : Int
  cLo : Int
  cHi : Int
  aNLo : Int
  aNHi : Int
  linLo : Int
  powBaseHi : Int

/-- Validity certificate linking a `DimConsts` record to exact real constants. -/
structure DimConstsValid (C : DimConsts) : Prop where
  hn3 : 3 ≤ C.n
  haLo_pos : 0 < C.aLo
  haLo : val C.aLo ≤ aConst C.n
  haHi : aConst C.n ≤ val C.aHi
  hDLo_pos : 0 < C.DLo
  hDLo : val C.DLo ≤ HConst C.n / Real.sqrt 3
  hDHi : HConst C.n / Real.sqrt 3 ≤ val C.DHi
  hTHi_pos : 0 < C.THi
  hTHi : TConst C.n ≤ val C.THi
  hinvTLo_pos : 0 < C.invTLo
  hinvTLo : val C.invTLo ≤ (TConst C.n)⁻¹
  hALo_pos : 0 < C.ALo
  hALo : val C.ALo ≤ AConst C.n
  hAHi : AConst C.n ≤ val C.AHi
  hcLo_pos : 0 < C.cLo
  hcLo : val C.cLo ≤ ParallelSections.cConst C.n
  hcHi : ParallelSections.cConst C.n ≤ val C.cHi
  haNLo_pos : 0 < C.aNLo
  haNLo : val C.aNLo ≤ (aConst C.n) ^ C.n
  haNHi : (aConst C.n) ^ C.n ≤ val C.aNHi
  hlinLo_pos : 0 < C.linLo
  hlinLo : val C.linLo ≤ (aConst C.n) ^ (C.n + 1)
  hpowBaseHi : (aConst C.n) ^ C.n * AConst C.n ≤ val C.powBaseHi

/-! ## Helper: Common `P_0(u)` Lower Bound on `[L, R]` -/

/-- Pure `Int` lower bound on `u^n * (a^{n+1} u - (a^n A + vol * a^n)) + vol/T + iso*(1 - (a u)^{-2})`. -/
def p0LowerInt (C : DimConsts) (iso vol L R : Int) : Int :=
  let powerHi := C.powBaseHi + mulHi vol C.aNHi
  let uStarLo := fdiv ((C.n : Int) * powerHi * S) (((C.n + 1 : Nat) : Int) * C.linLo)
  let uStarHi := cdiv ((C.n : Int) * powerHi * S) (((C.n + 1 : Nat) : Int) * C.linLo)
  let polyLo :=
    if ((C.n + 1 : Nat) : Int) * C.linLo * R ≤ (C.n : Int) * powerHi * S then
      mulLo C.linLo (powLo R (C.n + 1)) - mulHi powerHi (powHi R C.n)
    else if (C.n : Int) * powerHi * S ≤ ((C.n + 1 : Nat) : Int) * C.linLo * L then
      mulLo C.linLo (powLo L (C.n + 1)) - mulHi powerHi (powHi L C.n)
    else
      mulLo C.linLo (powLo uStarLo (C.n + 1)) - mulHi powerHi (powHi uStarHi C.n)
  let L2Lo := mulLo L L
  let inv2L2Hi := cdiv (((C.n + 1 : Nat) : Int) * S * S) (2 * L2Lo)
  let isoLo := mulLo iso (S - inv2L2Hi)
  let volInvTLo := mulLo vol C.invTLo
  polyLo + volInvTLo + isoLo

theorem p0LowerInt_sound {C : DimConsts} (hC : DimConstsValid C)
    {iso vol L R : Int} (hiso : 0 < iso) (hvol : 0 < vol)
    (hL1 : S ≤ L) (hLR : L ≤ R)
    {u : ℝ} (hLu : val L ≤ u) (huR : u ≤ val R) :
    let x := aConst C.n * u
    val (p0LowerInt C iso vol L R) ≤
      x ^ C.n * (x - AConst C.n) + val vol * ((TConst C.n)⁻¹ - x ^ C.n) +
        val iso * (1 - x ^ (-2 : ℤ)) := by
  have hn1 : 1 ≤ C.n := le_trans (by decide) hC.hn3
  have hL_pos : 0 < L := lt_of_lt_of_le S_pos_int hL1
  have hR_pos : 0 < R := lt_of_lt_of_le hL_pos hLR
  have hL0 : 0 ≤ val L := val_nonneg hL_pos.le
  have hu_pos : 0 < u := lt_of_lt_of_le (val_pos hL_pos) hLu
  set powerHi := C.powBaseHi + mulHi vol C.aNHi
  have ha_pos : 0 < aConst C.n := lt_of_lt_of_le (val_pos hC.haLo_pos) hC.haLo
  have hlin_pos : 0 < val C.linLo := val_pos hC.hlinLo_pos
  have hpwr_ge : (aConst C.n) ^ C.n * AConst C.n + val vol * (aConst C.n) ^ C.n ≤ val powerHi := by
    dsimp [powerHi]; rw [val_add]
    have h2 : val vol * (aConst C.n) ^ C.n ≤ val (mulHi vol C.aNHi) :=
      le_trans (mul_le_mul_of_nonneg_left hC.haNHi (val_pos hvol).le) (le_val_mulHi _ _)
    linarith [hC.hpowBaseHi]
  have hpwr_pos : 0 < val powerHi := by
    have hA : 0 < AConst C.n := lt_of_lt_of_le (val_pos hC.hALo_pos) hC.hALo
    have hvol_pos : 0 < val vol := val_pos hvol
    have : 0 < (aConst C.n) ^ C.n * AConst C.n + val vol * (aConst C.n) ^ C.n := by positivity
    linarith
  have hpwr_int_pos : (0 : Int) < powerHi := by
    unfold val at hpwr_pos
    have : (0 : ℝ) < (powerHi : ℝ) := (div_pos_iff_of_pos_right S_pos).mp hpwr_pos
    exact_mod_cast this
  -- 1. Polynomial part:
  have hpoly_real : val C.linLo * u ^ (C.n + 1) - val powerHi * u ^ C.n ≤
      (aConst C.n * u) ^ C.n * (aConst C.n * u - AConst C.n) -
        val vol * (aConst C.n * u) ^ C.n := by
    have hrew : (aConst C.n * u) ^ C.n * (aConst C.n * u - AConst C.n) -
        val vol * (aConst C.n * u) ^ C.n =
        (aConst C.n) ^ (C.n + 1) * u ^ (C.n + 1) -
          ((aConst C.n) ^ C.n * AConst C.n + val vol * (aConst C.n) ^ C.n) * u ^ C.n := by
      rw [mul_pow, pow_succ (aConst C.n), pow_succ u]; ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_right hC.hlinLo (pow_nonneg hu_pos.le (C.n + 1))
    have h2 := mul_le_mul_of_nonneg_right hpwr_ge (pow_nonneg hu_pos.le C.n)
    linarith
  set uStarLo := fdiv ((C.n : Int) * powerHi * S) (((C.n + 1 : Nat) : Int) * C.linLo)
  set uStarHi := cdiv ((C.n : Int) * powerHi * S) (((C.n + 1 : Nat) : Int) * C.linLo)
  have hpm := poly_term_lower hn1 hlin_pos hpwr_pos hL0 hLu huR
  have hpoly_le : val (if ((C.n + 1 : Nat) : Int) * C.linLo * R ≤ (C.n : Int) * powerHi * S then
        mulLo C.linLo (powLo R (C.n + 1)) - mulHi powerHi (powHi R C.n)
      else if (C.n : Int) * powerHi * S ≤ ((C.n + 1 : Nat) : Int) * C.linLo * L then
        mulLo C.linLo (powLo L (C.n + 1)) - mulHi powerHi (powHi L C.n)
      else
        mulLo C.linLo (powLo uStarLo (C.n + 1)) - mulHi powerHi (powHi uStarHi C.n)) ≤
      val C.linLo * u ^ (C.n + 1) - val powerHi * u ^ C.n := by
    split_ifs with h1 h2
    · have h1R : ((C.n : ℝ) + 1) * val C.linLo * val R ≤ (C.n : ℝ) * val powerHi := by
        have hc : ((((C.n + 1 : Nat) : Int) * C.linLo * R : Int) : ℝ) ≤ (((C.n : Int) * powerHi * S : Int) : ℝ) := by
          exact_mod_cast h1
        have hdiv := div_le_div_of_nonneg_right hc (pow_pos S_pos 2).le
        unfold val
        push_cast at hdiv ⊢
        have hS : (S : ℝ) ≠ 0 := S_pos.ne'
        have hl : (((C.n : ℝ) + 1) * (C.linLo : ℝ) * (R : ℝ)) / (S : ℝ) ^ 2 =
            ((C.n : ℝ) + 1) * ((C.linLo : ℝ) / (S : ℝ)) * ((R : ℝ) / (S : ℝ)) := by field_simp [hS]
        have hr : ((C.n : ℝ) * (powerHi : ℝ) * (S : ℝ)) / (S : ℝ) ^ 2 =
            (C.n : ℝ) * ((powerHi : ℝ) / (S : ℝ)) := by field_simp [hS]
        linarith
      refine le_trans ?_ (hpm.1 h1R)
      rw [val_sub]
      have ha1 : val (mulLo C.linLo (powLo R (C.n + 1))) ≤ val C.linLo * (val R) ^ (C.n + 1) :=
        le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left (val_powLo_le hR_pos.le _) hlin_pos.le)
      have ha2 : val powerHi * (val R) ^ C.n ≤ val (mulHi powerHi (powHi R C.n)) :=
        le_trans (mul_le_mul_of_nonneg_left (le_val_powHi hR_pos.le _) hpwr_pos.le) (le_val_mulHi _ _)
      linarith
    · have h2R : (C.n : ℝ) * val powerHi ≤ ((C.n : ℝ) + 1) * val C.linLo * val L := by
        have hc : (((C.n : Int) * powerHi * S : Int) : ℝ) ≤ ((((C.n + 1 : Nat) : Int) * C.linLo * L : Int) : ℝ) := by
          exact_mod_cast h2
        have hdiv := div_le_div_of_nonneg_right hc (pow_pos S_pos 2).le
        unfold val
        push_cast at hdiv ⊢
        have hS : (S : ℝ) ≠ 0 := S_pos.ne'
        have hl : ((C.n : ℝ) * (powerHi : ℝ) * (S : ℝ)) / (S : ℝ) ^ 2 =
            (C.n : ℝ) * ((powerHi : ℝ) / (S : ℝ)) := by field_simp [hS]
        have hr : (((C.n : ℝ) + 1) * (C.linLo : ℝ) * (L : ℝ)) / (S : ℝ) ^ 2 =
            ((C.n : ℝ) + 1) * ((C.linLo : ℝ) / (S : ℝ)) * ((L : ℝ) / (S : ℝ)) := by field_simp [hS]
        linarith
      refine le_trans ?_ (hpm.2.1 h2R)
      rw [val_sub]
      have ha1 : val (mulLo C.linLo (powLo L (C.n + 1))) ≤ val C.linLo * (val L) ^ (C.n + 1) :=
        le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left (val_powLo_le hL_pos.le _) hlin_pos.le)
      have ha2 : val powerHi * (val L) ^ C.n ≤ val (mulHi powerHi (powHi L C.n)) :=
        le_trans (mul_le_mul_of_nonneg_left (le_val_powHi hL_pos.le _) hpwr_pos.le) (le_val_mulHi _ _)
      linarith
    · have hden_pos : (0 : Int) < ((C.n + 1 : Nat) : Int) * C.linLo :=
        Int.mul_pos (by exact_mod_cast Nat.succ_pos C.n) hC.hlinLo_pos
      have huLo_nn : (0 : Int) ≤ uStarLo :=
        Int.ediv_nonneg (Int.mul_nonneg (Int.mul_nonneg (by exact_mod_cast Nat.zero_le C.n) hpwr_int_pos.le) S_pos_int.le) hden_pos.le
      have huLo_le : val uStarLo ≤ (C.n : ℝ) * val powerHi / (((C.n : ℝ) + 1) * val C.linLo) := by
        dsimp [uStarLo]
        have hf := fdiv_le_div (a := (C.n : Int) * powerHi * S) hden_pos
        have hf' := div_le_div_of_nonneg_right hf S_pos.le
        unfold val at hf' ⊢
        push_cast at hf' ⊢
        have hS : (S : ℝ) ≠ 0 := S_pos.ne'
        have hlin0 : (C.linLo : ℝ) ≠ 0 := by exact_mod_cast hC.hlinLo_pos.ne'
        have hn0 : ((C.n : ℝ) + 1) ≠ 0 := by positivity
        have heq : ((C.n : ℝ) * (powerHi : ℝ) * (S : ℝ) / (((C.n : ℝ) + 1) * (C.linLo : ℝ))) / (S : ℝ) =
            (C.n : ℝ) * ((powerHi : ℝ) / (S : ℝ)) / (((C.n : ℝ) + 1) * ((C.linLo : ℝ) / (S : ℝ))) := by
          field_simp [hS, hlin0, hn0]
        linarith
      have huHi_ge : (C.n : ℝ) * val powerHi / (((C.n : ℝ) + 1) * val C.linLo) ≤ val uStarHi := by
        dsimp [uStarHi]
        have hc := div_le_cdiv (a := (C.n : Int) * powerHi * S) hden_pos
        have hc' := div_le_div_of_nonneg_right hc S_pos.le
        unfold val at hc' ⊢
        push_cast at hc' ⊢
        have hS : (S : ℝ) ≠ 0 := S_pos.ne'
        have hlin0 : (C.linLo : ℝ) ≠ 0 := by exact_mod_cast hC.hlinLo_pos.ne'
        have hn0 : ((C.n : ℝ) + 1) ≠ 0 := by positivity
        have heq : ((C.n : ℝ) * (powerHi : ℝ) * (S : ℝ) / (((C.n : ℝ) + 1) * (C.linLo : ℝ))) / (S : ℝ) =
            (C.n : ℝ) * ((powerHi : ℝ) / (S : ℝ)) / (((C.n : ℝ) + 1) * ((C.linLo : ℝ) / (S : ℝ))) := by
          field_simp [hS, hlin0, hn0]
        linarith
      have huHi_nn : (0 : Int) ≤ uStarHi := by
        have hle := le_trans (val_nonneg huLo_nn) (le_trans huLo_le huHi_ge)
        unfold val at hle
        have hnn : (0 : ℝ) ≤ (uStarHi : ℝ) := by
          rcases div_nonneg_iff.mp hle with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · linarith [S_pos]
        exact_mod_cast hnn
      refine le_trans ?_ (hpm.2.2 (val uStarLo) (val uStarHi) (val_nonneg huLo_nn) huLo_le huHi_ge)
      rw [val_sub]
      have ha1 : val (mulLo C.linLo (powLo uStarLo (C.n + 1))) ≤ val C.linLo * (val uStarLo) ^ (C.n + 1) :=
        le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left (val_powLo_le huLo_nn _) hlin_pos.le)
      have ha2 : val powerHi * (val uStarHi) ^ C.n ≤ val (mulHi powerHi (powHi uStarHi C.n)) :=
        le_trans (mul_le_mul_of_nonneg_left (le_val_powHi huHi_nn _) hpwr_pos.le) (le_val_mulHi _ _)
      linarith
  -- 2. Volume term: val (mulLo vol C.invTLo) ≤ val vol * (TConst C.n)⁻¹
  have hvol_le : val (mulLo vol C.invTLo) ≤ val vol * (TConst C.n)⁻¹ :=
    le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left hC.hinvTLo (val_pos hvol).le)
  -- 3. Iso term: val (mulLo iso (S - inv2L2Hi)) ≤ val iso * (1 - (aConst C.n * u)^(-2))
  have hL2_pos : (0 : Int) < mulLo L L := by
    unfold mulLo fdiv
    have hge : S * S ≤ L * L := Int.mul_le_mul hL1 hL1 S_pos_int.le hL_pos.le
    have hdiv : S ≤ (L * L) / S := (Int.le_ediv_iff_mul_le S_pos_int).mpr hge
    exact lt_of_lt_of_le S_pos_int hdiv
  have hL2_le : val (mulLo L L) ≤ u ^ 2 := by
    have h1 : val (mulLo L L) ≤ (val L) ^ 2 := by rw [sq]; exact val_mulLo_le L L
    exact le_trans h1 (pow_le_pow_left₀ hL0 hLu 2)
  have hinv2L2_ge : (aConst C.n * u) ^ (-2 : ℤ) ≤ val (cdiv (((C.n + 1 : Nat) : Int) * S * S) (2 * mulLo L L)) := by
    have ha2 : (aConst C.n) ^ 2 = 2 / ((C.n : ℝ) + 1) := by unfold aConst; exact Real.sq_sqrt (by positivity)
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, mul_pow, ha2]
    have hrew : (2 / ((C.n : ℝ) + 1) * u ^ 2)⁻¹ = ((C.n : ℝ) + 1) / (2 * u ^ 2) := by
      field_simp [hu_pos.ne']
    rw [hrew]
    have hden2 : (0 : Int) < 2 * mulLo L L := by omega
    have hc := div_le_cdiv (a := ((C.n + 1 : Nat) : Int) * S * S) hden2
    have hc' := div_le_div_of_nonneg_right hc S_pos.le
    unfold val at hc' hL2_le ⊢
    push_cast at hc' ⊢
    have hS : (S : ℝ) ≠ 0 := S_pos.ne'
    have hL2R : (0 : ℝ) < (mulLo L L : ℝ) := by exact_mod_cast hL2_pos
    have hstep1 : ((C.n : ℝ) + 1) / (2 * u ^ 2) ≤ ((C.n : ℝ) + 1) / (2 * ((mulLo L L : ℝ) / (S : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) (div_pos hL2R S_pos)) (by linarith)
    have hstep2 : ((C.n : ℝ) + 1) / (2 * ((mulLo L L : ℝ) / (S : ℝ))) =
        (((C.n : ℝ) + 1) * (S : ℝ) * (S : ℝ) / (2 * (mulLo L L : ℝ))) / (S : ℝ) := by
      field_simp [hS, hL2R.ne']
    linarith
  have hiso_le : val (mulLo iso (S - cdiv (((C.n + 1 : Nat) : Int) * S * S) (2 * mulLo L L))) ≤
      val iso * (1 - (aConst C.n * u) ^ (-2 : ℤ)) := by
    refine le_trans (val_mulLo_le _ _) ?_
    rw [val_sub, val_S]
    exact mul_le_mul_of_nonneg_left (by linarith) (val_pos hiso).le
  -- Combine all 3 parts!
  unfold p0LowerInt
  rw [val_add, val_add]
  have hsplit : (aConst C.n * u) ^ C.n * (aConst C.n * u - AConst C.n) +
      val vol * ((TConst C.n)⁻¹ - (aConst C.n * u) ^ C.n) =
      ((aConst C.n * u) ^ C.n * (aConst C.n * u - AConst C.n) -
        val vol * (aConst C.n * u) ^ C.n) + val vol * (TConst C.n)⁻¹ := by ring
  linarith

/-! ## Single-Threshold Cover (`7 ≤ n ≤ 10`) -/

structure SingleParams where
  C : DimConsts
  tPct : Nat
  zS : Int
  bndHi : Int
  iso : Int
  vol : Int
  pdf : Int

structure SingleIv where
  L : Int
  R : Int
  swL : Int
  swR : Int

def checkSingleIv (P : SingleParams) (iv : SingleIv) : Bool :=
  let dL := dtValLo P.C.n P.tPct P.C.cLo iv.L iv.swL
  let dR := dtValLo P.C.n P.tPct P.C.cLo iv.R iv.swR
  let pdfLo := mulLo P.pdf (minI dL dR) - mulHi P.pdf P.bndHi
  decide (0 < P.iso) && decide (0 < P.vol) && decide (0 < P.pdf) &&
  decide (S ≤ iv.L) && decide (iv.L ≤ iv.R) &&
  checkDtWitness P.C.n P.tPct iv.L iv.swL &&
  checkDtWitness P.C.n P.tPct iv.R iv.swR &&
  decide (0 < p0LowerInt P.C P.iso P.vol iv.L iv.R + pdfLo)

theorem checkSingleCover_sound {P : SingleParams} (hC : DimConstsValid P.C)
    (ht0 : 0 < P.tPct)
    {ivs : List SingleIv}
    (hchain : checkChain (·.L) (·.R) S P.C.DHi ivs = true)
    (hall : ivs.all (checkSingleIv P) = true) :
    ∀ u : ℝ, 1 ≤ u → u ≤ HConst P.C.n / Real.sqrt 3 →
      let x := aConst P.C.n * u
      0 < x ^ P.C.n * (x - AConst P.C.n) + val P.vol * ((TConst P.C.n)⁻¹ - x ^ P.C.n) +
          val P.iso * (1 - x ^ (-2 : ℤ)) +
          val P.pdf * (ParallelSections.DtFn P.C.n ((P.tPct : ℝ) / 100) u - val P.bndHi) := by
  intro u hu1 huD
  obtain ⟨iv, hiv_mem, hLu, huR⟩ := checkChain_covers SingleIv.L SingleIv.R hchain
    (by rw [val_S]; exact hu1) (le_trans huD hC.hDHi)
  have hc := List.all_eq_true.mp hall iv hiv_mem
  simp only [checkSingleIv, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨hiso, hvol⟩, hpdf⟩, hL1⟩, hLR⟩, hswL⟩, hswR⟩, hpos⟩
  have hp0 := p0LowerInt_sound hC hiso hvol hL1 hLR hLu huR
  have hL0 : 0 ≤ iv.L := le_trans S_pos_int.le hL1
  have hR0 : 0 ≤ iv.R := le_trans hL0 hLR
  have hdL := val_dtValLo_le hC.hn3 hC.hcLo_pos.le hC.hcLo hL0 hswL
  have hdR := val_dtValLo_le hC.hn3 hC.hcLo_pos.le hC.hcLo hR0 hswR
  have hDt_min := DtFn_min_on_Icc hC.hn3 (t := (P.tPct : ℝ) / 100) (by positivity)
    (val_nonneg hL0) hLu huR
  have hmin_le : val (minI (dtValLo P.C.n P.tPct P.C.cLo iv.L iv.swL)
      (dtValLo P.C.n P.tPct P.C.cLo iv.R iv.swR)) ≤
      ParallelSections.DtFn P.C.n ((P.tPct : ℝ) / 100) u := by
    rw [val_minI]
    exact le_trans (min_le_min hdL hdR) hDt_min
  have hpdf_le : val (mulLo P.pdf (minI (dtValLo P.C.n P.tPct P.C.cLo iv.L iv.swL)
      (dtValLo P.C.n P.tPct P.C.cLo iv.R iv.swR)) - mulHi P.pdf P.bndHi) ≤
      val P.pdf * (ParallelSections.DtFn P.C.n ((P.tPct : ℝ) / 100) u - val P.bndHi) := by
    rw [val_sub, mul_sub]
    have h1 : val (mulLo P.pdf _) ≤ val P.pdf * ParallelSections.DtFn P.C.n ((P.tPct : ℝ) / 100) u :=
      le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left hmin_le (val_pos hpdf).le)
    have h2 : val P.pdf * val P.bndHi ≤ val (mulHi P.pdf P.bndHi) := le_val_mulHi _ _
    linarith
  have htot_pos : (0 : ℝ) < val (p0LowerInt P.C P.iso P.vol iv.L iv.R +
      (mulLo P.pdf (minI (dtValLo P.C.n P.tPct P.C.cLo iv.L iv.swL)
        (dtValLo P.C.n P.tPct P.C.cLo iv.R iv.swR)) - mulHi P.pdf P.bndHi)) := val_pos hpos
  rw [val_add] at htot_pos
  linarith

/-! ## Multi-Threshold Cover (`3 ≤ n ≤ 6`) -/

structure MultiParams where
  C : DimConsts
  iso : Int
  vol : Int
  coeff : Int
  var : Int
  mInt : Int
  etaInt : Int
  bInt : Int
  sInt : Int
  rInt : Int
  lam4SqHi : Int
  lamDiffHi : Int
  massfactorHi : Int
  etaSqHi : Int
  tr : Int
  tc : Int
  /-- Each entry holds the threshold percent, weight, witness parameter, and upper bound. -/
  thresholds : List (Nat × Int × Int × Int)

structure MultiParamsValid (P : MultiParams) : Prop where
  hC : DimConstsValid P.C
  hiso : 0 < P.iso
  hvol : 0 < P.vol
  hcoeff : 0 < P.coeff
  hvar : 0 < P.var
  hs : 0 < P.sInt
  heta_nn : 0 ≤ P.etaInt
  hm_lo : val P.mInt - val P.etaInt ≤ ParallelSections.cConst P.C.n / aConst P.C.n
  hm_hi : ParallelSections.cConst P.C.n * AConst P.C.n / aConst P.C.n ≤ val P.mInt + val P.etaInt
  hlam4 : (3 / (((P.C.n : ℝ) - 1) * ((P.C.n : ℝ) + 1))) ^ 2 ≤ val P.lam4SqHi
  hlamDiff : (1 / ((P.C.n : ℝ) - 1)) ^ 2 - (3 / (((P.C.n : ℝ) - 1) * ((P.C.n : ℝ) + 1))) ^ 2 ≤ val P.lamDiffHi
  hmass : (AConst P.C.n) ^ P.C.n ≤ val P.massfactorHi
  hetaSq : (val P.etaInt) ^ 2 ≤ val P.etaSqHi
  hthresh : ∀ th ∈ P.thresholds, 0 < th.1 ∧ 0 < th.2.1 ∧
    checkUnivWitness P.C.n th.1 th.2.2.1 th.2.2.2 = true

/-- Pure `Int` upper bound on `EquatorialVar.RFn n (val b) (val s) (val r) u + (val eta)^2` on `[L, R]`. -/
def RUpperInt (P : MultiParams) (L R : Int) : Int :=
  let n := P.C.n
  let wDenHi := mulHi P.C.aNHi (powHi R (n - 1))
  let wDenLo := mulLo P.C.aNLo (powLo L (n - 1))
  let wLo := divLoPos P.C.cLo wDenHi
  let wHi := divHiPos P.C.cHi wDenLo
  let jDenHi := powHi (mulHi P.C.aHi R) (n + 2)
  let jDenLo := powLo (mulLo P.C.aLo L) (n + 2)
  let jLo := divLoPos S jDenHi
  let jHi := divHiPos S jDenLo
  let rawHi := maxI (absI (wLo - P.bInt)) (absI (wHi - P.bInt))
  let errLo := wLo - P.bInt - mulHi P.sInt (jHi - P.rInt)
  let errHi := wHi - P.bInt - mulLo P.sInt (jLo - P.rInt)
  let errAbsHi := maxI (absI errLo) (absI errHi)
  let quadHi := mulHi P.lam4SqHi (mulHi rawHi rawHi) +
                mulHi P.lamDiffHi (mulHi errAbsHi errAbsHi)
  let xNHi := mulHi P.C.aNHi (powHi R n)
  mulHi (mulHi P.massfactorHi xNHi) quadHi + P.etaSqHi

def checkRPosDenoms (P : MultiParams) (L R : Int) : Bool :=
  let n := P.C.n
  decide (0 < mulHi P.C.aNHi (powHi R (n - 1))) &&
  decide (0 < mulLo P.C.aNLo (powLo L (n - 1))) &&
  decide (0 < powHi (mulHi P.C.aHi R) (n + 2)) &&
  decide (0 < powLo (mulLo P.C.aLo L) (n + 2)) &&
  decide (0 ≤ P.lam4SqHi) && decide (0 ≤ P.lamDiffHi) && decide (0 ≤ P.massfactorHi)

theorem RUpperInt_sound {P : MultiParams} (hP : MultiParamsValid P)
    {L R : Int} (hL1 : S ≤ L) (hLR : L ≤ R) (hden : checkRPosDenoms P L R = true)
    {u : ℝ} (hLu : val L ≤ u) (huR : u ≤ val R) :
    EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) u + (val P.etaInt) ^ 2 ≤
      val (RUpperInt P L R) := by
  simp only [checkRPosDenoms, Bool.and_eq_true, decide_eq_true_eq] at hden
  rcases hden with ⟨⟨⟨⟨⟨⟨hwDenHi_pos, hwDenLo_pos⟩, hjDenHi_pos⟩, hjDenLo_pos⟩, hlam4_nn⟩, hlamD_nn⟩, hmass_nn⟩
  set n := P.C.n
  have hL_pos : 0 < L := lt_of_lt_of_le S_pos_int hL1
  have hR_pos : 0 < R := lt_of_lt_of_le hL_pos hLR
  have hL0 : 0 < val L := val_pos hL_pos
  have hu_pos : 0 < u := lt_of_lt_of_le hL0 hLu
  have ha_pos : 0 < aConst n := lt_of_lt_of_le (val_pos hP.hC.haLo_pos) hP.hC.haLo
  have hc_pos : 0 < ParallelSections.cConst n := lt_of_lt_of_le (val_pos hP.hC.hcLo_pos) hP.hC.hcLo
  have hax_pos : 0 < aConst n * u := mul_pos ha_pos hu_pos
  -- Bound w = c * u * (a * u)^(-n) = c / (a^n * u^(n-1))
  set w := ParallelSections.cConst n * u * (aConst n * u) ^ (-(n : ℝ))
  have hw_eq : w = ParallelSections.cConst n / ((aConst n) ^ n * u ^ (n - 1)) := by
    dsimp [w]
    rw [Real.rpow_neg hax_pos.le, Real.rpow_natCast, mul_pow]
    have hu_pow : u ^ n = u ^ (n - 1) * u := by
      conv_lhs => rw [show n = (n - 1) + 1 by have := hP.hC.hn3; omega, pow_succ]
    rw [hu_pow]
    field_simp [ha_pos.ne', hu_pos.ne']
  have hw_lo : val (divLoPos P.C.cLo (mulHi P.C.aNHi (powHi R (n - 1)))) ≤ w := by
    rw [hw_eq]
    refine le_trans (val_divLoPos_le hwDenHi_pos) ?_
    have hden_le : (aConst n) ^ n * u ^ (n - 1) ≤ val (mulHi P.C.aNHi (powHi R (n - 1))) := by
      refine le_trans (mul_le_mul hP.hC.haNHi (le_trans (pow_le_pow_left₀ hu_pos.le huR _)
        (le_val_powHi hR_pos.le _)) (pow_nonneg hu_pos.le _) (le_trans (pow_nonneg ha_pos.le _) hP.hC.haNHi))
        (le_val_mulHi _ _)
    exact div_le_div₀ hc_pos.le hP.hC.hcLo (mul_pos (pow_pos ha_pos n) (pow_pos hu_pos _)) hden_le
  have hw_hi : w ≤ val (divHiPos P.C.cHi (mulLo P.C.aNLo (powLo L (n - 1)))) := by
    rw [hw_eq]
    refine le_trans ?_ (le_val_divHiPos hwDenLo_pos)
    have hden_ge : val (mulLo P.C.aNLo (powLo L (n - 1))) ≤ (aConst n) ^ n * u ^ (n - 1) :=
      le_trans (val_mulLo_le _ _) (mul_le_mul hP.hC.haNLo
        (le_trans (val_powLo_le hL_pos.le _) (pow_le_pow_left₀ hL0.le hLu _))
        (val_nonneg (powLo_nonneg hL_pos.le _)) (pow_nonneg ha_pos.le _))
    exact div_le_div₀ (le_trans hc_pos.le hP.hC.hcHi) hP.hC.hcHi (val_pos hwDenLo_pos) hden_ge
  -- Bound j = (a * u)^(-(n+2)) = 1 / (a * u)^(n+2)
  set j := (aConst n * u) ^ (-((n : ℝ) + 2))
  have hj_eq : j = 1 / (aConst n * u) ^ (n + 2) := by
    dsimp [j]
    rw [show -((n : ℝ) + 2) = -(((n + 2 : Nat) : ℝ)) by push_cast; ring,
      Real.rpow_neg hax_pos.le, Real.rpow_natCast, one_div]
  have hj_lo : val (divLoPos S (powHi (mulHi P.C.aHi R) (n + 2))) ≤ j := by
    rw [hj_eq]
    refine le_trans (val_divLoPos_le hjDenHi_pos) ?_
    rw [val_S]
    have hden_le : (aConst n * u) ^ (n + 2) ≤ val (powHi (mulHi P.C.aHi R) (n + 2)) := by
      have hau_le : aConst n * u ≤ val (mulHi P.C.aHi R) :=
        le_trans (mul_le_mul hP.hC.haHi huR hu_pos.le (le_trans ha_pos.le hP.hC.haHi)) (le_val_mulHi _ _)
      have hmul_nn : (0 : Int) ≤ mulHi P.C.aHi R := by
        have hpos : 0 < val (mulHi P.C.aHi R) := lt_of_lt_of_le hax_pos hau_le
        unfold val at hpos
        exact_mod_cast ((div_pos_iff_of_pos_right S_pos).mp hpos).le
      exact le_trans (pow_le_pow_left₀ hax_pos.le hau_le _) (le_val_powHi hmul_nn _)
    exact div_le_div₀ (by norm_num) le_rfl (pow_pos hax_pos _) hden_le
  have hj_hi : j ≤ val (divHiPos S (powLo (mulLo P.C.aLo L) (n + 2))) := by
    rw [hj_eq]
    refine le_trans ?_ (le_val_divHiPos hjDenLo_pos)
    rw [val_S]
    have hden_ge : val (powLo (mulLo P.C.aLo L) (n + 2)) ≤ (aConst n * u) ^ (n + 2) := by
      have hmul_nn : (0 : Int) ≤ mulLo P.C.aLo L :=
        Int.ediv_nonneg (Int.mul_nonneg hP.hC.haLo_pos.le hL_pos.le) S_pos_int.le
      have hau_ge : val (mulLo P.C.aLo L) ≤ aConst n * u :=
        le_trans (val_mulLo_le _ _) (mul_le_mul hP.hC.haLo hLu hL0.le ha_pos.le)
      exact le_trans (val_powLo_le hmul_nn _) (pow_le_pow_left₀ (val_nonneg hmul_nn) hau_ge _)
    exact div_le_div₀ (by norm_num) le_rfl (val_pos hjDenLo_pos) hden_ge
  -- Bound |w - b| ≤ val rawHi and |w - b - s*(j - r)| ≤ val errAbsHi
  set wLo := divLoPos P.C.cLo (mulHi P.C.aNHi (powHi R (n - 1)))
  set wHi := divHiPos P.C.cHi (mulLo P.C.aNLo (powLo L (n - 1)))
  set jLo := divLoPos S (powHi (mulHi P.C.aHi R) (n + 2))
  set jHi := divHiPos S (powLo (mulLo P.C.aLo L) (n + 2))
  set rawHi := maxI (absI (wLo - P.bInt)) (absI (wHi - P.bInt))
  have hraw_le : |w - val P.bInt| ≤ val rawHi := by
    dsimp [rawHi]; rw [val_maxI, val_absI, val_absI, val_sub, val_sub]
    rw [abs_le]
    constructor
    · have := neg_abs_le (val wLo - val P.bInt)
      have := le_max_left |val wLo - val P.bInt| |val wHi - val P.bInt|
      linarith
    · have := le_abs_self (val wHi - val P.bInt)
      have := le_max_right |val wLo - val P.bInt| |val wHi - val P.bInt|
      linarith
  set errLo := wLo - P.bInt - mulHi P.sInt (jHi - P.rInt)
  set errHi := wHi - P.bInt - mulLo P.sInt (jLo - P.rInt)
  set errAbsHi := maxI (absI errLo) (absI errHi)
  have herr_lo : val errLo ≤ w - val P.bInt - val P.sInt * (j - val P.rInt) := by
    dsimp [errLo]; rw [val_sub, val_sub]
    have hm : val P.sInt * (j - val P.rInt) ≤ val (mulHi P.sInt (jHi - P.rInt)) := by
      have hsub : j - val P.rInt ≤ val (jHi - P.rInt) := by rw [val_sub]; linarith
      exact le_trans (mul_le_mul_of_nonneg_left hsub (val_pos hP.hs).le) (le_val_mulHi _ _)
    linarith
  have herr_hi : w - val P.bInt - val P.sInt * (j - val P.rInt) ≤ val errHi := by
    dsimp [errHi]; rw [val_sub, val_sub]
    have hm : val (mulLo P.sInt (jLo - P.rInt)) ≤ val P.sInt * (j - val P.rInt) := by
      refine le_trans (val_mulLo_le _ _) ?_
      rw [val_sub]; exact mul_le_mul_of_nonneg_left (by linarith) (val_pos hP.hs).le
    linarith
  have herr_le : |w - val P.bInt - val P.sInt * (j - val P.rInt)| ≤ val errAbsHi := by
    dsimp [errAbsHi]; rw [val_maxI, val_absI, val_absI]
    rw [abs_le]
    constructor
    · have := neg_abs_le (val errLo); have := le_max_left |val errLo| |val errHi|; linarith
    · have := le_abs_self (val errHi); have := le_max_right |val errLo| |val errHi|; linarith
  -- Bound RFn + eta^2
  unfold EquatorialVar.RFn RUpperInt
  dsimp only
  rw [val_add]
  refine add_le_add ?_ hP.hetaSq
  have hraw2 : (w - val P.bInt) ^ 2 ≤ val (mulHi rawHi rawHi) := by
    have h1 : (w - val P.bInt) ^ 2 ≤ (val rawHi) ^ 2 := by
      rw [← sq_abs (w - val P.bInt)]; exact pow_le_pow_left₀ (abs_nonneg _) hraw_le 2
    exact le_trans h1 (by rw [sq]; exact le_val_mulHi _ _)
  have herr2 : (w - val P.bInt - val P.sInt * (j - val P.rInt)) ^ 2 ≤ val (mulHi errAbsHi errAbsHi) := by
    have h1 : (w - val P.bInt - val P.sInt * (j - val P.rInt)) ^ 2 ≤ (val errAbsHi) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) herr_le 2
    exact le_trans h1 (by rw [sq]; exact le_val_mulHi _ _)
  have hlamD_nnR : 0 ≤ (1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP.hC.hn3
    have hpos1 : 0 < (n : ℝ) - 1 := by linarith
    have hpos2 : 0 < (n : ℝ) + 1 := by linarith
    have h1 : 3 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) - 1) := by
      rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos1]
      nlinarith
    have h2 : (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 ≤ (1 / ((n : ℝ) - 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hquad_le : (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 * (w - val P.bInt) ^ 2 +
      ((1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2) *
        (w - val P.bInt - val P.sInt * (j - val P.rInt)) ^ 2 ≤
      val (mulHi P.lam4SqHi (mulHi rawHi rawHi) + mulHi P.lamDiffHi (mulHi errAbsHi errAbsHi)) := by
    rw [val_add]
    have h1 := le_trans (mul_le_mul hP.hlam4 hraw2 (sq_nonneg _) (val_nonneg hlam4_nn)) (le_val_mulHi _ _)
    have h2 := le_trans (mul_le_mul hP.hlamDiff herr2 (sq_nonneg _) (val_nonneg hlamD_nn)) (le_val_mulHi _ _)
    linarith
  have hxN_le : (aConst n * u) ^ n ≤ val (mulHi P.C.aNHi (powHi R n)) := by
    rw [mul_pow]
    exact le_trans (mul_le_mul hP.hC.haNHi (le_trans (pow_le_pow_left₀ hu_pos.le huR _)
      (le_val_powHi hR_pos.le _)) (pow_nonneg hu_pos.le _) (le_trans (pow_nonneg ha_pos.le _) hP.hC.haNHi))
      (le_val_mulHi _ _)
  have hpre_le : (AConst n) ^ n * (aConst n * u) ^ n ≤
      val (mulHi P.massfactorHi (mulHi P.C.aNHi (powHi R n))) :=
    le_trans (mul_le_mul hP.hmass hxN_le (pow_nonneg hax_pos.le _) (val_nonneg hmass_nn)) (le_val_mulHi _ _)
  have hquad_nn : 0 ≤ (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2 * (w - val P.bInt) ^ 2 +
      ((1 / ((n : ℝ) - 1)) ^ 2 - (3 / (((n : ℝ) - 1) * ((n : ℝ) + 1))) ^ 2) *
        (w - val P.bInt - val P.sInt * (j - val P.rInt)) ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hlamD_nnR (sq_nonneg _))
  have hpre_nn : 0 ≤ val (mulHi P.massfactorHi (mulHi P.C.aNHi (powHi R n))) :=
    le_trans (mul_nonneg (pow_nonneg (le_trans (val_pos hP.hC.hALo_pos).le hP.hC.hALo) _) (pow_nonneg hax_pos.le _)) hpre_le
  exact le_trans (mul_le_mul hpre_le hquad_le hquad_nn hpre_nn) (le_val_mulHi _ _)

/-- Radial interval record `(L, R, sws)` for `3 ≤ n ≤ 6`. `dtSumCheck` pairs `sws` sequentially
with the threshold list (padding missing entries with `(0, 0)` and ignoring trailing entries), and
`checkDtWitness`/`dtValLo` ignore the square-root witnesses for odd `n` (so the supplied
certificates pass one `(swL, swR)` pair per threshold for even `n` and `[]` for odd `n`). -/
structure RadIv where
  L : Int
  R : Int
  sws : List (Int × Int)

def dtSumCheck (n : Nat) (cLo L R : Int) :
    List (Nat × Int × Int × Int) → List (Int × Int) → Bool × Int
  | [], _ => (true, 0)
  | (tPct, w, _, _) :: ths, sws =>
    let (swL, swR, swRest) := match sws with
      | (a, b) :: rest => (a, b, rest)
      | [] => (0, 0, [])
    let ok1 := checkDtWitness n tPct L swL && checkDtWitness n tPct R swR
    let dL := dtValLo n tPct cLo L swL
    let dR := dtValLo n tPct cLo R swR
    let (okRest, acc) := dtSumCheck n cLo L R ths swRest
    (ok1 && okRest, mulLo w (minI dL dR) + acc)

def checkRadIv (P : MultiParams) (iv : RadIv) : Bool :=
  let (dtOk, dtSum) := dtSumCheck P.C.n P.C.cLo iv.L iv.R P.thresholds iv.sws
  let centralPen := mulHi P.coeff (mulHi P.C.cHi iv.R)
  let varPen := mulHi P.var (RUpperInt P iv.L iv.R)
  decide (S ≤ iv.L) && decide (iv.L ≤ iv.R) &&
  checkRPosDenoms P iv.L iv.R &&
  dtOk &&
  decide (P.tr < p0LowerInt P.C P.iso P.vol iv.L iv.R - centralPen - varPen + dtSum)

theorem dtSumCheck_sound {n : Nat} (hn : 3 ≤ n) {cLo L R : Int}
    (hc0 : 0 ≤ cLo) (hc : val cLo ≤ ParallelSections.cConst n)
    (hL0 : 0 ≤ L) (hLR : L ≤ R) {u : ℝ} (hLu : val L ≤ u) (huR : u ≤ val R) :
    ∀ (ths : List (Nat × Int × Int × Int)) (sws : List (Int × Int)),
      (∀ th ∈ ths, 0 < th.1 ∧ 0 < th.2.1) →
      (dtSumCheck n cLo L R ths sws).1 = true →
      val (dtSumCheck n cLo L R ths sws).2 ≤
        (ths.map fun th => val th.2.1 * ParallelSections.DtFn n ((th.1 : ℝ) / 100) u).sum := by
  intro ths
  induction ths with
  | nil =>
    intro sws _ _
    simp [dtSumCheck, val_zero]
  | cons th ths ih =>
    intro sws hths hok
    rcases th with ⟨tPct, w, uz, ub⟩
    have h1 := hths (tPct, w, uz, ub) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ ths, 0 < x.1 ∧ 0 < x.2.1 := fun x hx => hths x (List.mem_cons_of_mem _ hx)
    cases sws with
    | nil =>
      simp only [dtSumCheck, Bool.and_eq_true] at hok ⊢
      have hih := ih [] hrest hok.2
      rw [List.map_cons, List.sum_cons, val_add]
      have hdL := val_dtValLo_le hn hc0 hc hL0 hok.1.1
      have hdR := val_dtValLo_le hn hc0 hc (le_trans hL0 hLR) hok.1.2
      have hDt := DtFn_min_on_Icc hn (t := (tPct : ℝ) / 100) (by have := h1.1; positivity) (val_nonneg hL0) hLu huR
      have hmin : val (minI (dtValLo n tPct cLo L 0) (dtValLo n tPct cLo R 0)) ≤
          ParallelSections.DtFn n ((tPct : ℝ) / 100) u := by
        rw [val_minI]; exact le_trans (min_le_min hdL hdR) hDt
      have hw : val (mulLo w _) ≤ val w * ParallelSections.DtFn n ((tPct : ℝ) / 100) u :=
        le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left hmin (val_pos h1.2).le)
      linarith
    | cons sw swRest =>
      rcases sw with ⟨swL, swR⟩
      simp only [dtSumCheck, Bool.and_eq_true] at hok ⊢
      have hih := ih swRest hrest hok.2
      rw [List.map_cons, List.sum_cons, val_add]
      have hdL := val_dtValLo_le hn hc0 hc hL0 hok.1.1
      have hdR := val_dtValLo_le hn hc0 hc (le_trans hL0 hLR) hok.1.2
      have hDt := DtFn_min_on_Icc hn (t := (tPct : ℝ) / 100) (by have := h1.1; positivity) (val_nonneg hL0) hLu huR
      have hmin : val (minI (dtValLo n tPct cLo L swL) (dtValLo n tPct cLo R swR)) ≤
          ParallelSections.DtFn n ((tPct : ℝ) / 100) u := by
        rw [val_minI]; exact le_trans (min_le_min hdL hdR) hDt
      have hw : val (mulLo w _) ≤ val w * ParallelSections.DtFn n ((tPct : ℝ) / 100) u :=
        le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left hmin (val_pos h1.2).le)
      linarith

theorem checkRadCover_sound {P : MultiParams} (hP : MultiParamsValid P)
    {ivs : List RadIv}
    (hchain : checkChain (·.L) (·.R) S P.C.DHi ivs = true)
    (hall : ivs.all (checkRadIv P) = true) :
    ∀ u : ℝ, 1 ≤ u → u ≤ HConst P.C.n / Real.sqrt 3 →
      let x := aConst P.C.n * u
      val P.tr <
        x ^ P.C.n * (x - AConst P.C.n) + val P.vol * ((TConst P.C.n)⁻¹ - x ^ P.C.n) +
        val P.iso * (1 - x ^ (-2 : ℤ)) -
        val P.coeff * (ParallelSections.cConst P.C.n * u) -
        val P.var * (EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) u + (val P.etaInt) ^ 2) +
        (P.thresholds.map fun th => val th.2.1 * ParallelSections.DtFn P.C.n ((th.1 : ℝ) / 100) u).sum := by
  intro u hu1 huD
  obtain ⟨iv, hiv_mem, hLu, huR⟩ := checkChain_covers RadIv.L RadIv.R hchain
    (by rw [val_S]; exact hu1) (le_trans huD hP.hC.hDHi)
  have hc := List.all_eq_true.mp hall iv hiv_mem
  simp only [checkRadIv, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨hL1, hLR⟩, hden⟩, hdtOk⟩, hlt⟩
  have hp0 := p0LowerInt_sound hP.hC hP.hiso hP.hvol hL1 hLR hLu huR
  have hR := RUpperInt_sound hP hL1 hLR hden hLu huR
  have hL0 : 0 ≤ iv.L := le_trans S_pos_int.le hL1
  have hdt := dtSumCheck_sound hP.hC.hn3 hP.hC.hcLo_pos.le hP.hC.hcLo hL0 hLR hLu huR
    P.thresholds iv.sws (fun th hth => ⟨(hP.hthresh th hth).1, (hP.hthresh th hth).2.1⟩) hdtOk
  have hu_nn : 0 ≤ u := le_trans (by norm_num) hu1
  have hcen : val P.coeff * (ParallelSections.cConst P.C.n * u) ≤
      val (mulHi P.coeff (mulHi P.C.cHi iv.R)) := by
    have hcu : ParallelSections.cConst P.C.n * u ≤ val (mulHi P.C.cHi iv.R) :=
      le_trans (mul_le_mul hP.hC.hcHi huR hu_nn (le_trans (le_trans (val_pos hP.hC.hcLo_pos).le hP.hC.hcLo) hP.hC.hcHi))
        (le_val_mulHi _ _)
    exact le_trans (mul_le_mul_of_nonneg_left hcu (val_pos hP.hcoeff).le) (le_val_mulHi _ _)
  have hvar : val P.var * (EquatorialVar.RFn P.C.n (val P.bInt) (val P.sInt) (val P.rInt) u + (val P.etaInt) ^ 2) ≤
      val (mulHi P.var (RUpperInt P iv.L iv.R)) :=
    le_trans (mul_le_mul_of_nonneg_left hR (val_pos hP.hvar).le) (le_val_mulHi _ _)
  have hltR := val_lt hlt
  rw [val_add, val_sub, val_sub] at hltR
  linarith

/-- Central interval certificate for `3 ≤ n ≤ 6`. `wits` has `(kind, zS, capHi)` per threshold:
`kind = 0`: `f_v(t) ≤ C(v) ≤ R`; `kind = 1`: universal witness; `kind = 2`: plateau witness `zS`. -/
structure CenIv where
  L : Int
  R : Int
  wits : List (Nat × Int × Int)

def cenChargeCheck (n : Nat) (R : Int) :
    List (Nat × Int × Int × Int) → List (Nat × Int × Int) → Bool × Int
  | [], [] => (true, 0)
  | (tPct, w, _, ub) :: ths, (kind, zS, capHi) :: ws =>
    let ok1 :=
      if kind == 0 then decide (R ≤ capHi)
      else if kind == 1 then decide (ub ≤ capHi)
      else checkPlateauWitness n tPct R zS capHi
    let (okRest, acc) := cenChargeCheck n R ths ws
    (ok1 && okRest, mulHi w capHi + acc)
  | _, _ => (false, 0)

def checkCenIv (P : MultiParams) (iv : CenIv) : Bool :=
  let (okW, chargeHi) := cenChargeCheck P.C.n iv.R P.thresholds iv.wits
  let dist := maxI (maxI (iv.L - P.mInt) (P.mInt - iv.R)) 0
  let dist2Lo := mulLo dist dist
  let lower := mulLo P.coeff iv.L + mulLo P.var dist2Lo - chargeHi
  decide (0 < iv.L) && decide (iv.L ≤ iv.R) &&
  okW &&
  decide (P.tc < lower)

theorem cenChargeCheck_sound {n : Nat} (hn : 3 ≤ n)
    {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {R : Int} (hC : ParallelSections.centralVal K v ≤ val R) :
    ∀ (ths : List (Nat × Int × Int × Int)) (ws : List (Nat × Int × Int)),
      (∀ th ∈ ths, 0 < th.1 ∧ 0 < th.2.1 ∧ checkUnivWitness n th.1 th.2.2.1 th.2.2.2 = true) →
      (cenChargeCheck n R ths ws).1 = true →
      (ths.map fun th => val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100)).sum ≤
        val (cenChargeCheck n R ths ws).2 := by
  intro ths
  induction ths with
  | nil =>
    intro ws _ hok
    cases ws with
    | nil => simp [cenChargeCheck, val_zero]
    | cons _ _ => simp [cenChargeCheck] at hok
  | cons th ths ih =>
    intro ws hths hok
    rcases th with ⟨tPct, w, uz, ub⟩
    cases ws with
    | nil => simp [cenChargeCheck] at hok
    | cons wit ws =>
      rcases wit with ⟨kind, zS, capHi⟩
      have h1 := hths (tPct, w, uz, ub) (List.mem_cons_self ..)
      have hrest : ∀ x ∈ ths, 0 < x.1 ∧ 0 < x.2.1 ∧ checkUnivWitness n x.1 x.2.2.1 x.2.2.2 = true :=
        fun x hx => hths x (List.mem_cons_of_mem _ hx)
      simp only [cenChargeCheck, Bool.and_eq_true] at hok ⊢
      have hih := ih ws hrest hok.2
      rw [List.map_cons, List.sum_cons, val_add]
      have hsec : ParallelSections.sectionDensity K v ((tPct : ℝ) / 100) ≤ val capHi := by
        have hok1 := hok.1
        by_cases hk0 : (kind == 0) = true
        · rw [if_pos hk0] at hok1
          simp only [decide_eq_true_eq] at hok1
          exact le_trans (ParallelSections.sectionDensity_le_central hn hK v (by positivity))
            (le_trans hC (val_mono hok1))
        · rw [if_neg hk0] at hok1
          by_cases hk1 : (kind == 1) = true
          · rw [if_pos hk1] at hok1
            simp only [decide_eq_true_eq] at hok1
            exact le_trans (checkUnivWitness_sound hn h1.2.2 hK v) (val_mono hok1)
          · rw [if_neg hk1] at hok1
            exact checkPlateauWitness_sound hn hok1 hK v hC
      have hw : val w * ParallelSections.sectionDensity K v ((tPct : ℝ) / 100) ≤ val (mulHi w capHi) :=
        le_trans (mul_le_mul_of_nonneg_left hsec (val_pos h1.2.1).le) (le_val_mulHi _ _)
      linarith

theorem checkCenCover_sound {P : MultiParams} (hP : MultiParamsValid P)
    {ivs : List CenIv}
    (hchain : checkChain (·.L) (·.R) P.C.DLo ((P.C.n : Int) * S) ivs = true)
    (hall : ivs.all (checkCenIv P) = true)
    {K : Set (Vec P.C.n)} (hK : IsIsotropicBody K)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin P.C.n)) 1) :
    val P.tc <
      val P.coeff * ParallelSections.centralVal K v +
      val P.var * (ParallelSections.centralVal K v - val P.mInt) ^ 2 -
      (P.thresholds.map fun th => val th.2.1 * ParallelSections.sectionDensity K v ((th.1 : ℝ) / 100)).sum := by
  have hCb := ParallelSections.centralVal_bounds hP.hC.hn3 hK v
  have hlo : val P.C.DLo ≤ ParallelSections.centralVal K v := le_trans hP.hC.hDLo hCb.1
  have hhi : ParallelSections.centralVal K v ≤ val ((P.C.n : Int) * S) := by
    have hvalN : val ((P.C.n : Int) * S) = (P.C.n : ℝ) := by
      unfold val; push_cast; exact mul_div_cancel_right₀ _ S_pos.ne'
    rw [hvalN]; exact hCb.2
  obtain ⟨iv, hiv_mem, hLC, hCR⟩ := checkChain_covers CenIv.L CenIv.R hchain hlo hhi
  have hc := List.all_eq_true.mp hall iv hiv_mem
  simp only [checkCenIv, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hL0, hLR⟩, hokW⟩, hlt⟩
  have hchg := cenChargeCheck_sound hP.hC.hn3 hK v hCR P.thresholds iv.wits hP.hthresh hokW
  set dist := maxI (maxI (iv.L - P.mInt) (P.mInt - iv.R)) 0
  have hdist_nn : 0 ≤ dist := by
    dsimp [dist, maxI]; split_ifs <;> omega
  have hdist_le : val dist ≤ |ParallelSections.centralVal K v - val P.mInt| := by
    dsimp [dist]
    rw [val_maxI, val_maxI, val_sub, val_sub, val_zero]
    refine max_le (max_le ?_ ?_) (abs_nonneg _)
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  have hdist2 : val (mulLo dist dist) ≤ (ParallelSections.centralVal K v - val P.mInt) ^ 2 := by
    rw [← sq_abs (ParallelSections.centralVal K v - val P.mInt)]
    exact le_trans (val_mulLo_le dist dist)
      (by rw [sq]; exact mul_le_mul hdist_le hdist_le (val_nonneg hdist_nn) (abs_nonneg _))
  have h1 : val (mulLo P.coeff iv.L) ≤ val P.coeff * ParallelSections.centralVal K v :=
    le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left hLC (val_pos hP.hcoeff).le)
  have h2 : val (mulLo P.var (mulLo dist dist)) ≤
      val P.var * (ParallelSections.centralVal K v - val P.mInt) ^ 2 :=
    le_trans (val_mulLo_le _ _) (mul_le_mul_of_nonneg_left hdist2 (val_pos hP.hvar).le)
  have hltR := val_lt hlt
  rw [val_sub, val_add] at hltR
  linarith

end PowersSlicing.Cert.IA