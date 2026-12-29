-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
public import PowersSlicing.Brunn.PDEFoundation.FunctionalInequalities.BrunnMinkowski.Core
public import PowersSlicing.Proofs.Potential

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Pointwise

namespace PowersSlicing.Proofs.Scalar

/-! # Scalar Comparison Lemma 2.1 (`lem:scalar`)

Proves both cases of Lemma 2.1 from `PowersSlicing.Brunn` (Prékopa–Leindler & Brunn–Minkowski)
and elementary 1D measure theory / convex-order approximation:
- `lem_2_1_scalar_body_proof`
- `lem_2_1_scalar_density_proof`
-/

/-! ## Section 1: Elementary `innerVec` lemmas and Householder orthogonal rotation -/

private lemma innerVec_comm {n : ℕ} (x y : Vec n) : innerVec x y = innerVec y x := by
  simp only [innerVec, mul_comm]

private lemma innerVec_add_left {n : ℕ} (x y z : Vec n) :
    innerVec (x + y) z = innerVec x z + innerVec y z := by
  simp only [innerVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma innerVec_add_right {n : ℕ} (x y z : Vec n) :
    innerVec x (y + z) = innerVec x y + innerVec x z := by
  rw [innerVec_comm, innerVec_add_left, innerVec_comm y, innerVec_comm z]

private lemma innerVec_sub_left {n : ℕ} (x y z : Vec n) :
    innerVec (x - y) z = innerVec x z - innerVec y z := by
  simp only [innerVec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma innerVec_sub_right {n : ℕ} (x y z : Vec n) :
    innerVec x (y - z) = innerVec x y - innerVec x z := by
  rw [innerVec_comm, innerVec_sub_left, innerVec_comm y, innerVec_comm z]

private lemma innerVec_smul_left {n : ℕ} (c : ℝ) (x y : Vec n) :
    innerVec (c • x) y = c * innerVec x y := by
  simp only [innerVec, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma innerVec_smul_right {n : ℕ} (c : ℝ) (x y : Vec n) :
    innerVec x (c • y) = c * innerVec x y := by
  rw [innerVec_comm, innerVec_smul_left, innerVec_comm]

private lemma innerVec_self_nonneg {n : ℕ} (x : Vec n) : 0 ≤ innerVec x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma innerVec_self_pos_of_ne_zero {n : ℕ} {x : Vec n} (hx : x ≠ 0) :
    0 < innerVec x x := by
  have hne : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma innerVec_single_left {n : ℕ} (i : Fin n) (x : Vec n) :
    innerVec (Pi.single i (1 : ℝ)) x = x i := by
  simp [innerVec, Pi.single_apply]

/-- An involutive orthogonal linear equivalence `O : Vec n ≃ₗ[ℝ] Vec n` mapping `u` to `e_0`. -/
private lemma exists_ortho_equiv {n : ℕ} (hn : 0 < n) (u : UnitSphere n) :
    ∃ O : Vec n ≃ₗ[ℝ] Vec n,
      (∀ x, O (O x) = x) ∧
      (∀ x y, innerVec (O x) (O y) = innerVec x y) ∧
      (∀ x, O x ⟨0, hn⟩ = innerVec u.1 x) ∧
      |(O : Vec n →ₗ[ℝ] Vec n).det| = 1 ∧
      Entropy.Affine.mat O * (Entropy.Affine.mat O).transpose = 1 := by
  set e0 : Vec n := Pi.single ⟨0, hn⟩ (1 : ℝ) with he0
  have he0_norm : innerVec e0 e0 = 1 := by
    rw [he0, innerVec_single_left]; simp
  -- Construct an involutive inner-product-preserving linear equiv sending u.1 to e0
  suffices ∃ O : Vec n ≃ₗ[ℝ] Vec n,
      (∀ x, O (O x) = x) ∧
      (∀ x y, innerVec (O x) (O y) = innerVec x y) ∧
      O u.1 = e0 by
    obtain ⟨O, hinv, horth, hOu⟩ := this
    have hcoord : ∀ x, O x ⟨0, hn⟩ = innerVec u.1 x := fun x => by
      rw [← innerVec_single_left ⟨0, hn⟩ (O x), ← he0, ← hOu, horth]
    have hdet : |(O : Vec n →ₗ[ℝ] Vec n).det| = 1 := by
      have hsq : ((O : Vec n →ₗ[ℝ] Vec n).det) ^ 2 = 1 := by
        rw [sq, ← LinearMap.det_comp]
        have hcomp : (O : Vec n →ₗ[ℝ] Vec n).comp (O : Vec n →ₗ[ℝ] Vec n) = LinearMap.id :=
          LinearMap.ext hinv
        rw [hcomp, LinearMap.det_id]
      exact sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq) |>.elim id (fun h => by linarith [abs_nonneg (O : Vec n →ₗ[ℝ] Vec n).det])
    have hmat : Entropy.Affine.mat O * (Entropy.Affine.mat O).transpose = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      have hcol : ∀ k, O (Pi.single k (1 : ℝ)) = fun l => Entropy.Affine.mat O l k := fun k => by
        funext l
        rw [Entropy.Affine.mat_apply]
        simp [Pi.single_apply]
      have hsymm : ∀ a b, Entropy.Affine.mat O a b = Entropy.Affine.mat O b a := fun a b => by
        have h1 : innerVec (O (Pi.single a 1)) (Pi.single b 1) =
            innerVec (Pi.single a 1) (O (Pi.single b 1)) := by
          have := (horth (O (Pi.single a 1)) (Pi.single b 1)).symm
          rwa [hinv] at this
        rw [innerVec_comm _ (Pi.single b 1), innerVec_single_left, innerVec_single_left,
          hcol a, hcol b] at h1
        exact h1.symm
      have h2 := horth (Pi.single i 1) (Pi.single j 1)
      rw [hcol i, hcol j, innerVec_single_left, Pi.single_apply] at h2
      simp only [innerVec] at h2
      have h3 : (∑ k : Fin n, Entropy.Affine.mat O i k * Entropy.Affine.mat O j k) =
          ∑ k : Fin n, Entropy.Affine.mat O k i * Entropy.Affine.mat O k j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsymm i k, hsymm j k]
      rw [h3, h2]
    exact ⟨O, hinv, horth, hcoord, hdet, hmat⟩
  by_cases h : u.1 = e0
  · refine ⟨LinearEquiv.refl ℝ (Vec n), fun _ => rfl, fun _ _ => rfl, h⟩
  · set v : Vec n := u.1 - e0 with hv
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
    have hv_pos : 0 < innerVec v v := innerVec_self_pos_of_ne_zero hv_ne
    have hv_ne0 : innerVec v v ≠ 0 := hv_pos.ne'
    let H : Vec n →ₗ[ℝ] Vec n :=
      { toFun := fun x => x - (2 * innerVec v x / innerVec v v) • v
        map_add' := fun x y => by
          rw [innerVec_add_right]
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun c x => by
          rw [innerVec_smul_right]
          ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hH_inv : ∀ x, H (H x) = x := fun x => by
      change (x - (2 * innerVec v x / innerVec v v) • v) -
        (2 * innerVec v (x - (2 * innerVec v x / innerVec v v) • v) / innerVec v v) • v = x
      have h1 : innerVec v (x - (2 * innerVec v x / innerVec v v) • v) = -innerVec v x := by
        rw [innerVec_sub_right, innerVec_smul_right]
        field_simp [hv_ne0]; ring
      rw [h1]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hH_orth : ∀ x y, innerVec (H x) (H y) = innerVec x y := fun x y => by
      change innerVec (x - (2 * innerVec v x / innerVec v v) • v)
        (y - (2 * innerVec v y / innerVec v v) • v) = innerVec x y
      set cx := 2 * innerVec v x / innerVec v v
      set cy := 2 * innerVec v y / innerVec v v
      rw [innerVec_sub_left, innerVec_sub_right, innerVec_sub_right,
        innerVec_smul_left, innerVec_smul_right, innerVec_smul_left, innerVec_smul_right,
        innerVec_comm x v]
      simp only [cx, cy]
      field_simp [hv_ne0]
      ring
    have hHu : H u.1 = e0 := by
      change u.1 - (2 * innerVec v u.1 / innerVec v v) • v = e0
      have hvv : innerVec v v = 2 * innerVec v u.1 := by
        rw [hv, innerVec_sub_left, innerVec_sub_right, innerVec_sub_right, innerVec_sub_left,
          u.2, he0_norm, innerVec_comm e0 u.1]
        ring
      have h1 : 2 * innerVec v u.1 / innerVec v v = 1 := by
        rw [← hvv, div_self hv_ne0]
      rw [h1, one_smul, hv, sub_sub_cancel]
    let O : Vec n ≃ₗ[ℝ] Vec n := LinearEquiv.ofInvolutive H hH_inv
    exact ⟨O, hH_inv, hH_orth, hHu⟩

/-- Every `IsIsotropicBody K` has `0 ∈ interior K`, `0 < volume.real K`, and `unifDensity K` is
an `IsIsotropicLogConcave` density. -/
private lemma zero_mem_interior_symConvexBody {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    (0 : Vec n) ∈ interior K := by
  obtain ⟨x, hx⟩ := hK.interiorNonempty
  have hneg : -x ∈ interior K := by
    have hmem : -x ∈ ⇑(Homeomorph.neg (Vec n)) '' interior K := ⟨x, hx, rfl⟩
    have hsub : ⇑(Homeomorph.neg (Vec n)) '' interior K ⊆ interior K := by
      rw [(Homeomorph.neg (Vec n)).image_interior]
      refine interior_mono ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hK.symm y hy
    exact hsub hmem
  have hconv : Convex ℝ (interior K) := hK.convex.interior
  have h0 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [← h0]
  exact hconv hx hneg (by norm_num) (by norm_num) (by norm_num)

private lemma volume_pos_symConvexBody {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    0 < volume K ∧ volume K ≠ ⊤ := by
  refine ⟨?_, hK.compact.measure_lt_top.ne⟩
  exact lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.interiorNonempty)
    (measure_mono interior_subset)

private lemma volume_real_pos_symConvexBody {n : ℕ} {K : Set (Vec n)} (hK : SymConvexBody K) :
    0 < volume.real K := by
  have ⟨h1, h2⟩ := volume_pos_symConvexBody hK
  exact ENNReal.toReal_pos h1.ne' h2

private lemma unifDensity_isIsotropicLogConcave {n : ℕ} {K : Set (Vec n)}
    (hK : IsIsotropicBody K) :
    IsIsotropicLogConcave (unifDensity K) := by
  have hvol_pos := volume_real_pos_symConvexBody hK.body
  have hK_meas : MeasurableSet K := hK.body.compact.isClosed.measurableSet
  have hK_fin : volume K ≠ ⊤ := hK.body.compact.measure_lt_top.ne
  have hint' : Integrable (unifDensity K) volume := by
    rw [unifDensity, integrable_indicator_iff hK_meas]
    exact integrableOn_const hK_fin
  have hmass : ∫ x, unifDensity K x = 1 := by
    rw [unifDensity, integral_indicator_const _ hK_meas, smul_eq_mul,
      mul_inv_cancel₀ hvol_pos.ne']
  have hnonneg : ∀ x, 0 ≤ unifDensity K x := fun x => by
    unfold unifDensity
    by_cases hx : x ∈ K
    · simp [Set.indicator_of_mem hx, hvol_pos.le]
    · simp [Set.indicator_of_notMem hx]
  have heven : ∀ x, unifDensity K (-x) = unifDensity K x := fun x => by
    unfold unifDensity
    have hiff : -x ∈ K ↔ x ∈ K :=
      ⟨fun h => by simpa using hK.body.symm (-x) h, hK.body.symm x⟩
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  have hmeas : Measurable (unifDensity K) := measurable_const.indicator hK_meas
  have hlogc : ∀ x y : Vec n, ∀ t : ℝ, 0 < t → t < 1 →
      unifDensity K x ^ (1 - t) * unifDensity K y ^ t ≤ unifDensity K ((1 - t) • x + t • y) := by
    intro x y t ht0 ht1
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · have hxy : (1 - t) • x + t • y ∈ K :=
          hK.body.convex hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
        simp only [unifDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hy,
          Set.indicator_of_mem hxy]
        rw [← Real.rpow_add (inv_pos.mpr hvol_pos), sub_add_cancel, Real.rpow_one]
      · simp only [unifDensity, Set.indicator_of_notMem hy, Real.zero_rpow ht0.ne', mul_zero]
        exact hnonneg _
    · simp only [unifDensity, Set.indicator_of_notMem hx, Real.zero_rpow (sub_pos.mpr ht1).ne',
        zero_mul]
      exact hnonneg _
  have hfsm : Entropy.Affine.FiniteSecondMoments (unifDensity K) := fun i => by
    have hbdd : ∃ R : ℝ, ∀ x ∈ K, |x i| ≤ R := by
      obtain ⟨R, hR⟩ := hK.body.compact.isBounded.subset_closedBall 0
      refine ⟨max R 0, fun x hx => ?_⟩
      have h1 : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
      exact le_trans (norm_le_pi_norm x i) (le_trans h1 (le_max_left R 0))
    obtain ⟨R, hR⟩ := hbdd
    refine (hint'.const_mul (R ^ 2)).mono'
      (((continuous_apply i).pow 2).aestronglyMeasurable.mul hmeas.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hnonneg x)]
    by_cases hx : x ∈ K
    · have hsq : x i ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hR x hx) 2
      exact mul_le_mul_of_nonneg_right hsq (hnonneg x)
    · simp [unifDensity, Set.indicator_of_notMem hx]
  exact ⟨⟨hnonneg, heven, hmeas, hint', hmass, hlogc⟩, hfsm, hK.mean_zero, hK.cov_one⟩

/-- Rotate an `IsIsotropicLogConcave` density by an involutive orthogonal `O` so `O x 0 = u · x`. -/
private lemma rotate_isotropic_logConcave {n : ℕ} (hn : 0 < n)
    {g : Vec n → ℝ} (hg : IsIsotropicLogConcave g) (u : UnitSphere n) :
    ∃ (O : Vec n ≃ₗ[ℝ] Vec n),
      (∀ x, O (O x) = x) ∧
      (∀ x, O x ⟨0, hn⟩ = innerVec u.1 x) ∧
      IsIsotropicLogConcave (Entropy.Affine.transform O 0 g) ∧
      ∀ φ : ℝ → ℝ, (∫ x, φ |innerVec u.1 x| * g x) =
        ∫ y, φ |y ⟨0, hn⟩| * Entropy.Affine.transform O 0 g y := by
  obtain ⟨O, hinv, horth, hcoord, hdet, hmat⟩ := exists_ortho_equiv hn u
  set g' := Entropy.Affine.transform O 0 g with hg'
  have hg'_eq : ∀ y, g' y = g (O y) := fun y => by
    have hsymm : O.symm y = O y := by
      apply O.injective; rw [O.apply_symm_apply, hinv]
    simp [g', Entropy.Affine.transform, hdet, hsymm]
  have hnonneg : ∀ y, 0 ≤ g' y := fun y => by rw [hg'_eq]; exact hg.density.nonneg _
  have heven : ∀ y, g' (-y) = g' y := fun y => by
    rw [hg'_eq, hg'_eq, map_neg, hg.density.even]
  have hmeas : Measurable g' := by
    have hO : Measurable (O : Vec n → Vec n) := O.toContinuousLinearEquiv.continuous.measurable
    have : g' = fun y => g (O y) := funext hg'_eq
    rw [this]; exact hg.density.measurable.comp hO
  have hint : Integrable g' volume :=
    (Entropy.Affine.integrable_transform_iff O 0 g).mpr hg.density.integrable
  have hmass : ∫ y, g' y = 1 :=
    (Entropy.Affine.integral_transform O 0 g).trans hg.density.mass
  have hlogc : ∀ x y : Vec n, ∀ t : ℝ, 0 < t → t < 1 →
      g' x ^ (1 - t) * g' y ^ t ≤ g' ((1 - t) • x + t • y) := fun x y t ht0 ht1 => by
    simp only [hg'_eq, map_add, map_smul]
    exact hg.density.logConcave (O x) (O y) t ht0 ht1
  -- Direct proofs of FiniteSecondMoments, mean_zero, cov_one (avoiding `logInt` in `Entropy.Law`)
  have hint_coord : ∀ i, Integrable (fun x => x i * g x) := fun i => by
    refine ((hg.finiteSecondMoments i).add hg.density.integrable).mono'
      ((continuous_apply i).aestronglyMeasurable.mul hg.density.integrable.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.density.nonneg x)]
    have h : |x i| ≤ x i ^ 2 + 1 := by
      nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i), abs_nonneg (x i)]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (hg.density.nonneg x)
  have hint_coord_mul : ∀ i j, Integrable (fun x => x i * x j * g x) := fun i j => by
    have hc : Continuous (fun x : Vec n => x i * x j) := by fun_prop
    refine ((hg.finiteSecondMoments i).add (hg.finiteSecondMoments j)).mono'
      (hc.aestronglyMeasurable.mul hg.density.integrable.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.density.nonneg x)]
    have h : |x i| * |x j| ≤ x i ^ 2 + x j ^ 2 := by
      have h' := two_mul_le_add_sq |x i| |x j|
      rw [sq_abs, sq_abs] at h'
      nlinarith [mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))]
    simpa only [add_mul] using mul_le_mul_of_nonneg_right h (hg.density.nonneg x)
  have hfsm : Entropy.Affine.FiniteSecondMoments g' := fun i => by
    rw [hg', Entropy.Affine.integrable_mul_transform_iff O 0 g (fun y => y i ^ 2)]
    have heq : (fun x => (O x + 0) i ^ 2 * g x) =
        fun x => ∑ k, ∑ l, (Entropy.Affine.mat O i k * Entropy.Affine.mat O i l) *
          (x k * x l * g x) := by
      funext x
      simp only [add_zero, sq, Entropy.Affine.mat_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [heq]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (hint_coord_mul k l).const_mul _
  have hmean : Entropy.Affine.mean g' = 0 := by
    funext i
    change (∫ y, y i * Entropy.Affine.transform O 0 g y) = 0
    rw [Entropy.Affine.integral_mul_transform O 0 g (fun y => y i)]
    have heq : (fun x => (O x + 0) i * g x) =
        fun x => ∑ k, Entropy.Affine.mat O i k * (x k * g x) := by
      funext x
      simp only [add_zero, Entropy.Affine.mat_apply, Finset.sum_mul, mul_assoc]
    rw [heq, integral_finsetSum _ fun k _ => (hint_coord k).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul]
    have hk : (∫ x, x k * g x) = 0 := congrFun hg.mean_zero k
    rw [hk, mul_zero]
  have hcov : Entropy.Affine.cov g' = 1 := by
    ext i j
    simp only [Entropy.Affine.cov, hmean, sub_zero, Matrix.of_apply]
    rw [hg', Entropy.Affine.integral_mul_transform O 0 g (fun y => y i * y j)]
    have heq : (fun x => (O x + 0) i * (O x + 0) j * g x) =
        fun x => ∑ k, ∑ l, (Entropy.Affine.mat O i k * Entropy.Affine.mat O j l) *
          (x k * x l * g x) := by
      funext x
      simp only [add_zero, Entropy.Affine.mat_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [heq, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (hint_coord_mul k l).const_mul _]
    simp_rw [integral_finsetSum _ fun l _ => (hint_coord_mul _ l).const_mul _, integral_const_mul]
    have hcov_g : ∀ k l, (∫ x, x k * x l * g x) = (1 : Matrix (Fin n) (Fin n) ℝ) k l := fun k l => by
      have h := congrFun (congrFun hg.cov_one k) l
      simpa [Entropy.Affine.cov, hg.mean_zero] using h
    simp_rw [hcov_g]
    have h1 : (Entropy.Affine.mat O * (1 : Matrix (Fin n) (Fin n) ℝ) *
        (Entropy.Affine.mat O).transpose) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      rw [Matrix.mul_one, hmat]
    rw [← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hint_eq : ∀ φ : ℝ → ℝ, (∫ x, φ |innerVec u.1 x| * g x) =
      ∫ y, φ |y ⟨0, hn⟩| * g' y := fun φ => by
    rw [hg', Entropy.Affine.integral_mul_transform O 0 g (fun y => φ |y ⟨0, hn⟩|)]
    congr 1; funext x; rw [add_zero, hcoord x]
  exact ⟨O, hinv, hcoord, ⟨⟨hnonneg, heven, hmeas, hint, hmass, hlogc⟩, hfsm, hmean, hcov⟩, hint_eq⟩

/-- Rotate an `IsIsotropicBody K` by an involutive orthogonal `O` so `O x 0 = u · x`. -/
private lemma rotate_isotropic_body {n : ℕ} (hn : 0 < n)
    {K : Set (Vec n)} (hK : IsIsotropicBody K) (u : UnitSphere n) :
    ∃ K' : Set (Vec n),
      IsIsotropicBody K' ∧
      ∀ φ : ℝ → ℝ, (∫ x, φ |innerVec u.1 x| * unifDensity K x) =
        ∫ y, φ |y ⟨0, hn⟩| * unifDensity K' y := by
  have hglc := unifDensity_isIsotropicLogConcave hK
  obtain ⟨O, hinv, hcoord, hglc', hint_eq⟩ := rotate_isotropic_logConcave hn hglc u
  set K' : Set (Vec n) := O '' K with hK'
  have hO_cont : Continuous (O : Vec n → Vec n) := O.toContinuousLinearEquiv.continuous
  have hO_homeo : Homeomorph (Vec n) (Vec n) := O.toContinuousLinearEquiv.toHomeomorph
  have hbody' : SymConvexBody K' :=
    { compact := hK.body.compact.image hO_cont
      convex := hK.body.convex.linear_image (O : Vec n →ₗ[ℝ] Vec n)
      interiorNonempty := by
        have hcoe : (O : Vec n → Vec n) '' K = ⇑O.toContinuousLinearEquiv.toHomeomorph '' K := rfl
        rw [hK', hcoe, ← O.toContinuousLinearEquiv.toHomeomorph.image_interior]
        exact hK.body.interiorNonempty.image _
      symm := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, hK.body.symm x hx, map_neg O x⟩ }
  have hdet : |(O : Vec n →ₗ[ℝ] Vec n).det| = 1 := by
    have hsq : ((O : Vec n →ₗ[ℝ] Vec n).det) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp]
      have hcomp : (O : Vec n →ₗ[ℝ] Vec n).comp (O : Vec n →ₗ[ℝ] Vec n) = LinearMap.id :=
        LinearMap.ext hinv
      rw [hcomp, LinearMap.det_id]
    exact (sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq)).elim id
      (fun h => by linarith [abs_nonneg (O : Vec n →ₗ[ℝ] Vec n).det])
  have hvol : volume.real K' = volume.real K := by
    have hK_meas : MeasurableSet K := hK.body.compact.isClosed.measurableSet
    have hK'_meas : MeasurableSet K' := hbody'.compact.isClosed.measurableSet
    have h1 := Entropy.Affine.integral_transform O 0 (K.indicator (fun _ : Vec n => (1 : ℝ)))
    have h2 : Entropy.Affine.transform O 0 (K.indicator (fun _ : Vec n => (1 : ℝ))) =
        K'.indicator (fun _ : Vec n => (1 : ℝ)) := by
      funext y
      have hsymm : O.symm y = O y := by apply O.injective; rw [O.apply_symm_apply, hinv]
      have hmem : O y ∈ K ↔ y ∈ K' :=
        ⟨fun h => ⟨O y, h, hinv y⟩, fun ⟨x, hx, hxy⟩ => by rwa [← hxy, hinv]⟩
      simp only [Entropy.Affine.transform, sub_zero, hdet, div_one, hsymm]
      by_cases hy : y ∈ K'
      · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
    rw [h2, integral_indicator_const _ hK'_meas, integral_indicator_const _ hK_meas,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    exact h1
  have hunif_eq : Entropy.Affine.transform O 0 (unifDensity K) = unifDensity K' := by
    funext y
    have hsymm : O.symm y = O y := by apply O.injective; rw [O.apply_symm_apply, hinv]
    have hmem : O y ∈ K ↔ y ∈ K' :=
      ⟨fun h => ⟨O y, h, hinv y⟩, fun ⟨x, hx, hxy⟩ => by rwa [← hxy, hinv]⟩
    simp only [Entropy.Affine.transform, sub_zero, hdet, div_one, hsymm, unifDensity, hvol]
    by_cases hy : y ∈ K'
    · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
  rw [hunif_eq] at hglc' hint_eq
  exact ⟨K', ⟨hbody', hglc'.mean_zero, hglc'.cov_one⟩, hint_eq⟩

/-! ## Section 2: 1D Marginal Density `ρ₁` & Exponential Tail Decay -/

/-- The 1D marginal density of an even isotropic log-concave density on `ℝ^{m+1}`. -/
private def margEnn {m : ℕ} (g : Vec (m + 1) → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Vec m,
    ENNReal.ofReal (g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (s, y)))

private def margReal {m : ℕ} (g : Vec (m + 1) → ℝ) (s : ℝ) : ℝ :=
  (margEnn g s).toReal

private lemma piFinSuccAbove_symm_zero {m : ℕ} (s : ℝ) (y : Vec m) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (s, y) 0 = s := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma piFinSuccAbove_symm_neg {m : ℕ} (s : ℝ) (y : Vec m) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (-s, -y) =
      -(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (s, y) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [MeasurableEquiv.piFinSuccAbove]

private lemma margEnn_measurable {m : ℕ} {g : Vec (m + 1) → ℝ} (hg : Measurable g) :
    Measurable (margEnn g) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  exact (ENNReal.measurable_ofReal.comp (hg.comp e.symm.measurable)).lintegral_prod_right'

private lemma lintegral_margEnn_mul {m : ℕ} {g : Vec (m + 1) → ℝ} (hg : Measurable g)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ x : Vec (m + 1), h (x 0) * ENNReal.ofReal (g x)) =
      ∫⁻ s : ℝ, h s * margEnn g s := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp : MeasurePreserving e.symm (volume : Measure (ℝ × Vec m)) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod]
  have hm : Measurable (fun p : ℝ × Vec m => h (e.symm p 0) * ENNReal.ofReal (g (e.symm p))) :=
    (hh.comp ((measurable_pi_apply 0).comp e.symm.measurable)).mul
      (ENNReal.measurable_ofReal.comp (hg.comp e.symm.measurable))
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun s => ?_
  have h0 : ∀ y : Vec m, e.symm (s, y) 0 = s := fun y => piFinSuccAbove_symm_zero s y
  simp_rw [h0]
  exact lintegral_const_mul _
    (ENNReal.measurable_ofReal.comp (hg.comp (e.symm.measurable.comp measurable_prodMk_left)))

private lemma margEnn_logConcave {m : ℕ} {g : Vec (m + 1) → ℝ} (hg : EvenLogConcaveDensity g)
    (s₁ s₂ : ℝ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    margEnn g s₁ ^ l * margEnn g s₂ ^ (1 - l) ≤ margEnn g (l * s₁ + (1 - l) * s₂) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  refine PDE.PrekopaLeindlerProof.ennreal_vec m hl0 hl1
    (f := fun y => ENNReal.ofReal (g (e.symm (s₁, y))))
    (g := fun y => ENNReal.ofReal (g (e.symm (s₂, y))))
    (k := fun z => ENNReal.ofReal (g (e.symm (l * s₁ + (1 - l) * s₂, z))))
    (ENNReal.measurable_ofReal.comp (hg.measurable.comp (e.symm.measurable.comp measurable_prodMk_left)))
    (ENNReal.measurable_ofReal.comp (hg.measurable.comp (e.symm.measurable.comp measurable_prodMk_left)))
    (ENNReal.measurable_ofReal.comp (hg.measurable.comp (e.symm.measurable.comp measurable_prodMk_left)))
    fun x' y' => ?_
  have hlc := hg.logConcave (e.symm (s₂, y')) (e.symm (s₁, x')) l hl0 hl1
  -- note: hg.logConcave gives g a ^ (1-l) * g b ^ l ≤ g ((1-l)•a + l•b)
  have h1 : (1 - l) • e.symm (s₂, y') + l • e.symm (s₁, x') =
      e.symm (l * s₁ + (1 - l) * s₂, l • x' + (1 - l) • y') := by
    rw [add_comm ((1 - l) • e.symm (s₂, y')) (l • e.symm (s₁, x'))]
    exact (PDE.PrekopaLeindlerProof.splitting_symm_combo m l (s₁, x') (s₂, y')).symm
  rw [h1, mul_comm] at hlc
  calc ENNReal.ofReal (g (e.symm (s₁, x'))) ^ l * ENNReal.ofReal (g (e.symm (s₂, y'))) ^ (1 - l)
      = ENNReal.ofReal (g (e.symm (s₁, x')) ^ l) * ENNReal.ofReal (g (e.symm (s₂, y')) ^ (1 - l)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (hg.nonneg _) hl0.le,
          ENNReal.ofReal_rpow_of_nonneg (hg.nonneg _) (sub_nonneg.mpr hl1.le)]
    _ = ENNReal.ofReal (g (e.symm (s₁, x')) ^ l * g (e.symm (s₂, y')) ^ (1 - l)) :=
        (ENNReal.ofReal_mul (Real.rpow_nonneg (hg.nonneg _) _)).symm
    _ ≤ ENNReal.ofReal (g (e.symm (l * s₁ + (1 - l) * s₂, l • x' + (1 - l) • y'))) :=
        ENNReal.ofReal_le_ofReal hlc

private lemma margEnn_even {m : ℕ} {g : Vec (m + 1) → ℝ} (hg : EvenLogConcaveDensity g) (s : ℝ) :
    margEnn g (-s) = margEnn g s := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  unfold margEnn
  have hneg : MeasurePreserving (fun y : Vec m => -y) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hneg.lintegral_comp_emb (MeasurableEquiv.neg (Vec m)).measurableEmbedding]
  refine lintegral_congr fun y => ?_
  change ENNReal.ofReal (g (e.symm (-s, -y))) = ENNReal.ofReal (g (e.symm (s, y)))
  rw [piFinSuccAbove_symm_neg, hg.even]

private lemma lintegral_margEnn_eq_one {m : ℕ} {g : Vec (m + 1) → ℝ}
    (hg : EvenLogConcaveDensity g) :
    (∫⁻ s : ℝ, margEnn g s) = 1 := by
  have h := lintegral_margEnn_mul hg.measurable (h := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [one_mul] at h
  rw [← h, ← ofReal_integral_eq_lintegral_ofReal hg.integrable (Filter.Eventually.of_forall hg.nonneg),
    hg.mass, ENNReal.ofReal_one]

private lemma margEnn_ne_top {m : ℕ} {g : Vec (m + 1) → ℝ} (hg : EvenLogConcaveDensity g)
    (s : ℝ) : margEnn g s ≠ ⊤ := by
  intro htop
  -- Since ∫⁻ margEnn g = 1, there exists t ≠ s with margEnn g t ≠ 0
  have hex : ∃ t : ℝ, t ≠ s ∧ margEnn g t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hae : margEnn g =ᵐ[volume] fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with t ht
      exact hall t ht
    have h0 : (∫⁻ t, margEnn g t) = 0 := by
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [lintegral_margEnn_eq_one hg] at h0
    exact one_ne_zero h0
  obtain ⟨t, hts, ht0⟩ := hex
  have hge : ∀ u ∈ Ioo (min s t) (max s t), margEnn g u = ⊤ := fun u hu => by
    have hlt : min s t < max s t := lt_of_le_of_ne (min_le_max) (by
      rcases lt_or_gt_of_ne hts with h | h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h.ne
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h.ne)
    set l : ℝ := (u - t) / (s - t) with hl
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hts.symm
    have hl0 : 0 < l := by
      rcases lt_or_gt_of_ne hts with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hu
        exact div_pos (sub_pos.mpr hu.1) (sub_pos.mpr h)
      · rw [min_eq_left h.le, max_eq_right h.le] at hu
        exact div_pos_of_neg_of_neg (sub_neg.mpr hu.2) (sub_neg.mpr h)
    have hl1 : l < 1 := by
      rcases lt_or_gt_of_ne hts with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hu
        rw [hl, div_lt_one (sub_pos.mpr h)]; linarith [hu.2]
      · rw [min_eq_left h.le, max_eq_right h.le] at hu
        rw [hl, div_lt_one_of_neg (sub_neg.mpr h)]; linarith [hu.1]
    have hu_eq : l * s + (1 - l) * t = u := by
      rw [hl]; field_simp [hst]; ring
    have hlc := margEnn_logConcave hg s t hl0 hl1
    rw [hu_eq, htop, ENNReal.top_rpow_of_pos hl0] at hlc
    have hpos : margEnn g t ^ (1 - l) ≠ 0 := by
      intro hz
      exact ht0 ((ENNReal.rpow_eq_zero_iff.mp hz).elim (fun h => h.1)
        (fun h => absurd h.2 (not_lt.mpr (sub_nonneg.mpr hl1.le))))
    rw [ENNReal.top_mul hpos] at hlc
    exact top_le_iff.mp hlc
  have hinf : (∫⁻ u, margEnn g u) = ⊤ := by
    rw [eq_top_iff]
    calc ⊤ = ⊤ * volume (Ioo (min s t) (max s t)) := by
            have hvol : volume (Ioo (min s t) (max s t)) ≠ 0 := by
              rw [Real.volume_Ioo]
              have hlt : min s t < max s t := by
                rcases lt_or_gt_of_ne hts with h | h
                · rw [min_eq_right h.le, max_eq_left h.le]; exact h
                · rw [min_eq_left h.le, max_eq_right h.le]; exact h
              exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
            exact (ENNReal.top_mul hvol).symm
      _ = ∫⁻ _ in Ioo (min s t) (max s t), ⊤ := by rw [setLIntegral_const]
      _ = ∫⁻ u in Ioo (min s t) (max s t), margEnn g u :=
            (setLIntegral_congr_fun measurableSet_Ioo hge).symm
      _ ≤ ∫⁻ u, margEnn g u := setLIntegral_le_lintegral _ _
  rw [lintegral_margEnn_eq_one hg] at hinf
  exact ENNReal.one_ne_top hinf

private lemma ofReal_margReal {m : ℕ} {g : Vec (m + 1) → ℝ} (hg : EvenLogConcaveDensity g) (s : ℝ) :
    ENNReal.ofReal (margReal g s) = margEnn g s :=
  ENNReal.ofReal_toReal (margEnn_ne_top hg s)

/-- Properties of the 1D marginal density `ρ₁ = margReal g`. -/
private structure Marg1DProps (ρ : ℝ → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ ρ s
  even : ∀ s, ρ (-s) = ρ s
  measurable : Measurable ρ
  logConcave : ∀ s₁ s₂ : ℝ, ∀ l : ℝ, 0 < l → l < 1 →
    ρ s₁ ^ l * ρ s₂ ^ (1 - l) ≤ ρ (l * s₁ + (1 - l) * s₂)
  antitone : AntitoneOn ρ (Ici 0)
  pos_zero : 0 < ρ 0
  mass_Ioi : (∫ s in Ioi (0 : ℝ), 2 * ρ s) = 1
  second_moment_Ioi : (∫ s in Ioi (0 : ℝ), s ^ 2 * (2 * ρ s)) = 1
  exp_decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s ≥ 0, ρ s ≤ C * Real.exp (-c * s)

private lemma margReal_props {m : ℕ} {g : Vec (m + 1) → ℝ} (hg : IsIsotropicLogConcave g) :
    Marg1DProps (margReal g) := by
  set ρ := margReal g with hρ
  have hnonneg : ∀ s, 0 ≤ ρ s := fun s => ENNReal.toReal_nonneg
  have heven : ∀ s, ρ (-s) = ρ s := fun s => by
    simp only [hρ, margReal, margEnn_even hg.density s]
  have hmeas : Measurable ρ := (margEnn_measurable hg.density.measurable).ennreal_toReal
  have hlogc : ∀ s₁ s₂ l, 0 < l → l < 1 → ρ s₁ ^ l * ρ s₂ ^ (1 - l) ≤ ρ (l * s₁ + (1 - l) * s₂) := by
    intro s₁ s₂ l hl0 hl1
    have h := margEnn_logConcave hg.density s₁ s₂ hl0 hl1
    rw [← ofReal_margReal hg.density s₁, ← ofReal_margReal hg.density s₂,
      ← ofReal_margReal hg.density (l * s₁ + (1 - l) * s₂)] at h
    have h' : ENNReal.ofReal (ρ s₁ ^ l * ρ s₂ ^ (1 - l)) ≤
        ENNReal.ofReal (ρ (l * s₁ + (1 - l) * s₂)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hnonneg s₁) _),
        ← ENNReal.ofReal_rpow_of_nonneg (hnonneg s₁) hl0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (hnonneg s₂) (sub_nonneg.mpr hl1.le)]
      exact h
    exact (ENNReal.ofReal_le_ofReal_iff (hnonneg _)).mp h'
  have hanti : AntitoneOn ρ (Ici 0) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hb0 : 0 < b := lt_of_le_of_lt ha hlt
      set l : ℝ := (b - a) / (2 * b) with hl
      have hl0 : 0 < l := div_pos (sub_pos.mpr hlt) (by positivity)
      have hl1 : l < 1 := by
        rw [hl, div_lt_one (by positivity)]; linarith [Set.mem_Ici.mp ha]
      have ha_eq : l * (-b) + (1 - l) * b = a := by
        rw [hl]; field_simp [hb0.ne']; ring
      have hlc := hlogc (-b) b l hl0 hl1
      rw [ha_eq, heven b] at hlc
      by_cases hρb : ρ b = 0
      · rw [hρb]; exact hnonneg a
      · have hpos : 0 < ρ b := lt_of_le_of_ne (hnonneg b) (Ne.symm hρb)
        rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one] at hlc
        exact hlc
  have hint_ρ : Integrable ρ volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hnonneg _)]
    have hcongr : (fun s => ENNReal.ofReal (ρ s)) = margEnn g := funext (ofReal_margReal hg.density)
    rw [hcongr, lintegral_margEnn_eq_one hg.density]
    exact ENNReal.one_lt_top
  have hint_eq_one : (∫ s : ℝ, ρ s) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hint_ρ (Filter.Eventually.of_forall hnonneg)
    have hcongr : (fun s => ENNReal.ofReal (ρ s)) = margEnn g := funext (ofReal_margReal hg.density)
    rw [hcongr, lintegral_margEnn_eq_one hg.density] at h
    have h1 : ENNReal.ofReal (∫ s, ρ s) = ENNReal.ofReal 1 := by rw [h, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) zero_le_one).mp h1
  have hsymm_int : ∀ f : ℝ → ℝ, (∀ s, f (-s) = f s) → Integrable f volume →
      (∫ s : ℝ, f s) = ∫ s in Ioi (0 : ℝ), 2 * f s := fun f hfe hfi => by
    have hsplit : (∫ s : ℝ, f s) = (∫ s in Iic (0 : ℝ), f s) + (∫ s in Ioi (0 : ℝ), f s) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hfi.integrableOn hfi.integrableOn,
        Iic_union_Ioi, setIntegral_univ]
    have hneg : (∫ s in Iic (0 : ℝ), f s) = ∫ s in Ioi (0 : ℝ), f s := by
      rw [← neg_zero, ← integral_comp_neg_Ioi (c := (0 : ℝ))]
      simp only [neg_zero, hfe]
    rw [hsplit, hneg, ← two_mul, ← integral_const_mul]
  have hmass_Ioi : (∫ s in Ioi (0 : ℝ), 2 * ρ s) = 1 := by
    rw [← hsymm_int ρ heven hint_ρ, hint_eq_one]
  have hpos0 : 0 < ρ 0 := by
    by_contra hle
    push Not at hle
    have h0 : ρ 0 = 0 := le_antisymm hle (hnonneg 0)
    have hzero : ∀ s ∈ Ioi (0 : ℝ), 2 * ρ s = 0 := fun s hs => by
      have h1 : ρ s ≤ ρ 0 := hanti (Set.self_mem_Ici) (le_of_lt hs) (le_of_lt hs)
      have h2 : ρ s = 0 := le_antisymm (h1.trans h0.le) (hnonneg s)
      rw [h2, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero] at hmass_Ioi
    exact zero_ne_one hmass_Ioi
  -- Second moment from cov_one
  have hsec_full : (∫ s : ℝ, s ^ 2 * ρ s) = 1 ∧ Integrable (fun s : ℝ => s ^ 2 * ρ s) volume := by
    have hcov0 : (∫ x : Vec (m + 1), x 0 ^ 2 * g x) = 1 := by
      have h := congrFun (congrFun hg.cov_one 0) 0
      simpa [Entropy.Affine.cov, hg.mean_zero, sq] using h
    have hl := lintegral_margEnn_mul hg.density.measurable
      (h := fun s => ENNReal.ofReal (s ^ 2)) (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
    have hnonneg_x : ∀ x : Vec (m + 1), 0 ≤ x 0 ^ 2 * g x := fun x =>
      mul_nonneg (sq_nonneg _) (hg.density.nonneg x)
    have hl_lhs : (∫⁻ x : Vec (m + 1), ENNReal.ofReal (x 0 ^ 2) * ENNReal.ofReal (g x)) = 1 := by
      have hcongr : (fun x : Vec (m + 1) => ENNReal.ofReal (x 0 ^ 2) * ENNReal.ofReal (g x)) =
          fun x => ENNReal.ofReal (x 0 ^ 2 * g x) := by
        funext x; rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hg.finiteSecondMoments 0)
        (Filter.Eventually.of_forall hnonneg_x), hcov0, ENNReal.ofReal_one]
    have hl_rhs : (∫⁻ s : ℝ, ENNReal.ofReal (s ^ 2 * ρ s)) = 1 := by
      have hcongr : (fun s : ℝ => ENNReal.ofReal (s ^ 2 * ρ s)) =
          fun s => ENNReal.ofReal (s ^ 2) * margEnn g s := by
        funext s; rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_margReal hg.density]
      rw [hcongr, ← hl, hl_lhs]
    have hint_sq : Integrable (fun s : ℝ => s ^ 2 * ρ s) volume := by
      refine ⟨((measurable_id.pow_const 2).mul hmeas).aestronglyMeasurable, ?_⟩
      simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (hnonneg _)), hl_rhs]
      exact ENNReal.one_lt_top
    have hval : (∫ s : ℝ, s ^ 2 * ρ s) = 1 := by
      have h := ofReal_integral_eq_lintegral_ofReal hint_sq
        (Filter.Eventually.of_forall fun s => mul_nonneg (sq_nonneg _) (hnonneg s))
      rw [hl_rhs] at h
      have h1 : ENNReal.ofReal (∫ s, s ^ 2 * ρ s) = ENNReal.ofReal 1 := by rw [h, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun s => mul_nonneg (sq_nonneg _) (hnonneg s)) zero_le_one).mp h1
    exact ⟨hval, hint_sq⟩
  have hsec_Ioi : (∫ s in Ioi (0 : ℝ), s ^ 2 * (2 * ρ s)) = 1 := by
    have h := hsymm_int (fun s => s ^ 2 * ρ s) (fun s => by simp [heven s]) hsec_full.2
    rw [hsec_full.1] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
  -- Exponential decay: take s₀ = 2 / ρ 0, then ρ s₀ ≤ ρ 0 / 2
  have hexp : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s ≥ 0, ρ s ≤ C * Real.exp (-c * s) := by
    set s₀ : ℝ := 2 / ρ 0 with hs₀_def
    have hs₀_pos : 0 < s₀ := div_pos (by norm_num) hpos0
    have hρs₀ : ρ s₀ ≤ ρ 0 / 2 := by
      have h1 : s₀ * ρ s₀ ≤ ∫ s in Ioo 0 s₀, ρ s := by
        calc s₀ * ρ s₀ = ∫ _ in Ioo 0 s₀, ρ s₀ := by
              rw [setIntegral_const, Real.volume_real_Ioo_of_le hs₀_pos.le, sub_zero, smul_eq_mul]
          _ ≤ ∫ s in Ioo 0 s₀, ρ s := by
              refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
                hint_ρ.integrableOn measurableSet_Ioo fun s hs => ?_
              exact hanti hs.1.le hs₀_pos.le hs.2.le
      have h2 : (∫ s in Ioo 0 s₀, ρ s) ≤ 1 := by
        calc ∫ s in Ioo 0 s₀, ρ s ≤ ∫ s, ρ s :=
              setIntegral_le_integral hint_ρ (Filter.Eventually.of_forall hnonneg)
          _ = 1 := hint_eq_one
      have h3 : s₀ * ρ s₀ ≤ 1 := h1.trans h2
      rw [hs₀_def] at h3
      have h4 : 2 * ρ s₀ ≤ ρ 0 := by
        have := mul_le_mul_of_nonneg_right h3 hpos0.le
        field_simp [hpos0.ne'] at this
        linarith
      linarith
    set c : ℝ := Real.log 2 / s₀ with hc_def
    have hc_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) hs₀_pos
    refine ⟨2 * ρ 0, c, by positivity, hc_pos, fun s hs => ?_⟩
    by_cases hle : s ≤ s₀
    · have h1 : ρ s ≤ ρ 0 := hanti Set.self_mem_Ici hs hs
      have h2 : -Real.log 2 ≤ -c * s := by
        rw [hc_def]
        have : Real.log 2 / s₀ * s ≤ Real.log 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hs₀_pos]
          exact mul_le_mul_of_nonneg_left hle (Real.log_pos (by norm_num)).le
        linarith
      have h3 : (1 / 2 : ℝ) ≤ Real.exp (-c * s) := by
        calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          _ ≤ Real.exp (-c * s) := Real.exp_le_exp.mpr h2
      calc ρ s ≤ ρ 0 := h1
        _ = 2 * ρ 0 * (1 / 2) := by ring
        _ ≤ 2 * ρ 0 * Real.exp (-c * s) := mul_le_mul_of_nonneg_left h3 (by positivity)
    · push Not at hle
      have hs_pos : 0 < s := lt_trans hs₀_pos hle
      set l : ℝ := s₀ / s with hl_def
      have hl0 : 0 < l := div_pos hs₀_pos hs_pos
      have hl1 : l < 1 := (div_lt_one hs_pos).mpr hle
      have hcomb : l * s + (1 - l) * 0 = s₀ := by
        rw [hl_def]; field_simp [hs_pos.ne']; ring
      have hlc := hlogc s 0 l hl0 hl1
      rw [hcomb] at hlc
      have hdiv : (ρ s / ρ 0) ^ l ≤ 1 / 2 := by
        rw [Real.div_rpow (hnonneg s) hpos0.le]
        have hmul : ρ s ^ l ≤ ρ s₀ / ρ 0 ^ (1 - l) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hpos0 _)]
          exact hlc
        have hstep : ρ s ^ l / ρ 0 ^ l ≤ ρ s₀ / ρ 0 := by
          calc ρ s ^ l / ρ 0 ^ l ≤ (ρ s₀ / ρ 0 ^ (1 - l)) / ρ 0 ^ l :=
                div_le_div_of_nonneg_right hmul (Real.rpow_nonneg hpos0.le _)
            _ = ρ s₀ / (ρ 0 ^ (1 - l) * ρ 0 ^ l) := div_div _ _ _
            _ = ρ s₀ / ρ 0 := by rw [← Real.rpow_add hpos0, sub_add_cancel, Real.rpow_one]
        exact hstep.trans (by rw [div_le_iff₀ hpos0]; linarith)
      have hpow : ρ s / ρ 0 ≤ (1 / 2 : ℝ) ^ (l⁻¹) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (hnonneg s) hpos0.le) _)
          hdiv (inv_pos.mpr hl0).le
        rw [← Real.rpow_mul (div_nonneg (hnonneg s) hpos0.le), mul_inv_cancel₀ hl0.ne',
          Real.rpow_one] at h1
        exact h1
      have hexp_eq : (1 / 2 : ℝ) ^ (l⁻¹) = Real.exp (-c * s) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        congr 1
        rw [one_div, Real.log_inv, hc_def, hl_def, inv_div]
        ring
      rw [hexp_eq, div_le_iff₀ hpos0] at hpow
      calc ρ s ≤ Real.exp (-c * s) * ρ 0 := hpow
        _ ≤ 2 * ρ 0 * Real.exp (-c * s) := by nlinarith [Real.exp_pos (-c * s)]
  exact ⟨hnonneg, heven, hmeas, hlogc, hanti, hpos0, hmass_Ioi, hsec_Ioi, hexp⟩

/-- Polynomial moments of an exponentially decaying function are integrable on `Ioi 0`. -/
private lemma integrableOn_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-c * s)) (Ioi 0) := by
  -- Use `s^k ≤ (k! / (c/2)^k) * exp ((c/2) * s)` for `s ≥ 0`
  have hc2 : 0 < c / 2 := half_pos hc
  have hdom : IntegrableOn (fun s : ℝ => ((Nat.factorial k : ℝ) / (c / 2) ^ k) *
      Real.exp (-(c / 2) * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 0).const_mul _
  refine hdom.mono'
    (((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hs0 _) (Real.exp_pos _).le)]
  have hexp_lb : ((c / 2) * s) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((c / 2) * s) :=
    Real.pow_div_factorial_le_exp ((c / 2) * s) (mul_nonneg hc2.le hs0) k
  have hsk : s ^ k ≤ ((Nat.factorial k : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * s) := by
    rw [mul_pow] at hexp_lb
    have hfac : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
    have hck : (0 : ℝ) < (c / 2) ^ k := pow_pos hc2 k
    rw [div_le_iff₀ hfac] at hexp_lb
    calc s ^ k = ((c / 2) ^ k * s ^ k) / (c / 2) ^ k := by field_simp [hck.ne']
      _ ≤ (Real.exp ((c / 2) * s) * Nat.factorial k) / (c / 2) ^ k :=
          div_le_div_of_nonneg_right hexp_lb hck.le
      _ = ((Nat.factorial k : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * s) := by ring
  calc s ^ k * Real.exp (-c * s)
      ≤ ((Nat.factorial k : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * s) * Real.exp (-c * s) :=
        mul_le_mul_of_nonneg_right hsk (Real.exp_pos _).le
    _ = ((Nat.factorial k : ℝ) / (c / 2) ^ k) * Real.exp (-(c / 2) * s) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrableOn_pow_mul_marg {ρ : ℝ → ℝ} (hρ : Marg1DProps ρ) (k : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ k * (2 * ρ s)) (Ioi 0) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := hρ.exp_decay
  refine ((integrableOn_pow_mul_exp_neg hc k).const_mul (2 * C)).mono'
    (((measurable_id.pow_const k).mul (measurable_const.mul hρ.measurable)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hs) _) (by linarith [hρ.nonneg s]))]
  calc s ^ k * (2 * ρ s) ≤ s ^ k * (2 * (C * Real.exp (-c * s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdec s (le_of_lt hs)) (by norm_num))
          (pow_nonneg (le_of_lt hs) _)
    _ = (2 * C) * (s ^ k * Real.exp (-c * s)) := by ring

private lemma admissibleFn_measurable {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    Measurable (fun s : ℝ => φ |s|) := by
  have hcont : Continuous (fun s : ℝ => φ |s|) :=
    hφ.1.comp_continuous continuous_abs (fun s => abs_nonneg s)
  exact hcont.measurable

private lemma integral_phi_eq_marg {m : ℕ} {g : Vec (m + 1) → ℝ} (hg : IsIsotropicLogConcave g)
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    IntegrableOn (fun s : ℝ => φ s * (2 * margReal g s)) (Ioi 0) ∧
    (∫ x : Vec (m + 1), φ |x 0| * g x) = ∫ s in Ioi (0 : ℝ), φ s * (2 * margReal g s) := by
  have hρ := margReal_props hg
  have hφ_le : ∀ s ≥ 0, φ s ≤ s + s ^ 4 := fun s hs => by
    have h1 := Potential.admissibleFn_le_max hφ hs
    exact h1.trans (max_le (le_add_of_nonneg_right (pow_nonneg hs 4)) (le_add_of_nonneg_left hs))
  have hφ_meas : Measurable (fun s : ℝ => φ |s|) := admissibleFn_measurable hφ
  have hint_Ioi : IntegrableOn (fun s : ℝ => φ s * (2 * margReal g s)) (Ioi 0) := by
    have hdom := (integrableOn_pow_mul_marg hρ 1).add (integrableOn_pow_mul_marg hρ 4)
    refine hdom.mono' ?_ ?_
    · have hmeas_eq : (fun s : ℝ => φ s * (2 * margReal g s)) =ᵐ[volume.restrict (Ioi 0)]
          (fun s : ℝ => φ |s| * (2 * margReal g s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [abs_of_pos hs]
      exact (hφ_meas.mul (measurable_const.mul hρ.measurable)).aestronglyMeasurable.congr hmeas_eq.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hnn : 0 ≤ φ s * (2 * margReal g s) :=
        mul_nonneg (hφ.2.1 s hs.le) (by linarith [hρ.nonneg s])
      simp only [Pi.add_apply, Real.norm_eq_abs, pow_one]
      rw [abs_of_nonneg hnn]
      have := mul_le_mul_of_nonneg_right (hφ_le s hs.le) (by linarith [hρ.nonneg s] : 0 ≤ 2 * margReal g s)
      linarith
  have hl := lintegral_margEnn_mul hg.density.measurable
    (h := fun s => ENNReal.ofReal (φ |s|)) (ENNReal.measurable_ofReal.comp hφ_meas)
  have hl_fin_eq : (∫⁻ s : ℝ, ENNReal.ofReal (φ |s|) * margEnn g s) =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), φ s * (2 * margReal g s)) := by
    have hcongr : (fun s : ℝ => ENNReal.ofReal (φ |s|) * margEnn g s) =
        fun s => ENNReal.ofReal (φ |s| * margReal g s) := by
      funext s; rw [← ofReal_margReal hg.density, ENNReal.ofReal_mul (hφ.2.1 _ (abs_nonneg s))]
    rw [hcongr]
    have hsplit : (∫⁻ s : ℝ, ENNReal.ofReal (φ |s| * margReal g s)) =
        (∫⁻ s in Iic (0 : ℝ), ENNReal.ofReal (φ |s| * margReal g s)) +
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ |s| * margReal g s)) := by
      rw [← lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl), Iic_union_Ioi,
        Measure.restrict_univ]
    have hIic : (∫⁻ s in Iic (0 : ℝ), ENNReal.ofReal (φ |s| * margReal g s)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s * margReal g s) := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      have hneg : MeasurePreserving (fun s : ℝ => -s) (volume.restrict (Ioi 0))
          (volume.restrict (Iio 0)) := by
        have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
          (s := Iio (0 : ℝ)) measurableSet_Iio
        have hpre : (fun s : ℝ => -s) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by
          ext s; simp [Set.mem_Ioi]
        rwa [hpre] at h
      rw [← hneg.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      simp [abs_neg, abs_of_pos hs, hρ.even s]
    have hIoi_eq : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ |s| * margReal g s)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s * margReal g s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [abs_of_pos hs]
    rw [hsplit, hIic, hIoi_eq, ← two_mul]
    have h2 : 2 * (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s * margReal g s)) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s * (2 * margReal g s)) := by
      rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [h2, ← ofReal_integral_eq_lintegral_ofReal hint_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        mul_nonneg (hφ.2.1 s hs.le) (by linarith [hρ.nonneg s]))]
  have hnonneg_x : ∀ x : Vec (m + 1), 0 ≤ φ |x 0| * g x := fun x =>
    mul_nonneg (hφ.2.1 _ (abs_nonneg _)) (hg.density.nonneg x)
  have hint_x : Integrable (fun x : Vec (m + 1) => φ |x 0| * g x) volume := by
    refine ⟨((hφ_meas.comp (measurable_pi_apply 0)).mul hg.density.measurable).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hnonneg_x _)]
    have hcongr : (fun x : Vec (m + 1) => ENNReal.ofReal (φ |x 0| * g x)) =
        fun x => ENNReal.ofReal (φ |x 0|) * ENNReal.ofReal (g x) := by
      funext x; rw [ENNReal.ofReal_mul (hφ.2.1 _ (abs_nonneg _))]
    rw [hcongr, hl, hl_fin_eq]
    exact ENNReal.ofReal_lt_top
  have hl_eq : ENNReal.ofReal (∫ x : Vec (m + 1), φ |x 0| * g x) =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), φ s * (2 * margReal g s)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall hnonneg_x)]
    have hcongr : (fun x : Vec (m + 1) => ENNReal.ofReal (φ |x 0| * g x)) =
        fun x => ENNReal.ofReal (φ |x 0|) * ENNReal.ofReal (g x) := by
      funext x; rw [ENNReal.ofReal_mul (hφ.2.1 _ (abs_nonneg _))]
    rw [hcongr, hl, hl_fin_eq]
  refine ⟨hint_Ioi, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg_x)
    (setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (hφ.2.1 s hs.le) (by linarith [hρ.nonneg s]))).mp hl_eq⟩

/-! ## Section 3: 1D Concave & Convex Approximation Lemmas -/

/-- Secant-slope telescoping identity for piecewise-linear concave approximation on `[0, N/m]`. -/
private def concaveApprox (g : ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  let N := m * m
  let s : ℕ → ℝ := fun k => (m : ℝ) * (g ((k : ℝ) / m) - g (((k - 1 : ℕ) : ℝ) / m))
  (∑ k ∈ Finset.Ico 1 N, (s k - s (k + 1)) * min z ((k : ℝ) / m)) +
    s N * min z ((N : ℝ) / m)

private lemma concaveApprox_eval {g : ℝ → ℝ} (hg0 : g 0 = 0) {m : ℕ} (hm : 1 ≤ m) {z : ℝ}
    (hz : 0 ≤ z) :
    let N := m * m
    (z ≤ (N : ℝ) / m →
      ∃ j : ℕ, j < N ∧ (j : ℝ) / m ≤ z ∧ z ≤ ((j + 1 : ℕ) : ℝ) / m ∧
        concaveApprox g m z =
          g ((j : ℝ) / m) + (m : ℝ) * (g (((j + 1 : ℕ) : ℝ) / m) - g ((j : ℝ) / m)) *
            (z - (j : ℝ) / m)) ∧
    ((N : ℝ) / m ≤ z → concaveApprox g m z = g ((N : ℝ) / m)) := by
  set N := m * m with hN_def
  have hN1 : 1 ≤ N := Nat.mul_le_mul hm hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set s : ℕ → ℝ := fun k => (m : ℝ) * (g ((k : ℝ) / m) - g (((k - 1 : ℕ) : ℝ) / m)) with hs_def
  -- Helper: evaluate concaveApprox at any z ∈ [(j:ℝ)/m, ((j+1):ℝ)/m] for j < N
  have heval_seg : ∀ j < N, (j : ℝ) / m ≤ z → z ≤ ((j + 1 : ℕ) : ℝ) / m →
      concaveApprox g m z =
        g ((j : ℝ) / m) + s (j + 1) * (z - (j : ℝ) / m) := by
    intro j hj hlo hhi
    change (∑ k ∈ Finset.Ico 1 N, (s k - s (k + 1)) * min z ((k : ℝ) / m)) +
        s N * min z ((N : ℝ) / m) = _
    have hsplit : Finset.Ico 1 N = Finset.Ico 1 (j + 1) ∪ Finset.Ico (j + 1) N :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico 1 (j + 1)) (Finset.Ico (j + 1) N) :=
      Finset.Ico_disjoint_Ico_consecutive 1 (j + 1) N
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : (∑ k ∈ Finset.Ico 1 (j + 1), (s k - s (k + 1)) * min z ((k : ℝ) / m)) =
        ∑ k ∈ Finset.Ico 1 (j + 1), (s k - s (k + 1)) * ((k : ℝ) / m) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : (k : ℝ) / m ≤ z := by
        have hk1 : k ≤ j := by simp only [Finset.mem_Ico] at hk; omega
        exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hk1) hm_pos.le) hlo
      rw [min_eq_right hk_le]
    have hpart2 : (∑ k ∈ Finset.Ico (j + 1) N, (s k - s (k + 1)) * min z ((k : ℝ) / m)) +
        s N * min z ((N : ℝ) / m) = s (j + 1) * z := by
      have hminN : min z ((N : ℝ) / m) = z := by
        refine min_eq_left (hhi.trans ?_)
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ N)) hm_pos.le
      rw [hminN]
      have hcongr : (∑ k ∈ Finset.Ico (j + 1) N, (s k - s (k + 1)) * min z ((k : ℝ) / m)) =
          (∑ k ∈ Finset.Ico (j + 1) N, (s k - s (k + 1))) * z := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_ge : z ≤ (k : ℝ) / m := by
          have hk1 : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
          exact hhi.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk1) hm_pos.le)
        rw [min_eq_left hk_ge]
      have hsub_tele : ∀ a b : ℕ, a ≤ b → (∑ k ∈ Finset.Ico a b, (s k - s (k + 1))) = s a - s b := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ b hab ih =>
          rw [Finset.sum_Ico_succ_top hab, ih]; ring
      rw [hcongr, hsub_tele (j + 1) N (by omega : j + 1 ≤ N)]
      ring
    -- Now telescope part 1 by induction on j
    have htele : ∀ r : ℕ,
        (∑ k ∈ Finset.Ico 1 (r + 1), (s k - s (k + 1)) * ((k : ℝ) / m)) =
          g ((r : ℝ) / m) - s (r + 1) * ((r : ℝ) / m) := by
      intro r
      induction r with
      | zero => simp [hg0]
      | succ r ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), ih]
        have hs_r1 : s (r + 1) * (((r + 1 : ℕ) : ℝ) / m - (r : ℝ) / m) =
            g (((r + 1 : ℕ) : ℝ) / m) - g ((r : ℝ) / m) := by
          simp only [hs_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          field_simp [hm_pos.ne']; ring
        linarith
    rw [hpart1, add_assoc, hpart2, htele j]
    ring
  refine ⟨fun hle => ?_, fun hge => ?_⟩
  · by_cases heq : z = (N : ℝ) / m
    · refine ⟨N - 1, by omega, ?_, ?_, ?_⟩
      · rw [heq]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : N - 1 ≤ N)) hm_pos.le
      · rw [heq, Nat.sub_add_cancel hN1]
      · have h1 := heval_seg (N - 1) (by omega)
          (by rw [heq]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : N - 1 ≤ N)) hm_pos.le)
          (by rw [heq, Nat.sub_add_cancel hN1])
        simpa [hs_def, Nat.sub_add_cancel hN1] using h1
    · have hlt : z < (N : ℝ) / m := lt_of_le_of_ne hle heq
      set j : ℕ := Nat.floor (z * m) with hj_def
      have hj_le : (j : ℝ) ≤ z * m := Nat.floor_le (mul_nonneg hz hm_pos.le)
      have hj_lt : z * m < (j : ℝ) + 1 := Nat.lt_floor_add_one (z * m)
      have hjN : j < N := by
        have h1 : (j : ℝ) < N := lt_of_le_of_lt hj_le ((lt_div_iff₀ hm_pos).mp hlt)
        exact_mod_cast h1
      have hlo : (j : ℝ) / m ≤ z := (div_le_iff₀ hm_pos).mpr hj_le
      have hhi : z ≤ ((j + 1 : ℕ) : ℝ) / m := by
        rw [le_div_iff₀ hm_pos]; push_cast; linarith
      refine ⟨j, hjN, hlo, hhi, ?_⟩
      simpa [hs_def] using heval_seg j hjN hlo hhi
  · change (∑ k ∈ Finset.Ico 1 N, (s k - s (k + 1)) * min z ((k : ℝ) / m)) +
        s N * min z ((N : ℝ) / m) = g ((N : ℝ) / m)
    have hminN : min z ((N : ℝ) / m) = (N : ℝ) / m := min_eq_right hge
    have hcongr : (∑ k ∈ Finset.Ico 1 N, (s k - s (k + 1)) * min z ((k : ℝ) / m)) =
        ∑ k ∈ Finset.Ico 1 N, (s k - s (k + 1)) * ((k : ℝ) / m) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : (k : ℝ) / m ≤ z :=
        (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hk).2.le) hm_pos.le).trans hge
      rw [min_eq_right hk_le]
    rw [hcongr, hminN]
    have htele : ∀ r : ℕ,
        (∑ k ∈ Finset.Ico 1 (r + 1), (s k - s (k + 1)) * ((k : ℝ) / m)) +
          s (r + 1) * (((r + 1 : ℕ) : ℝ) / m) =
          g (((r + 1 : ℕ) : ℝ) / m) := by
      intro r
      induction r with
      | zero =>
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add, hs_def, Nat.sub_self,
          Nat.cast_zero, zero_div, hg0, sub_zero, zero_add, Nat.cast_one]
        field_simp [hm_pos.ne']
      | succ r ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
        have hs_r2 : s (r + 2) * (((r + 2 : ℕ) : ℝ) / m - ((r + 1 : ℕ) : ℝ) / m) =
            g (((r + 2 : ℕ) : ℝ) / m) - g (((r + 1 : ℕ) : ℝ) / m) := by
          simp only [hs_def, show r + 2 - 1 = r + 1 by omega, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
          field_simp [hm_pos.ne']; ring
        linarith
    have := htele (N - 1)
    rwa [Nat.sub_add_cancel hN1] at this

/-- Concave approximation integral comparison: if `a₁ ∫ min(t^p, c) f₁ ≤ a₂ ∫ min(t^p, c) f₂`
for all `c ≥ 0`, then `a₁ ∫ g(t^p) f₁ ≤ a₂ ∫ g(t^p) f₂` for any continuous concave nondecreasing
`g` on `[0, ∞)` with `g 0 = 0`. -/
private lemma concave_approx_order {g f₁ f₂ : ℝ → ℝ} {p a₁ a₂ : ℝ}
    (hg_conc : ConcaveOn ℝ (Ici 0) g) (hg_cont : ContinuousOn g (Ici 0))
    (hg_mono : MonotoneOn g (Ici 0)) (hg0 : g 0 = 0)
    (hp : 0 < p) (_ha₁ : 0 ≤ a₁) (_ha₂ : 0 ≤ a₂)
    (hf₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f₁ t) (hf₂_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f₂ t)
    (hf₁_meas : AEStronglyMeasurable f₁ (volume.restrict (Ioi 0)))
    (hf₂_meas : AEStronglyMeasurable f₂ (volume.restrict (Ioi 0)))
    (hint₁ : IntegrableOn (fun t => g (t ^ p) * f₁ t) (Ioi 0))
    (hint₂ : IntegrableOn (fun t => g (t ^ p) * f₂ t) (Ioi 0))
    (hmin : ∀ c : ℝ, 0 ≤ c →
      a₁ * (∫ t in Ioi (0 : ℝ), min (t ^ p) c * f₁ t) ≤
        a₂ * (∫ t in Ioi (0 : ℝ), min (t ^ p) c * f₂ t))
    (hint_min₁ : ∀ c : ℝ, 0 ≤ c → IntegrableOn (fun t => min (t ^ p) c * f₁ t) (Ioi 0))
    (hint_min₂ : ∀ c : ℝ, 0 ≤ c → IntegrableOn (fun t => min (t ^ p) c * f₂ t) (Ioi 0)) :
    a₁ * (∫ t in Ioi (0 : ℝ), g (t ^ p) * f₁ t) ≤
      a₂ * (∫ t in Ioi (0 : ℝ), g (t ^ p) * f₂ t) := by
  have hg_nn : ∀ z ≥ 0, 0 ≤ g z := fun z hz => by
    rw [← hg0]; exact hg_mono Set.self_mem_Ici hz hz
  -- For each m ≥ 1, concaveApprox g m satisfies:
  -- (1) 0 ≤ concaveApprox g m z ≤ g z for all z ≥ 0
  -- (2) a₁ ∫ concaveApprox g m (t^p) f₁ ≤ a₂ ∫ concaveApprox g m (t^p) f₂
  -- (3) concaveApprox g m z → g z as m → ∞ for every z ≥ 0
  have hbound : ∀ (m : ℕ), 1 ≤ m → ∀ z ≥ 0,
      0 ≤ concaveApprox g m z ∧ concaveApprox g m z ≤ g z := by
    intro m hm z hz
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have ⟨h1, h2⟩ := concaveApprox_eval hg0 hm hz
    by_cases hle : z ≤ ((m * m : ℕ) : ℝ) / m
    · obtain ⟨j, hjN, hlo, hhi, heq⟩ := h1 hle
      rw [heq]
      set a : ℝ := (j : ℝ) / m
      set b : ℝ := ((j + 1 : ℕ) : ℝ) / m
      have hab : b - a = 1 / m := by
        simp only [a, b, Nat.cast_add, Nat.cast_one]; field_simp [hm_pos.ne']; ring
      set θ : ℝ := (z - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) (by rw [hab]; positivity)
      have hθ1 : θ ≤ 1 := (div_le_one (by rw [hab]; positivity)).mpr (sub_le_sub_right hhi a)
      have hz_eq : (1 - θ) * a + θ * b = z := by
        simp only [θ]; field_simp [show b - a ≠ 0 by rw [hab]; positivity]; ring
      have hlin : g a + (m : ℝ) * (g b - g a) * (z - a) = (1 - θ) * g a + θ * g b := by
        simp only [θ, hab]; field_simp [hm_pos.ne']; ring
      rw [hlin]
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg j) hm_pos.le
      have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hm_pos.le
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (hg_nn a ha0))
        (mul_nonneg hθ0 (hg_nn b hb0)), ?_⟩
      have hconc := hg_conc.2 ha0 hb0 (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
      simp only [smul_eq_mul] at hconc
      rwa [hz_eq] at hconc
    · push Not at hle
      rw [h2 hle.le]
      exact ⟨hg_nn _ (div_nonneg (Nat.cast_nonneg _) hm_pos.le),
        hg_mono (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hz hle.le⟩
  have hineq_m : ∀ (m : ℕ), 1 ≤ m →
      a₁ * (∫ t in Ioi (0 : ℝ), concaveApprox g m (t ^ p) * f₁ t) ≤
        a₂ * (∫ t in Ioi (0 : ℝ), concaveApprox g m (t ^ p) * f₂ t) := by
    intro m hm
    set N := m * m with hN_def
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    set s : ℕ → ℝ := fun k => (m : ℝ) * (g ((k : ℝ) / m) - g (((k - 1 : ℕ) : ℝ) / m)) with hs_def
    have hsN_nn : 0 ≤ s N := by
      refine mul_nonneg hm_pos.le (sub_nonneg.mpr ?_)
      exact hg_mono (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
        (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hm_pos.le)
    have hdiff_nn : ∀ k ∈ Finset.Ico 1 N, 0 ≤ s k - s (k + 1) := fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      -- midpoint concavity: (1/2) g((k-1)/m) + (1/2) g((k+1)/m) ≤ g(k/m)
      have ha : 0 ≤ (((k - 1 : ℕ) : ℝ) / m) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
      have hb : 0 ≤ (((k + 1 : ℕ) : ℝ) / m) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
      have hmid := hg_conc.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      have hmid_pt : (1 / 2 : ℝ) • (((k - 1 : ℕ) : ℝ) / m) +
          (1 / 2 : ℝ) • (((k + 1 : ℕ) : ℝ) / m) = (k : ℝ) / m := by
        simp only [smul_eq_mul, Nat.cast_sub hk1, Nat.cast_add, Nat.cast_one]
        field_simp [hm_pos.ne']; ring
      rw [hmid_pt] at hmid
      simp only [smul_eq_mul] at hmid
      simp only [hs_def, Nat.add_sub_cancel]
      nlinarith
    have hexpand : ∀ (f : ℝ → ℝ),
        (∀ c ≥ 0, IntegrableOn (fun t => min (t ^ p) c * f t) (Ioi 0)) →
        (∫ t in Ioi (0 : ℝ), concaveApprox g m (t ^ p) * f t) =
          (∑ k ∈ Finset.Ico 1 N, (s k - s (k + 1)) *
            ∫ t in Ioi (0 : ℝ), min (t ^ p) ((k : ℝ) / m) * f t) +
          s N * ∫ t in Ioi (0 : ℝ), min (t ^ p) ((N : ℝ) / m) * f t := by
      intro f hint_f
      have heq : (fun t => concaveApprox g m (t ^ p) * f t) =
          (fun t => (∑ k ∈ Finset.Ico 1 N, (s k - s (k + 1)) * (min (t ^ p) ((k : ℝ) / m) * f t)) +
            s N * (min (t ^ p) ((N : ℝ) / m) * f t)) := by
        funext t
        change ((∑ k ∈ Finset.Ico 1 N, (s k - s (k + 1)) * min (t ^ p) ((k : ℝ) / m)) +
            s N * min (t ^ p) ((N : ℝ) / m)) * f t = _
        simp only [add_mul, Finset.sum_mul, mul_assoc]
      rw [heq, integral_add
        (integrable_finsetSum _ fun k _ =>
          (hint_f _ (div_nonneg (Nat.cast_nonneg k) hm_pos.le)).const_mul _)
        ((hint_f _ (div_nonneg (Nat.cast_nonneg N) hm_pos.le)).const_mul _),
        integral_finsetSum _ fun k _ =>
          (hint_f _ (div_nonneg (Nat.cast_nonneg k) hm_pos.le)).const_mul _,
        integral_const_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [hexpand f₁ hint_min₁, hexpand f₂ hint_min₂, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun k hk => ?_) ?_
    · calc a₁ * ((s k - s (k + 1)) * ∫ t in Ioi 0, min (t ^ p) ((k : ℝ) / m) * f₁ t)
          = (s k - s (k + 1)) * (a₁ * ∫ t in Ioi 0, min (t ^ p) ((k : ℝ) / m) * f₁ t) := by ring
        _ ≤ (s k - s (k + 1)) * (a₂ * ∫ t in Ioi 0, min (t ^ p) ((k : ℝ) / m) * f₂ t) :=
            mul_le_mul_of_nonneg_left (hmin _ (div_nonneg (Nat.cast_nonneg k) hm_pos.le))
              (hdiff_nn k hk)
        _ = a₂ * ((s k - s (k + 1)) * ∫ t in Ioi 0, min (t ^ p) ((k : ℝ) / m) * f₂ t) := by ring
    · calc a₁ * (s N * ∫ t in Ioi 0, min (t ^ p) ((N : ℝ) / m) * f₁ t)
          = s N * (a₁ * ∫ t in Ioi 0, min (t ^ p) ((N : ℝ) / m) * f₁ t) := by ring
        _ ≤ s N * (a₂ * ∫ t in Ioi 0, min (t ^ p) ((N : ℝ) / m) * f₂ t) :=
            mul_le_mul_of_nonneg_left (hmin _ (div_nonneg (Nat.cast_nonneg N) hm_pos.le)) hsN_nn
        _ = a₂ * (s N * ∫ t in Ioi 0, min (t ^ p) ((N : ℝ) / m) * f₂ t) := by ring
  -- Pointwise convergence: concaveApprox g (m + 1) z → g z for every z ≥ 0
  have htend_pt : ∀ z ≥ 0, Tendsto (fun m : ℕ => concaveApprox g (m + 1) z) atTop (𝓝 (g z)) := by
    intro z hz
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_z : ContinuousWithinAt g (Ici 0) z := hg_cont z hz
    rw [Metric.continuousWithinAt_iff] at hcont_z
    obtain ⟨δ, hδ, hδ_ball⟩ := hcont_z ε hε
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt z
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 / δ)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    set n := m + 1
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hz_le : z ≤ ((n * n : ℕ) : ℝ) / n := by
      have h1 : ((n * n : ℕ) : ℝ) / n = (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']
      rw [h1]
      have hm1 : (M₁ : ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left _ _) hm)
      have hmn : (m : ℝ) < n := by exact_mod_cast (Nat.lt_succ_self m)
      linarith
    obtain ⟨j, _, hlo, hhi, heq⟩ := (concaveApprox_eval hg0 hn1 hz).1 hz_le
    have hstep : 1 / (n : ℝ) < δ := by
      have h1 : 1 / δ < (M₂ : ℝ) := hM₂
      have h2 : (M₂ : ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_right _ _) hm)
      have h3 : (m : ℝ) < n := by exact_mod_cast (Nat.lt_succ_self m)
      rw [div_lt_iff₀ hn_pos]
      have h4 := (div_lt_iff₀ hδ).mp (lt_trans h1 (lt_of_le_of_lt h2 h3))
      linarith
    have hba : ((j + 1 : ℕ) : ℝ) / n - (j : ℝ) / n = 1 / n := by
      push_cast; field_simp [hn_pos.ne']; ring
    have ha_dist : dist ((j : ℝ) / n) z < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
      linarith
    have hb_dist : dist (((j + 1 : ℕ) : ℝ) / n) z < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hhi)]
      linarith
    have hga : dist (g ((j : ℝ) / n)) (g z) < ε :=
      hδ_ball (div_nonneg (Nat.cast_nonneg j) hn_pos.le) ha_dist
    have hmono_lo : g ((j : ℝ) / n) ≤ concaveApprox g n z := by
      rw [heq]
      have hgm : 0 ≤ g (((j + 1 : ℕ) : ℝ) / n) - g ((j : ℝ) / n) :=
        sub_nonneg.mpr (hg_mono (div_nonneg (Nat.cast_nonneg j) hn_pos.le)
          (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn_pos.le))
      have hprod : 0 ≤ (n : ℝ) * (g (((j + 1 : ℕ) : ℝ) / n) - g ((j : ℝ) / n)) * (z - (j : ℝ) / n) :=
        mul_nonneg (mul_nonneg hn_pos.le hgm) (sub_nonneg.mpr hlo)
      linarith
    have hmono_hi : concaveApprox g n z ≤ g z := (hbound n hn1 z hz).2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmono_hi), neg_sub]
    rw [Real.dist_eq] at hga
    have hga' : g z - g ((j : ℝ) / n) < ε := by linarith [neg_le_abs (g ((j : ℝ) / n) - g z)]
    linarith
  -- Dominated convergence for both f₁ and f₂
  have hdct : ∀ (f : ℝ → ℝ), (∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) →
      AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
      IntegrableOn (fun t => g (t ^ p) * f t) (Ioi 0) →
      Tendsto (fun m : ℕ => ∫ t in Ioi (0 : ℝ), concaveApprox g (m + 1) (t ^ p) * f t) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), g (t ^ p) * f t)) := by
    intro f hf_nn hf_meas hint_f
    refine tendsto_integral_of_dominated_convergence (fun t => g (t ^ p) * f t) ?_ hint_f ?_ ?_
    · intro m
      have hcont : Continuous (fun t : ℝ => concaveApprox g (m + 1) (t ^ p)) := by
        unfold concaveApprox
        have hpow : Continuous (fun t : ℝ => t ^ p) :=
          continuous_id.rpow_const (fun _ => Or.inr hp.le)
        refine Continuous.add ?_ (continuous_const.mul (hpow.min continuous_const))
        exact Finset.induction_on (Finset.Ico 1 ((m + 1) * (m + 1))) (by simp [continuous_const])
          (fun a s ha ih => by
            simp only [Finset.sum_insert ha]
            exact (continuous_const.mul (hpow.min continuous_const)).add ih)
      exact hcont.aestronglyMeasurable.mul hf_meas
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htp : 0 ≤ t ^ p := Real.rpow_nonneg (le_of_lt ht) p
      have hb := hbound (m + 1) (by omega) (t ^ p) htp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (hf_nn t ht))]
      exact mul_le_mul_of_nonneg_right hb.2 (hf_nn t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (htend_pt (t ^ p) (Real.rpow_nonneg (le_of_lt ht) p)).mul_const (f t)
  exact le_of_tendsto_of_tendsto ((hdct f₁ hf₁_nn hf₁_meas hint₁).const_mul a₁)
    ((hdct f₂ hf₂_nn hf₂_meas hint₂).const_mul a₂)
    (Filter.Eventually.of_forall fun m => hineq_m (m + 1) (by omega))

/-- Tail formula for `∫ min (t^k) c * f t` and `∫ t^k * f t` on `Ioi 0`. -/
private lemma integral_min_pow_eq_tail {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) (hf_int : IntegrableOn f (Ioi 0))
    {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun t => min (t ^ k) c * f t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), min (t ^ k) c * f t) =
      ∫ u in Ioo (0 : ℝ) (c ^ ((k : ℝ)⁻¹)), (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set R : ℝ := c ^ ((k : ℝ)⁻¹) with hR_def
  have hR_nn : 0 ≤ R := Real.rpow_nonneg hc _
  have hR_pow : R ^ k = c := by
    rw [hR_def]; exact Real.rpow_inv_natCast_pow hc (by omega)
  have hint : IntegrableOn (fun t => min (t ^ k) c * f t) (Ioi 0) := by
    refine (hf_int.const_mul c).mono'
      ((((continuous_pow k).min continuous_const).aestronglyMeasurable).mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hmin_nn : 0 ≤ min (t ^ k) c := le_min (pow_nonneg (le_of_lt ht) k) hc
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmin_nn (hf_nn t ht))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hf_nn t ht)
  refine ⟨hint, ?_⟩
  -- Use Tonelli in ENNReal
  have hmin_int : ∀ t > 0, min (t ^ k) c =
      ∫ u in Ioo (0 : ℝ) (min t R), (k : ℝ) * u ^ (k - 1) := fun t ht => by
    have hm_nn : 0 ≤ min t R := le_min ht.le hR_nn
    have hderiv : ∀ u ∈ uIcc 0 (min t R),
        HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * u ^ (k - 1)) u := fun u _ =>
      hasDerivAt_pow k u
    have hcont : IntervalIntegrable (fun u : ℝ => (k : ℝ) * u ^ (k - 1)) volume 0 (min t R) :=
      (continuous_const.mul (continuous_pow (k - 1))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
    rw [zero_pow (by omega : k ≠ 0), sub_zero] at hftc
    rw [intervalIntegral.integral_of_le hm_nn, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc]
    rcases le_total t R with htr | hrt
    · rw [min_eq_left htr, min_eq_left]
      calc t ^ k ≤ R ^ k := pow_le_pow_left₀ ht.le htr k
        _ = c := hR_pow
    · rw [min_eq_right hrt, hR_pow, min_eq_right]
      calc c = R ^ k := hR_pow.symm
        _ ≤ t ^ k := pow_le_pow_left₀ hR_nn hrt k
  -- Tonelli on (Ioi 0) × (Ioo 0 R)
  have hf_meas_ae : ∃ f' : ℝ → ℝ, Measurable f' ∧ (∀ t, 0 ≤ f' t) ∧
      f =ᵐ[volume.restrict (Ioi 0)] f' := by
    refine ⟨fun t => max (hf_int.aestronglyMeasurable.mk f t) 0,
      hf_int.aestronglyMeasurable.measurable_mk.max measurable_const,
      fun t => le_max_right _ _, ?_⟩
    filter_upwards [hf_int.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with t ht hti
    rw [ht, max_eq_left (by rw [← ht]; exact hf_nn t hti)]
  obtain ⟨f', hf'_meas, hf'_nn, hf_eq⟩ := hf_meas_ae
  have hl_lhs : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), min (t ^ k) c * f t) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (min (t ^ k) c) * ENNReal.ofReal (f' t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (le_min (pow_nonneg ht.le k) hc) (hf_nn t ht))]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_eq, ae_restrict_mem measurableSet_Ioi] with t ht hti
    rw [ht, ENNReal.ofReal_mul (le_min (pow_nonneg hti.le k) hc)]
  have htonelli : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (min (t ^ k) c) * ENNReal.ofReal (f' t)) =
      ∫⁻ u in Ioo (0 : ℝ) R,
        ENNReal.ofReal ((k : ℝ) * u ^ (k - 1)) * ∫⁻ t in Ioi u, ENNReal.ofReal (f' t) := by
    have hstep1 : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (min (t ^ k) c) * ENNReal.ofReal (f' t)) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) R,
          ((Ioo (0 : ℝ) t).indicator (fun u => ENNReal.ofReal ((k : ℝ) * u ^ (k - 1))) u *
            ENNReal.ofReal (f' t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hmin_int t ht]
      have hki : IntegrableOn (fun u : ℝ => (k : ℝ) * u ^ (k - 1)) (Ioo 0 (min t R)) :=
        (continuous_const.mul (continuous_pow (k - 1))).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [ofReal_integral_eq_lintegral_ofReal hki
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => mul_nonneg hk_pos.le (pow_nonneg hu.1.le _))]
      have hfm : Measurable ((Ioo (0 : ℝ) t).indicator (fun u : ℝ => ENNReal.ofReal ((k : ℝ) * u ^ (k - 1)))) :=
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_id.pow_const (k - 1)))).indicator measurableSet_Ioo
      rw [lintegral_mul_const (ENNReal.ofReal (f' t)) hfm]
      congr 1
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Ioo_inter_Ioo, max_self, min_comm]
    rw [hstep1]
    have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
        (Ioo (0 : ℝ) p.1).indicator (fun u => ENNReal.ofReal ((k : ℝ) * u ^ (k - 1))) p.2 *
          ENNReal.ofReal (f' p.1)) := by
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have heq : (fun p : ℝ × ℝ =>
          (Ioo (0 : ℝ) p.1).indicator (fun u => ENNReal.ofReal ((k : ℝ) * u ^ (k - 1))) p.2 *
            ENNReal.ofReal (f' p.1)) =
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
            (fun p => ENNReal.ofReal ((k : ℝ) * p.2 ^ (k - 1)) * ENNReal.ofReal (f' p.1)) := by
        funext ⟨t, u⟩
        by_cases h : 0 < u ∧ u < t <;> simp [h]
      rw [heq]
      exact ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_snd.pow_const (k - 1)))).mul
        (ENNReal.measurable_ofReal.comp (hf'_meas.comp measurable_fst))).indicator hset
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        (Ioo (0 : ℝ) t).indicator (fun v => ENNReal.ofReal ((k : ℝ) * v ^ (k - 1))) u *
          ENNReal.ofReal (f' t) =
        (Ioi u).indicator (fun t => ENNReal.ofReal ((k : ℝ) * u ^ (k - 1)) *
          ENNReal.ofReal (f' t)) t := fun t _ => by
      by_cases hut : u < t
      · simp [Set.mem_Ioo, hu.1, hut, Set.mem_Ioi]
      · simp [Set.mem_Ioo, hut, Set.mem_Ioi]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hu.1.le]
    exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hf'_meas)
  have htail_eq : ∀ u ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal ((k : ℝ) * u ^ (k - 1)) * (∫⁻ t in Ioi u, ENNReal.ofReal (f' t)) =
        ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s) := fun u hu => by
    have hf_u : IntegrableOn f (Ioi u) := hf_int.mono_set (Ioi_subset_Ioi hu.1.le)
    have h1 : (∫⁻ t in Ioi u, ENNReal.ofReal (f' t)) = ENNReal.ofReal (∫ s in Ioi u, f s) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_u
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hf_nn s (lt_trans hu.1 hs))]
      exact (lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hu.1.le) hf_eq).mono
        fun s hs => by rw [hs])).symm
    rw [h1, ← ENNReal.ofReal_mul (mul_nonneg hk_pos.le (pow_nonneg hu.1.le _))]
  have hS_int : IntegrableOn (fun u => (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s) (Ioo 0 R) := by
    have hS_anti_all : Antitone (fun u : ℝ => ∫ s in Ioi (max u 0), f s) := fun a b hab =>
      setIntegral_mono_set (hf_int.mono_set (Ioi_subset_Ioi (le_max_right a 0)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hf_nn s (lt_of_le_of_lt (le_max_right a 0) hs))
        (Eventually.of_forall (Ioi_subset_Ioi (max_le_max_right 0 hab)))
    have hS_meas : AEStronglyMeasurable (fun u => ∫ s in Ioi u, f s) (volume.restrict (Ioo 0 R)) := by
      refine hS_anti_all.measurable.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [max_eq_left hu.1.le]
    have hS_bdd : ∀ u ∈ Ioo (0 : ℝ) R, ‖(k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s‖ ≤
        (k : ℝ) * R ^ (k - 1) * ∫ s in Ioi (0 : ℝ), f s := fun u hu => by
      have h1 : 0 ≤ ∫ s in Ioi u, f s :=
        setIntegral_nonneg measurableSet_Ioi fun s hs => hf_nn s (lt_trans hu.1 hs)
      have h2 : (∫ s in Ioi u, f s) ≤ ∫ s in Ioi (0 : ℝ), f s :=
        setIntegral_mono_set hf_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hf_nn s hs)
          (Eventually.of_forall (Ioi_subset_Ioi hu.1.le))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hk_pos.le (pow_nonneg hu.1.le _)) h1)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2.le _) hk_pos.le)
        h2 h1 (mul_nonneg hk_pos.le (pow_nonneg hR_nn _))
    exact (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      (((continuous_const.mul (continuous_pow (k - 1))).aestronglyMeasurable).mul hS_meas)
      (ae_restrict_of_forall_mem measurableSet_Ioo hS_bdd)
  have hofReal_eq : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), min (t ^ k) c * f t) =
      ENNReal.ofReal (∫ u in Ioo (0 : ℝ) R, (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s) := by
    rw [hl_lhs, htonelli, setLIntegral_congr_fun measurableSet_Ioo htail_eq,
      ← ofReal_integral_eq_lintegral_ofReal hS_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
          mul_nonneg (mul_nonneg hk_pos.le (pow_nonneg hu.1.le _))
            (setIntegral_nonneg measurableSet_Ioi fun s hs => hf_nn s (lt_trans hu.1 hs)))]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (le_min (pow_nonneg ht.le k) hc) (hf_nn t ht))
    (setIntegral_nonneg measurableSet_Ioo fun u hu =>
      mul_nonneg (mul_nonneg hk_pos.le (pow_nonneg hu.1.le _))
        (setIntegral_nonneg measurableSet_Ioi fun s hs => hf_nn s (lt_trans hu.1 hs)))).mp hofReal_eq

/-- Full moment formula `∫ t^k * f t = ∫ k * u^(k-1) * S(u)` on `Ioi 0`. -/
private lemma integral_pow_eq_tail {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) (hf_int : IntegrableOn f (Ioi 0))
    (hf_pow : IntegrableOn (fun t => t ^ k * f t) (Ioi 0)) :
    IntegrableOn (fun u => (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ k * f t) =
      ∫ u in Ioi (0 : ℝ), (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- Take c = m^k as m → ∞ in `integral_min_pow_eq_tail` using monotone convergence
  have hS_anti_all : Antitone (fun u : ℝ => ∫ s in Ioi (max u 0), f s) := fun a b hab =>
    setIntegral_mono_set (hf_int.mono_set (Ioi_subset_Ioi (le_max_right a 0)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hf_nn s (lt_of_le_of_lt (le_max_right a 0) hs))
      (Eventually.of_forall (Ioi_subset_Ioi (max_le_max_right 0 hab)))
  have hS_meas : AEStronglyMeasurable (fun u => (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s)
      (volume.restrict (Ioi 0)) := by
    have hS_eq : (fun u : ℝ => ∫ s in Ioi (max u 0), f s) =ᵐ[volume.restrict (Ioi 0)]
        (fun u : ℝ => ∫ s in Ioi u, f s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [max_eq_left (le_of_lt hu)]
    exact ((continuous_const.mul (continuous_pow (k - 1))).aestronglyMeasurable).mul
      (hS_anti_all.measurable.aestronglyMeasurable.congr hS_eq)
  have hS_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s := fun u hu =>
    mul_nonneg (mul_nonneg hk_pos.le (pow_nonneg hu.le _))
      (setIntegral_nonneg measurableSet_Ioi fun s hs => hf_nn s (lt_trans hu hs))
  -- Compute lintegral of the RHS via monotone convergence on Ioo 0 m
  have hl_rhs : (∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t ^ k * f t) := by
    have hlim_rhs : Tendsto (fun m : ℕ =>
        ∫⁻ u in Ioo (0 : ℝ) (m : ℝ),
          ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s))
        atTop (𝓝 (∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s))) := by
      have h1 : ∀ m : ℕ, (∫⁻ u in Ioo (0 : ℝ) (m : ℝ),
            ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s)) =
          ∫⁻ u in Ioi (0 : ℝ), (Ioo (0 : ℝ) (m : ℝ)).indicator
            (fun u => ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s)) u := fun m => by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
      simp_rw [h1]
      refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
      · intro m
        exact (ENNReal.measurable_ofReal.comp_aemeasurable hS_meas.aemeasurable).indicator
          measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ a b hab
        dsimp only
        by_cases ha : u ∈ Ioo (0 : ℝ) (a : ℝ)
        · have hb : u ∈ Ioo (0 : ℝ) (b : ℝ) := ⟨ha.1, lt_of_lt_of_le ha.2 (Nat.cast_le.mpr hab)⟩
          rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
        · rw [Set.indicator_of_notMem ha]; exact bot_le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (Nat.ceil u)] with m hm
        have hlt : u < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil u) (Nat.cast_lt.mpr hm)
        exact (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hu, hlt⟩)
          (fun u => ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s))).symm
    have hlim_lhs : Tendsto (fun m : ℕ =>
        ∫ t in Ioi (0 : ℝ), min (t ^ k) ((m : ℝ) ^ k) * f t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), t ^ k * f t)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => t ^ k * f t) ?_ hf_pow ?_ ?_
      · intro m
        exact (((continuous_pow k).min continuous_const).aestronglyMeasurable).mul
          hf_int.aestronglyMeasurable
      · intro m
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (pow_nonneg ht.le k)
          (pow_nonneg (Nat.cast_nonneg m) k)) (hf_nn t ht))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hf_nn t ht)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil t)] with m hm
        have hle : t ≤ (m : ℝ) := le_trans (Nat.le_ceil t) (Nat.cast_le.mpr hm)
        rw [min_eq_left (pow_le_pow_left₀ ht.le hle k)]
    have hstep : ∀ m : ℕ,
        (∫⁻ u in Ioo (0 : ℝ) (m : ℝ),
          ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s)) =
        ENNReal.ofReal (∫ t in Ioi (0 : ℝ), min (t ^ k) ((m : ℝ) ^ k) * f t) := fun m => by
      have hm_pow := integral_min_pow_eq_tail hk hf_nn hf_int (pow_nonneg (Nat.cast_nonneg m) k)
      have hr : ((m : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = (m : ℝ) :=
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) (by omega)
      rw [hr] at hm_pow
      rw [hm_pow.2, ofReal_integral_eq_lintegral_ofReal]
      · have hS_int_m : IntegrableOn (fun u => (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s)
            (Ioo 0 (m : ℝ)) := by
          refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) :
            IntegrableOn (fun _ : ℝ => (k : ℝ) * (m : ℝ) ^ (k - 1) * ∫ s in Ioi (0 : ℝ), f s)
              (Ioo 0 (m : ℝ))).mono' (hS_meas.mono_set Ioo_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have h1 : 0 ≤ ∫ s in Ioi u, f s :=
            setIntegral_nonneg measurableSet_Ioi fun s hs => hf_nn s (lt_trans hu.1 hs)
          have h2 : (∫ s in Ioi u, f s) ≤ ∫ s in Ioi (0 : ℝ), f s :=
            setIntegral_mono_set hf_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hf_nn s hs)
              (Eventually.of_forall (Ioi_subset_Ioi hu.1.le))
          rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn u hu.1)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2.le _) hk_pos.le)
            h2 h1 (mul_nonneg hk_pos.le (pow_nonneg (Nat.cast_nonneg m) _))
        exact hS_int_m
      · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => hS_nn u hu.1
    exact tendsto_nhds_unique hlim_rhs
      ((ENNReal.continuous_ofReal.tendsto _).comp hlim_lhs |>.congr fun m => (hstep m).symm)
  have hS_int : IntegrableOn (fun u => (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s) (Ioi 0) := by
    refine ⟨hS_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (∫⁻ u in Ioi (0 : ℝ), ‖(k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s‖ₑ) =
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun u hu => Real.eNorm_eq_ofReal (hS_nn u hu)
    rw [hcongr, hl_rhs]
    exact ENNReal.ofReal_lt_top
  refine ⟨hS_int, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hS_int
    (ae_restrict_of_forall_mem measurableSet_Ioi hS_nn)
  rw [hl_rhs] at h1
  exact ((ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi hS_nn)
    (setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (pow_nonneg ht.le k) (hf_nn t ht))).mp h1).symm

/-- Single-crossing tail comparison together with the full weighted `k`-th moment inequality
`a₁ ∫ t^k f₁ ≤ a₂ ∫ t^k f₂` (`hmom`, for `1 ≤ k`, `0 ≤ a₁, a₂`, and nonnegative integrable `f₁, f₂`
with integrable `k`-th moments) gives `a₁ ∫ min(t^k, c) f₁ ≤ a₂ ∫ min(t^k, c) f₂` for all `c ≥ 0`. -/
private lemma tail_crossing_min_le {f₁ f₂ : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) {a₁ a₂ : ℝ}
    (_ha₁ : 0 ≤ a₁) (_ha₂ : 0 ≤ a₂)
    (hf₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f₁ t) (hf₂_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f₂ t)
    (hf₁_int : IntegrableOn f₁ (Ioi 0)) (hf₂_int : IntegrableOn f₂ (Ioi 0))
    (hf₁_pow : IntegrableOn (fun t => t ^ k * f₁ t) (Ioi 0))
    (hf₂_pow : IntegrableOn (fun t => t ^ k * f₂ t) (Ioi 0))
    (hcross : ∃ t₀ ≥ (0 : ℝ),
      (∀ u ∈ Ioo 0 t₀, a₁ * (∫ s in Ioi u, f₁ s) ≤ a₂ * (∫ s in Ioi u, f₂ s)) ∧
      (∀ u ∈ Ioi t₀, a₂ * (∫ s in Ioi u, f₂ s) ≤ a₁ * (∫ s in Ioi u, f₁ s)))
    (hmom : a₁ * (∫ t in Ioi (0 : ℝ), t ^ k * f₁ t) ≤ a₂ * (∫ t in Ioi (0 : ℝ), t ^ k * f₂ t))
    {c : ℝ} (hc : 0 ≤ c) :
    a₁ * (∫ t in Ioi (0 : ℝ), min (t ^ k) c * f₁ t) ≤
      a₂ * (∫ t in Ioi (0 : ℝ), min (t ^ k) c * f₂ t) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨t₀, ht₀, hlo, hhi⟩ := hcross
  rw [(integral_min_pow_eq_tail hk hf₁_nn hf₁_int hc).2,
    (integral_min_pow_eq_tail hk hf₂_nn hf₂_int hc).2]
  have ⟨hS₁_int, hS₁_eq⟩ := integral_pow_eq_tail hk hf₁_nn hf₁_int hf₁_pow
  have ⟨hS₂_int, hS₂_eq⟩ := integral_pow_eq_tail hk hf₂_nn hf₂_int hf₂_pow
  set R : ℝ := c ^ ((k : ℝ)⁻¹)
  have hR_nn : 0 ≤ R := Real.rpow_nonneg hc _
  rcases le_or_gt R t₀ with hRt | htR
  · -- Case R ≤ t₀: integrand is ≤ on all of Ioo 0 R
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on (hS₁_int.mono_set Ioo_subset_Ioi_self |>.const_mul a₁)
      (hS₂_int.mono_set Ioo_subset_Ioi_self |>.const_mul a₂) measurableSet_Ioo fun u hu => ?_
    have h1 : a₁ * (∫ s in Ioi u, f₁ s) ≤ a₂ * (∫ s in Ioi u, f₂ s) :=
      hlo u ⟨hu.1, lt_of_lt_of_le hu.2 hRt⟩
    have hku : 0 ≤ (k : ℝ) * u ^ (k - 1) := mul_nonneg hk_pos.le (pow_nonneg hu.1.le _)
    calc a₁ * ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f₁ s)
        = (k : ℝ) * u ^ (k - 1) * (a₁ * ∫ s in Ioi u, f₁ s) := by ring
      _ ≤ (k : ℝ) * u ^ (k - 1) * (a₂ * ∫ s in Ioi u, f₂ s) :=
          mul_le_mul_of_nonneg_left h1 hku
      _ = a₂ * ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f₂ s) := by ring
  · -- Case t₀ < R: split Ioi 0 = Ioc 0 R ∪ Ioi R
    have hsplit : ∀ (S : ℝ → ℝ), IntegrableOn S (Ioi 0) →
        (∫ u in Ioo (0 : ℝ) R, S u) = (∫ u in Ioi (0 : ℝ), S u) - (∫ u in Ioi R, S u) := by
      intro S hSi
      have hu : Ioc (0 : ℝ) R ∪ Ioi R = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hR_nn
      have hd : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := Set.Ioc_disjoint_Ioi_same
      rw [← integral_Ioc_eq_integral_Ioo]
      have hadd := setIntegral_union hd measurableSet_Ioi
        (hSi.mono_set Ioc_subset_Ioi_self) (hSi.mono_set (Ioi_subset_Ioi hR_nn))
      rw [hu] at hadd
      linarith
    rw [hsplit _ hS₁_int, hsplit _ hS₂_int, mul_sub, mul_sub]
    have htail : a₂ * (∫ u in Ioi R, (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f₂ s) ≤
        a₁ * (∫ u in Ioi R, (k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f₁ s) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (hS₂_int.mono_set (Ioi_subset_Ioi hR_nn) |>.const_mul a₂)
        (hS₁_int.mono_set (Ioi_subset_Ioi hR_nn) |>.const_mul a₁) measurableSet_Ioi fun u hu => ?_
      have h1 := hhi u (lt_trans htR hu)
      have hu0 : 0 ≤ u := le_trans hR_nn hu.le
      have hku : 0 ≤ (k : ℝ) * u ^ (k - 1) := mul_nonneg hk_pos.le (pow_nonneg hu0 _)
      calc a₂ * ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f₂ s)
          = (k : ℝ) * u ^ (k - 1) * (a₂ * ∫ s in Ioi u, f₂ s) := by ring
        _ ≤ (k : ℝ) * u ^ (k - 1) * (a₁ * ∫ s in Ioi u, f₁ s) :=
            mul_le_mul_of_nonneg_left h1 hku
        _ = a₁ * ((k : ℝ) * u ^ (k - 1) * ∫ s in Ioi u, f₁ s) := by ring
    rw [hS₁_eq, hS₂_eq] at hmom
    linarith

/-! ## Section 3b: Convex approximation on `(-∞, 0)` and Size-Biased Order (Step 5) -/

/-- Piecewise-linear lower approximation of a convex nondecreasing function `w` on `(-∞, 0)`. -/
private def convexApproxIio (w : ℝ → ℝ) (L : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  let N := m * m - 1
  let x : ℕ → ℝ := fun k => -(m : ℝ) + (k : ℝ) / m
  let s : ℕ → ℝ := fun k => if k = 0 then 0 else (m : ℝ) * (w (x k) - w (x (k - 1)))
  L + ∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (z - x k) 0

private lemma convexApproxIio_props {w : ℝ → ℝ}
    (hw_conv : ConvexOn ℝ (Iio 0) w) (hw_mono : MonotoneOn w (Iio 0))
    (hw_nn : ∀ x < 0, 0 ≤ w x) :
    let L := sInf (w '' Iio 0)
    (0 ≤ L) ∧
    (∀ z < 0, L ≤ w z) ∧
    (∀ (m : ℕ), 2 ≤ m → ∀ z < 0, L ≤ convexApproxIio w L m z ∧ convexApproxIio w L m z ≤ w z) ∧
    (∀ (m : ℕ), 2 ≤ m → ∀ k ∈ Finset.Icc 1 (m * m - 1),
      let x : ℕ → ℝ := fun j => -(m : ℝ) + (j : ℝ) / m
      let s : ℕ → ℝ := fun j => if j = 0 then 0 else (m : ℝ) * (w (x j) - w (x (j - 1)))
      0 ≤ s k - s (k - 1)) ∧
    (∀ z < 0, Tendsto (fun m : ℕ => convexApproxIio w L (m + 2) z) atTop (𝓝 (w z))) := by
  set L := sInf (w '' Iio 0) with hL_def
  have hne : (w '' Iio (0 : ℝ)).Nonempty := ⟨w (-1), -1, by norm_num, rfl⟩
  have hbdd : BddBelow (w '' Iio (0 : ℝ)) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hw_nn x hx⟩
  have hL_nn : 0 ≤ L := le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact hw_nn x hx)
  have hL_le : ∀ z < 0, L ≤ w z := fun z hz => csInf_le hbdd ⟨z, hz, rfl⟩
  -- Auxiliary: grid point properties for m ≥ 2
  have hx_lt_zero : ∀ (m : ℕ), 2 ≤ m → ∀ k ≤ m * m - 1, -(m : ℝ) + (k : ℝ) / m < 0 := by
    intro m hm k hk
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hkm : k < m * m := by
      have : 1 ≤ m * m := by nlinarith
      omega
    have hkm' : (k : ℝ) < (m : ℝ) * m := by exact_mod_cast hkm
    have hdiv : (k : ℝ) / m < m := (div_lt_iff₀ hm_pos).mpr hkm'
    linarith
  have hdiff_nn : ∀ (m : ℕ), 2 ≤ m → ∀ k ∈ Finset.Icc 1 (m * m - 1),
      let x : ℕ → ℝ := fun j => -(m : ℝ) + (j : ℝ) / m
      let s : ℕ → ℝ := fun j => if j = 0 then 0 else (m : ℝ) * (w (x j) - w (x (j - 1)))
      0 ≤ s k - s (k - 1) := by
    intro m hm k hk
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ m * m - 1 := (Finset.mem_Icc.mp hk).2
    dsimp only
    by_cases hk_eq : k = 1
    · subst hk_eq
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, sub_zero]
      refine mul_nonneg hm_pos.le (sub_nonneg.mpr ?_)
      exact hw_mono (hx_lt_zero m hm 0 (by omega)) (hx_lt_zero m hm 1 hkN) (by
        simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one]; linarith [div_pos zero_lt_one hm_pos])
    · have hk2 : 2 ≤ k := by omega
      have hkm1_ne : k - 1 ≠ 0 := by omega
      simp only [show k ≠ 0 by omega, ↓reduceIte, hkm1_ne]
      have ha : -(m : ℝ) + ((k - 2 : ℕ) : ℝ) / m < 0 := hx_lt_zero m hm (k - 2) (by omega)
      have hc : -(m : ℝ) + (k : ℝ) / m < 0 := hx_lt_zero m hm k hkN
      have hmid := hw_conv.2 ha hc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      have hmid_pt : (1 / 2 : ℝ) • (-(m : ℝ) + ((k - 2 : ℕ) : ℝ) / m) +
          (1 / 2 : ℝ) • (-(m : ℝ) + (k : ℝ) / m) = -(m : ℝ) + ((k - 1 : ℕ) : ℝ) / m := by
        simp only [smul_eq_mul, Nat.cast_sub hk2, Nat.cast_sub hk1, Nat.cast_ofNat, Nat.cast_one]
        field_simp [hm_pos.ne']; ring
      rw [hmid_pt] at hmid
      simp only [smul_eq_mul] at hmid
      rw [show k - 1 - 1 = k - 2 by omega]
      nlinarith
  -- Telescoping formula for convexApproxIio
  have htele : ∀ (m : ℕ), 2 ≤ m → ∀ (j : ℕ), 1 ≤ j → j ≤ m * m - 1 → ∀ z : ℝ,
      let x : ℕ → ℝ := fun k => -(m : ℝ) + (k : ℝ) / m
      let s : ℕ → ℝ := fun k => if k = 0 then 0 else (m : ℝ) * (w (x k) - w (x (k - 1)))
      L + (∑ k ∈ Finset.Icc 1 j, (s k - s (k - 1)) * (z - x k)) =
        L + (w (x (j - 1)) - w (x 0)) + s j * (z - x j) := by
    intro m hm j hj1 hjN z
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    dsimp only
    induction j, hj1 using Nat.le_induction with
    | base => simp
    | succ j hj1 ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ← add_assoc, ih (by omega)]
      have hsj : (if j = 0 then (0 : ℝ) else (m : ℝ) * (w (-(m : ℝ) + (j : ℝ) / m) -
            w (-(m : ℝ) + ((j - 1 : ℕ) : ℝ) / m))) *
          ((-(m : ℝ) + ((j + 1 : ℕ) : ℝ) / m) - (-(m : ℝ) + (j : ℝ) / m)) =
          w (-(m : ℝ) + (j : ℝ) / m) - w (-(m : ℝ) + ((j - 1 : ℕ) : ℝ) / m) := by
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
        push_cast; field_simp [hm_pos.ne']; ring
      simp only [Nat.add_sub_cancel]
      linarith
  have hbounds : ∀ (m : ℕ), 2 ≤ m → ∀ z < 0,
      L ≤ convexApproxIio w L m z ∧ convexApproxIio w L m z ≤ w z := by
    intro m hm z hz
    set N := m * m - 1 with hN_def
    have hN1 : 1 ≤ N := by
      have : 4 ≤ m * m := Nat.mul_le_mul hm hm
      omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    set x : ℕ → ℝ := fun k => -(m : ℝ) + (k : ℝ) / m with hx_def
    set s : ℕ → ℝ := fun k => if k = 0 then 0 else (m : ℝ) * (w (x k) - w (x (k - 1))) with hs_def
    have hlow : L ≤ convexApproxIio w L m z := by
      change L ≤ L + ∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (z - x k) 0
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk => ?_)
      exact mul_nonneg (hdiff_nn m hm k hk) (le_max_right _ _)
    refine ⟨hlow, ?_⟩
    change L + ∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (z - x k) 0 ≤ w z
    by_cases hz1 : z ≤ x 1
    · have hsum0 : (∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (z - x k) 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hxk : x 1 ≤ x k := by
          simp only [x]; linarith [div_le_div_of_nonneg_right hk1 hm_pos.le]
        rw [max_eq_right (by linarith), mul_zero]
      rw [hsum0, add_zero]
      exact hL_le z hz
    · push Not at hz1
      by_cases hzN : z ≤ x N
      · -- z ∈ (x 1, x N]: find j ∈ [1, N-1] with x j ≤ z ≤ x (j + 1)
        set j : ℕ := Nat.floor ((z + m) * m) with hj_def
        have hzm_pos : 0 ≤ (z + m) * m := by
          have : -(m : ℝ) < z := lt_trans (by simp [x]; positivity) hz1
          nlinarith
        have hj_le : (j : ℝ) ≤ (z + m) * m := Nat.floor_le hzm_pos
        have hj_lt : (z + m) * m < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hj1 : 1 ≤ j := by
          have h1 : (1 : ℝ) < (z + m) * m := by
            simp only [x, Nat.cast_one] at hz1
            have := (div_lt_iff₀ hm_pos).mp (by linarith : (1 : ℝ) / m < z + m)
            linarith
          exact Nat.le_floor (by norm_cast; linarith)
        have hjN : j ≤ N := by
          have h1 : (z + m) * m ≤ (N : ℝ) := by
            simp only [x] at hzN
            have := (le_div_iff₀ hm_pos).mp (by linarith : z + m ≤ (N : ℝ) / m)
            linarith
          exact_mod_cast (hj_le.trans h1)
        have hxj_le : x j ≤ z := by
          simp only [x]
          have := (div_le_iff₀ hm_pos).mpr hj_le
          linarith
        have hz_le_xj1 : z ≤ x (j + 1) := by
          simp only [x]; push_cast
          have := (lt_div_iff₀ hm_pos).mpr (by linarith : (z + m) * m < (j : ℝ) + 1)
          linarith
        -- Split sum at j: terms with k > j vanish
        have hsum_eq : (∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (z - x k) 0) =
            ∑ k ∈ Finset.Icc 1 j, (s k - s (k - 1)) * (z - x k) := by
          have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hjN
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : (k : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hk).2
            have hxk : x k ≤ x j := by
              simp only [x]; linarith [div_le_div_of_nonneg_right hkj hm_pos.le]
            rw [max_eq_left (by linarith)]
          · intro k hk hkj
            have hk_gt : j + 1 ≤ k := by
              simp only [Finset.mem_Icc] at hk hkj; omega
            have hxk : x (j + 1) ≤ x k := by
              simp only [x]; linarith [div_le_div_of_nonneg_right (by exact_mod_cast hk_gt : ((j + 1 : ℕ) : ℝ) ≤ k) hm_pos.le]
            rw [max_eq_right (by linarith), mul_zero]
        rw [hsum_eq, htele m hm j hj1 hjN z]
        have hsj_nn : 0 ≤ s j := by
          simp only [hs_def, ite_eq_right_iff.mpr (fun h => absurd h (by omega : j ≠ 0))]
          refine mul_nonneg hm_pos.le (sub_nonneg.mpr ?_)
          exact hw_mono (hx_lt_zero m hm (j - 1) (by omega)) (hx_lt_zero m hm j hjN)
            (by simp only [x]; linarith [div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1 : ((j - 1 : ℕ) : ℝ) ≤ j) hm_pos.le])
        have hstep : s j * (z - x j) ≤ w (x j) - w (x (j - 1)) := by
          have h1 : z - x j ≤ 1 / m := by
            have hxstep : x (j + 1) - x j = 1 / m := by
              simp only [x]; push_cast; field_simp [hm_pos.ne']; ring
            linarith
          calc s j * (z - x j) ≤ s j * (1 / m) := mul_le_mul_of_nonneg_left h1 hsj_nn
            _ = w (x j) - w (x (j - 1)) := by
                simp only [hs_def, ite_eq_right_iff.mpr (fun h => absurd h (by omega : j ≠ 0))]; field_simp [hm_pos.ne']
        have hLx0 : L ≤ w (x 0) := hL_le (x 0) (hx_lt_zero m hm 0 (by omega))
        have hwxj : w (x j) ≤ w z := hw_mono (hx_lt_zero m hm j hjN) hz hxj_le
        change L + (w (x (j - 1)) - w (x 0)) + s j * (z - x j) ≤ w z
        linarith
      · -- z > x N: all terms in Icc 1 N are active
        push Not at hzN
        have hsum_eq : (∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (z - x k) 0) =
            ∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * (z - x k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have hxk : x k ≤ x N := by
            simp only [x]; linarith [div_le_div_of_nonneg_right hkN hm_pos.le]
          rw [max_eq_left (by linarith)]
        rw [hsum_eq, htele m hm N hN1 le_rfl z]
        -- Convexity secant slope: s N * (z - x N) ≤ w z - w (x N)
        have hsec : s N * (z - x N) ≤ w z - w (x N) := by
          have hxNm1 : x (N - 1) < x N := by
            simp only [x]
            have : ((N - 1 : ℕ) : ℝ) < N := by exact_mod_cast (by omega : N - 1 < N)
            linarith [div_lt_div_of_pos_right this hm_pos]
          have hden : 0 < z - x (N - 1) := by linarith
          set θ : ℝ := (x N - x (N - 1)) / (z - x (N - 1))
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
          have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
          have hcomb : (1 - θ) • x (N - 1) + θ • z = x N := by
            simp only [smul_eq_mul, θ]; field_simp [hden.ne']; ring
          have hconv := hw_conv.2 (hx_lt_zero m hm (N - 1) (by omega)) hz
            (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
          have hconv' : w (x N) ≤ (1 - θ) * w (x (N - 1)) + θ * w z := by
            rw [← hcomb]
            exact hconv
          have h1mθ : (1 - θ) * (z - x (N - 1)) = z - x N := by
            simp only [θ]; field_simp [hden.ne']; ring
          have hθd : θ * (z - x (N - 1)) = x N - x (N - 1) := div_mul_cancel₀ _ hden.ne'
          have hmul : w (x N) * (z - x (N - 1)) ≤
              (z - x N) * w (x (N - 1)) + (x N - x (N - 1)) * w z := by
            have h := mul_le_mul_of_nonneg_right hconv' hden.le
            rw [add_mul, mul_right_comm (1 - θ), h1mθ, mul_right_comm θ, hθd] at h
            exact h
          have hdiff : x N - x (N - 1) = 1 / m := by
            simp only [x, Nat.cast_sub hN1, Nat.cast_one]; field_simp [hm_pos.ne']; ring
          have hmul2 : (w (x N) - w (x (N - 1))) * (z - x N) ≤
              (x N - x (N - 1)) * (w z - w (x N)) := by
            nlinarith
          simp only [hs_def, ite_eq_right_iff.mpr (fun h => absurd h (by omega : N ≠ 0))]
          rw [hdiff] at hmul2
          have h3 := mul_le_mul_of_nonneg_left hmul2 hm_pos.le
          have h4 : (m : ℝ) * (1 / (m : ℝ) * (w z - w (x N))) = w z - w (x N) := by
            field_simp [hm_pos.ne']
          linarith
        have hLx0 : L ≤ w (x 0) := hL_le (x 0) (hx_lt_zero m hm 0 (by omega))
        have hwNm1 : w (x (N - 1)) ≤ w (x N) :=
          hw_mono (hx_lt_zero m hm (N - 1) (by omega)) (hx_lt_zero m hm N le_rfl)
            (by simp only [x]; linarith [div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ N) hm_pos.le])
        change L + (w (x (N - 1)) - w (x 0)) + s N * (z - x N) ≤ w z
        linarith
  -- Pointwise convergence for every z < 0
  have htend : ∀ z < 0, Tendsto (fun m : ℕ => convexApproxIio w L (m + 2) z) atTop (𝓝 (w z)) := by
    intro z hz
    have hcont : ContinuousOn w (Iio 0) := hw_conv.continuousOn isOpen_Iio
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose x_L < 0 with w x_L < L + ε / 2
    obtain ⟨y, ⟨xL, hxL, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε / 2)
    -- Continuity of w at z ∈ Iio 0
    have hcz : ContinuousWithinAt w (Iio 0) z := hcont z hz
    rw [Metric.continuousWithinAt_iff] at hcz
    obtain ⟨δ, hδ, hδ_ball⟩ := hcz (ε / 2) (half_pos hε)
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (max (-z + 2) (-xL + 2))
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (max (2 / δ) (2 / (-z)))
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    set n := m + 2
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    set N := n * n - 1
    have hN1 : 1 ≤ N := by
      have : 4 ≤ n * n := Nat.mul_le_mul hn2 hn2
      omega
    set x : ℕ → ℝ := fun k => -(n : ℝ) + (k : ℝ) / n
    set s : ℕ → ℝ := fun k => if k = 0 then 0 else (n : ℝ) * (w (x k) - w (x (k - 1)))
    have hn_gt1 : max (-z + 2) (-xL + 2) < (n : ℝ) := by
      have : (M₁ : ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left _ _) hm)
      have : (m : ℝ) < n := by exact_mod_cast (by omega : m < n)
      linarith
    have hn_gt2 : max (2 / δ) (2 / (-z)) < (n : ℝ) := by
      have : (M₂ : ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_right _ _) hm)
      have : (m : ℝ) < n := by exact_mod_cast (by omega : m < n)
      linarith
    have hx0_le : x 0 ≤ xL := by
      simp only [x, Nat.cast_zero, zero_div, add_zero]
      linarith [le_max_right (-z + 2) (-xL + 2)]
    have hwx0_lt : w (x 0) < L + ε / 2 :=
      lt_of_le_of_lt (hw_mono (hx_lt_zero n hn2 0 (by omega)) hxL hx0_le) hy
    have hz_gt_x1 : x 1 < z := by
      simp only [x, Nat.cast_one]
      have : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
      linarith [le_max_left (-z + 2) (-xL + 2)]
    have hz_lt_xN : z < x N := by
      have h1 : x N = -(1 / (n : ℝ)) := by
        simp only [x, N, Nat.cast_sub (by have := Nat.mul_le_mul hn2 hn2; omega : 1 ≤ n * n),
          Nat.cast_mul, Nat.cast_one]
        field_simp [hn_pos.ne']; ring
      rw [h1]
      have h2 : 2 / (-z) < n := lt_of_le_of_lt (le_max_right _ _) hn_gt2
      have h3 : 2 < n * (-z) := (div_lt_iff₀ (neg_pos.mpr hz)).mp h2
      have h4 : (1 : ℝ) / n < -z := (div_lt_iff₀ hn_pos).mpr (by linarith)
      linarith
    -- Locate z ∈ [x j, x (j + 1)]
    set j : ℕ := Nat.floor ((z + n) * n)
    have hzm_pos : 0 ≤ (z + n) * n := by
      have : -(n : ℝ) < z := lt_trans (by simp [x]; positivity) hz_gt_x1
      nlinarith
    have hj_le : (j : ℝ) ≤ (z + n) * n := Nat.floor_le hzm_pos
    have hj_lt : (z + n) * n < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj1 : 1 ≤ j := by
      have h1 : (1 : ℝ) < (z + n) * n := by
        simp only [x, Nat.cast_one] at hz_gt_x1
        have := (div_lt_iff₀ hn_pos).mp (by linarith : (1 : ℝ) / n < z + n)
        linarith
      exact Nat.le_floor (by norm_cast; linarith)
    have hjN : j ≤ N := by
      have h1 : (z + n) * n ≤ (N : ℝ) := by
        simp only [x] at hz_lt_xN
        have := (le_div_iff₀ hn_pos).mp (by linarith : z + n ≤ (N : ℝ) / n)
        linarith
      exact_mod_cast (hj_le.trans h1)
    have hxj_le : x j ≤ z := by
      simp only [x]; linarith [(div_le_iff₀ hn_pos).mpr hj_le]
    have hz_le_xj1 : z ≤ x (j + 1) := by
      simp only [x]; push_cast
      linarith [(lt_div_iff₀ hn_pos).mpr (by linarith : (z + n) * n < (j : ℝ) + 1)]
    -- Lower bound: L + (w (x (j - 1)) - w (x 0)) ≤ convexApproxIio w L n z
    have happrox_lb : L + (w (x (j - 1)) - w (x 0)) ≤ convexApproxIio w L n z := by
      change L + (w (x (j - 1)) - w (x 0)) ≤
        L + ∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (z - x k) 0
      have hsum_eq : (∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (z - x k) 0) =
          ∑ k ∈ Finset.Icc 1 j, (s k - s (k - 1)) * (z - x k) := by
        have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hjN
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : (k : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have hxk : x k ≤ x j := by
            simp only [x]; linarith [div_le_div_of_nonneg_right hkj hn_pos.le]
          rw [max_eq_left (by linarith)]
        · intro k hk hkj
          have hk_gt : j + 1 ≤ k := by simp only [Finset.mem_Icc] at hk hkj; omega
          have hxk : x (j + 1) ≤ x k := by
            simp only [x]; linarith [div_le_div_of_nonneg_right (by exact_mod_cast hk_gt : ((j + 1 : ℕ) : ℝ) ≤ k) hn_pos.le]
          rw [max_eq_right (by linarith), mul_zero]
      rw [hsum_eq, htele n hn2 j hj1 hjN z]
      have hsj_nn : 0 ≤ s j := by
        simp only [s, ite_eq_right_iff.mpr (fun h => absurd h (by omega : j ≠ 0))]
        refine mul_nonneg hn_pos.le (sub_nonneg.mpr ?_)
        exact hw_mono (hx_lt_zero n hn2 (j - 1) (by omega)) (hx_lt_zero n hn2 j hjN)
          (by simp only [x]; linarith [div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1 : ((j - 1 : ℕ) : ℝ) ≤ j) hn_pos.le])
      change L + (w (x (j - 1)) - w (x 0)) ≤ L + (w (x (j - 1)) - w (x 0)) + s j * (z - x j)
      nlinarith
    have hdist_jm1 : dist (x (j - 1)) z < δ := by
      have hxj1_diff : x (j + 1) - x (j - 1) = 2 / n := by
        simp only [x, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj1]
        field_simp [hn_pos.ne']; ring
      have hle : x (j - 1) ≤ z := by
        have : x (j - 1) ≤ x j := by
          simp only [x]; linarith [div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1 : ((j - 1 : ℕ) : ℝ) ≤ j) hn_pos.le]
        linarith
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have h2n : 2 / (n : ℝ) < δ := by
        have h1 : 2 / δ < n := lt_of_le_of_lt (le_max_left _ _) hn_gt2
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hδ).mp h1
        linarith
      linarith
    have hwjm1 : dist (w (x (j - 1))) (w z) < ε / 2 :=
      hδ_ball (hx_lt_zero n hn2 (j - 1) (by omega)) hdist_jm1
    have hwjm1' : w z - w (x (j - 1)) < ε / 2 := by
      rw [Real.dist_eq] at hwjm1; linarith [neg_le_abs (w (x (j - 1)) - w z)]
    have hub := (hbounds n hn2 z hz).2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hub), neg_sub]
    linarith
  exact ⟨hL_nn, hL_le, hbounds, hdiff_nn, htend⟩

/-- Size-biased order comparison for Step 5: given two probability densities `p₁, p₂` on `Ioi 0`
whose difference has sign pattern `-, +, -` and whose `-t^{-3/4}` expectation satisfies `E[P] ≤ E[J]`,
we have `∫ w(-t^{-3/4}) p₁ ≤ ∫ w(-t^{-3/4}) p₂` for every convex nondecreasing nonnegative `w` on `(-∞, 0)`. -/
private lemma size_biased_order {w p₁ p₂ : ℝ → ℝ}
    (hw_conv : ConvexOn ℝ (Iio 0) w) (hw_mono : MonotoneOn w (Iio 0))
    (hw_nn : ∀ x < 0, 0 ≤ w x)
    (hp₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ p₁ t) (hp₂_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ p₂ t)
    (hp₁_int : IntegrableOn p₁ (Ioi 0)) (hp₂_int : IntegrableOn p₂ (Ioi 0))
    (hp₁_mass : (∫ t in Ioi (0 : ℝ), p₁ t) = 1) (hp₂_mass : (∫ t in Ioi (0 : ℝ), p₂ t) = 1)
    (hp₁_neg : IntegrableOn (fun t => t ^ (-(3 / 4 : ℝ)) * p₁ t) (Ioi 0))
    (hp₂_neg : IntegrableOn (fun t => t ^ (-(3 / 4 : ℝ)) * p₂ t) (Ioi 0))
    (hmean_le : (∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₁ t) ≤
      ∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₂ t)
    (hw_int₁ : IntegrableOn (fun t => w (-(t ^ (-(3 / 4 : ℝ)))) * p₁ t) (Ioi 0))
    (hw_int₂ : IntegrableOn (fun t => w (-(t ^ (-(3 / 4 : ℝ)))) * p₂ t) (Ioi 0))
    (hsign : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
      (∀ t ∈ Ioo 0 t₁, p₁ t ≤ p₂ t) ∧
      (∀ t ∈ Ioo t₁ t₂, p₂ t ≤ p₁ t) ∧
      (∀ t ∈ Ioi t₂, p₁ t ≤ p₂ t)) :
    (∫ t in Ioi (0 : ℝ), w (-(t ^ (-(3 / 4 : ℝ)))) * p₁ t) ≤
      ∫ t in Ioi (0 : ℝ), w (-(t ^ (-(3 / 4 : ℝ)))) * p₂ t := by
  set Φ : ℝ → ℝ := fun t => -(t ^ (-(3 / 4 : ℝ))) with hΦ_def
  set Ψ : ℝ → ℝ := fun x => (-x) ^ (-(4 / 3 : ℝ)) with hΨ_def
  have hΦ_neg : ∀ t > 0, Φ t < 0 := fun t ht => neg_lt_zero.mpr (Real.rpow_pos_of_pos ht _)
  have hΨ_pos : ∀ x < 0, 0 < Ψ x := fun x hx => Real.rpow_pos_of_pos (neg_pos.mpr hx) _
  have hΦΨ_iff : ∀ t > 0, ∀ x < 0, x < Φ t ↔ Ψ x < t := fun t ht x hx => by
    have hnx : 0 < -x := neg_pos.mpr hx
    simp only [hΦ_def, hΨ_def]
    constructor
    · intro h
      have h1 : t ^ (-(3 / 4 : ℝ)) < -x := by linarith
      have h2 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos ht _) h1 (by norm_num : -(4 / 3 : ℝ) < 0)
      rw [← Real.rpow_mul ht.le] at h2
      norm_num at h2
      exact h2
    · intro h
      have h2 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hnx _) h (by norm_num : -(3 / 4 : ℝ) < 0)
      rw [← Real.rpow_mul hnx.le] at h2
      norm_num at h2
      linarith
  have hΦΨ_eq : ∀ t > 0, Ψ (Φ t) = t := fun t ht => by
    simp only [hΦ_def, hΨ_def, neg_neg, ← Real.rpow_mul ht.le]
    norm_num
  have hΨΦ_eq : ∀ x < 0, Φ (Ψ x) = x := fun x hx => by
    have hnx : 0 < -x := neg_pos.mpr hx
    simp only [hΦ_def, hΨ_def, ← Real.rpow_mul hnx.le]
    norm_num
  have hΨ_strictMono : ∀ x y : ℝ, x < 0 → y < 0 → x < y → Ψ x < Ψ y := fun x y hx hy hxy => by
    have h1 : -y < -x := by linarith
    exact Real.rpow_lt_rpow_of_neg (neg_pos.mpr hy) h1 (by norm_num : -(4 / 3 : ℝ) < 0)
  -- Survival difference ΔS(t) = ∫ s in Ioi t, (p₁ s - p₂ s)
  set S₁ : ℝ → ℝ := fun t => ∫ s in Ioi t, p₁ s
  set S₂ : ℝ → ℝ := fun t => ∫ s in Ioi t, p₂ s
  set ΔS : ℝ → ℝ := fun t => S₁ t - S₂ t
  -- Step A: ΔS has single crossing from ≥ 0 to ≤ 0 at some t_* ≥ 0
  have hcross : ∃ tstar : ℝ, 0 ≤ tstar ∧
      (∀ t ∈ Ioo 0 tstar, 0 ≤ ΔS t) ∧ (∀ t ∈ Ioi tstar, ΔS t ≤ 0) := by
    obtain ⟨t₁, t₂, ht₁0, ht₁₂, h1, h2, h3⟩ := hsign
    have hΔ_le_t₁ : ∀ t ∈ Icc (0 : ℝ) t₁, 0 ≤ ΔS t := fun t ht => by
      have hsplit : ∀ (p : ℝ → ℝ), IntegrableOn p (Ioi 0) →
          (∫ s in Ioi t, p s) = (∫ s in Ioi (0 : ℝ), p s) - ∫ s in Ioo (0 : ℝ) t, p s := by
        intro p hpi
        have hu : Ioc (0 : ℝ) t ∪ Ioi t = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi ht.1
        have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hpi.mono_set Ioc_subset_Ioi_self) (hpi.mono_set (Ioi_subset_Ioi ht.1))
        rw [hu, integral_Ioc_eq_integral_Ioo] at hadd; linarith
      simp only [ΔS, S₁, S₂, hsplit p₁ hp₁_int, hsplit p₂ hp₂_int, hp₁_mass, hp₂_mass]
      have hle : (∫ s in Ioo (0 : ℝ) t, p₁ s) ≤ ∫ s in Ioo (0 : ℝ) t, p₂ s :=
        setIntegral_mono_on (hp₁_int.mono_set Ioo_subset_Ioi_self)
          (hp₂_int.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
          fun s hs => h1 s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      linarith
    have hΔ_ge_t₂ : ∀ t ≥ t₂, ΔS t ≤ 0 := fun t ht => by
      have hle : (∫ s in Ioi t, p₁ s) ≤ ∫ s in Ioi t, p₂ s :=
        setIntegral_mono_on (hp₁_int.mono_set (Ioi_subset_Ioi (le_trans (le_trans ht₁0 ht₁₂) ht)))
          (hp₂_int.mono_set (Ioi_subset_Ioi (le_trans (le_trans ht₁0 ht₁₂) ht))) measurableSet_Ioi
          fun s hs => h3 s (lt_of_le_of_lt ht hs)
      simp only [ΔS, S₁, S₂]; linarith
    have hΔ_anti : AntitoneOn ΔS (Icc t₁ t₂) := by
      intro a ha b hb hab
      have hsplit : ∀ (p : ℝ → ℝ), IntegrableOn p (Ioi 0) →
          (∫ s in Ioi a, p s) - (∫ s in Ioi b, p s) = ∫ s in Ioo a b, p s := by
        intro p hpi
        have hu : Ioc a b ∪ Ioi b = Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
        have ha0 : 0 ≤ a := le_trans ht₁0 ha.1
        have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hpi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha0)))
          (hpi.mono_set (Ioi_subset_Ioi (le_trans ha0 hab)))
        rw [hu, integral_Ioc_eq_integral_Ioo] at hadd; linarith
      have hdiff : ΔS a - ΔS b = (∫ s in Ioo a b, p₁ s) - (∫ s in Ioo a b, p₂ s) := by
        simp only [ΔS, S₁, S₂]
        linarith [hsplit p₁ hp₁_int, hsplit p₂ hp₂_int]
      have hge : (∫ s in Ioo a b, p₂ s) ≤ ∫ s in Ioo a b, p₁ s :=
        setIntegral_mono_on (hp₂_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (le_trans ht₁0 ha.1))))
          (hp₁_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (le_trans ht₁0 ha.1))))
          measurableSet_Ioo fun s hs => h2 s ⟨lt_of_le_of_lt ha.1 hs.1, lt_of_lt_of_le hs.2 hb.2⟩
      linarith
    set A : Set ℝ := {t ∈ Icc t₁ t₂ | 0 ≤ ΔS t}
    have hA_ne : A.Nonempty := ⟨t₁, ⟨le_rfl, ht₁₂⟩, hΔ_le_t₁ t₁ ⟨ht₁0, le_rfl⟩⟩
    have hA_bdd : BddAbove A := ⟨t₂, fun t ht => ht.1.2⟩
    set tstar := sSup A
    have ht₁_le : t₁ ≤ tstar := le_csSup hA_bdd ⟨⟨le_rfl, ht₁₂⟩, hΔ_le_t₁ t₁ ⟨ht₁0, le_rfl⟩⟩
    have htstar_le : tstar ≤ t₂ := csSup_le hA_ne fun t ht => ht.1.2
    refine ⟨tstar, le_trans ht₁0 ht₁_le, fun t ht => ?_, fun t ht => ?_⟩
    · rcases le_or_gt t t₁ with hle | hlt
      · exact hΔ_le_t₁ t ⟨ht.1.le, hle⟩
      · obtain ⟨t', ht'A, htt'⟩ := exists_lt_of_lt_csSup hA_ne ht.2
        have ht_mem : t ∈ Icc t₁ t₂ := ⟨hlt.le, le_trans ht.2.le htstar_le⟩
        exact le_trans ht'A.2 (hΔ_anti ht_mem ht'A.1 htt'.le)
    · rcases le_or_gt t t₂ with hle | hlt
      · have hnot : t ∉ A := fun hmem => not_lt_of_ge (le_csSup hA_bdd hmem) ht
        have ht_mem : t ∈ Icc t₁ t₂ := ⟨le_trans ht₁_le ht.le, hle⟩
        by_contra hpos
        push Not at hpos
        exact hnot ⟨ht_mem, hpos.le⟩
      · exact hΔ_ge_t₂ t hlt.le
  -- Step B: Tonelli formulas for `max (Φ t - a) 0` and `-Φ t`
  have hmax_formula : ∀ (p : ℝ → ℝ), (∀ t ∈ Ioi (0 : ℝ), 0 ≤ p t) → IntegrableOn p (Ioi 0) →
      ∀ a < (0 : ℝ),
      IntegrableOn (fun t => max (Φ t - a) 0 * p t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), max (Φ t - a) 0 * p t) = ∫ x in Ioo a 0, ∫ t in Ioi (Ψ x), p t := by
    intro p hp_nn hp_int a ha
    have hmax_le : ∀ t > 0, max (Φ t - a) 0 ≤ -a := fun t ht =>
      max_le (by linarith [hΦ_neg t ht]) (by linarith)
    have hmax_cont : ContinuousOn (fun t => max (Φ t - a) 0) (Ioi 0) :=
      fun t ht => (((continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))).continuousWithinAt.neg.sub
        continuousWithinAt_const).max continuousWithinAt_const)
    have hint_max : IntegrableOn (fun t => max (Φ t - a) 0 * p t) (Ioi 0) := by
      refine (hp_int.const_mul (-a)).mono'
        ((hmax_cont.aestronglyMeasurable measurableSet_Ioi).mul hp_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (hp_nn t ht))]
      exact mul_le_mul_of_nonneg_right (hmax_le t ht) (hp_nn t ht)
    refine ⟨hint_max, ?_⟩
    -- Measurable representative of p
    have hp_rep : ∃ p' : ℝ → ℝ, Measurable p' ∧ (∀ t, 0 ≤ p' t) ∧ p =ᵐ[volume.restrict (Ioi 0)] p' := by
      refine ⟨fun t => max (hp_int.aestronglyMeasurable.mk p t) 0,
        hp_int.aestronglyMeasurable.measurable_mk.max measurable_const,
        fun _ => le_max_right _ _, ?_⟩
      filter_upwards [hp_int.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with t ht hti
      rw [ht, max_eq_left (by rw [← ht]; exact hp_nn t hti)]
    obtain ⟨p', hp'_meas, hp'_nn, hp_eq⟩ := hp_rep
    -- Tonelli on Ioi 0 × Ioo a 0
    have hl_lhs : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), max (Φ t - a) 0 * p t) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (max (Φ t - a) 0) * ENNReal.ofReal (p' t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_max
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg (le_max_right _ _) (hp_nn t ht))]
      refine lintegral_congr_ae ?_
      filter_upwards [hp_eq, ae_restrict_mem measurableSet_Ioi] with t ht _
      rw [ht, ENNReal.ofReal_mul (le_max_right _ _)]
    have hmax_vol : ∀ t > 0, ENNReal.ofReal (max (Φ t - a) 0) =
        ∫⁻ x in Ioo a 0, (Ioo a (Φ t)).indicator (fun _ => (1 : ℝ≥0∞)) x := fun t ht => by
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Ioo_inter_Ioo, max_self, min_eq_left (hΦ_neg t ht).le, setLIntegral_const, one_mul,
        Real.volume_Ioo]
      rcases le_total (Φ t) a with hle | hge
      · rw [max_eq_right (sub_nonpos.mpr hle), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle),
          ENNReal.ofReal_zero]
      · rw [max_eq_left (sub_nonneg.mpr hge)]
    have htonelli : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (max (Φ t - a) 0) * ENNReal.ofReal (p' t)) =
        ∫⁻ x in Ioo a 0, ∫⁻ t in Ioi (Ψ x), ENNReal.ofReal (p' t) := by
      have h1 : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (max (Φ t - a) 0) * ENNReal.ofReal (p' t)) =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioo a 0,
            (Ioo a (Φ t)).indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal (p' t) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [hmax_vol t ht, ← lintegral_mul_const _ (measurable_const.indicator measurableSet_Ioo)]
      rw [h1]
      have hmeas_prod : Measurable (fun q : ℝ × ℝ =>
          (Ioo a (Φ q.1)).indicator (fun _ => (1 : ℝ≥0∞)) q.2 * ENNReal.ofReal (p' q.1)) := by
        have hΦm : Measurable Φ := (measurable_id.pow_const (-(3 / 4 : ℝ))).neg
        have hset : MeasurableSet {q : ℝ × ℝ | a < q.2 ∧ q.2 < Φ q.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd (hΦm.comp measurable_fst))
        have heq : (fun q : ℝ × ℝ =>
            (Ioo a (Φ q.1)).indicator (fun _ => (1 : ℝ≥0∞)) q.2 * ENNReal.ofReal (p' q.1)) =
            {q : ℝ × ℝ | a < q.2 ∧ q.2 < Φ q.1}.indicator (fun q => ENNReal.ofReal (p' q.1)) := by
          funext ⟨t, x⟩; by_cases h : a < x ∧ x < Φ t <;> simp [h]
        rw [heq]
        exact (ENNReal.measurable_ofReal.comp (hp'_meas.comp measurable_fst)).indicator hset
      rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hcongr : ∀ t ∈ Ioi (0 : ℝ),
          (Ioo a (Φ t)).indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal (p' t) =
          (Ioi (Ψ x)).indicator (fun t => ENNReal.ofReal (p' t)) t := fun t ht => by
        by_cases hxt : Ψ x < t
        · have h2 : x < Φ t := (hΦΨ_iff t ht x hx.2).mpr hxt
          simp [Set.mem_Ioo, hx.1, h2, Set.mem_Ioi, hxt]
        · have h2 : ¬ x < Φ t := mt (hΦΨ_iff t ht x hx.2).mp hxt
          simp [Set.mem_Ioo, h2, Set.mem_Ioi, hxt]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi,
        max_eq_left (hΨ_pos x hx.2).le]
    have hS_int : IntegrableOn (fun x => ∫ t in Ioi (Ψ x), p t) (Ioo a 0) := by
      have hS_anti : Antitone (fun t : ℝ => ∫ s in Ioi (max t 0), p s) := fun u v huv =>
        setIntegral_mono_set (hp_int.mono_set (Ioi_subset_Ioi (le_max_right u 0)))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hp_nn s (lt_of_le_of_lt (le_max_right u 0) hs))
          (Eventually.of_forall (Ioi_subset_Ioi (max_le_max_right 0 huv)))
      have hΨm : Measurable Ψ := (measurable_id.neg.pow_const (-(4 / 3 : ℝ)))
      have hmeas : AEStronglyMeasurable (fun x => ∫ t in Ioi (Ψ x), p t) (volume.restrict (Ioo a 0)) := by
        refine (hS_anti.measurable.comp hΨm).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        dsimp only [Function.comp_apply]
        rw [max_eq_left (hΨ_pos x hx.2).le]
      refine (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) :
          IntegrableOn (fun _ : ℝ => ∫ s in Ioi (0 : ℝ), p s) (Ioo a 0)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hnn := setIntegral_nonneg (μ := volume) measurableSet_Ioi fun s hs => hp_nn s (lt_trans (hΨ_pos x hx.2) hs)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact setIntegral_mono_set hp_int (ae_restrict_of_forall_mem measurableSet_Ioi hp_nn)
        (Eventually.of_forall (Ioi_subset_Ioi (hΨ_pos x hx.2).le))
    have htail_eq : ∀ x ∈ Ioo a 0,
        (∫⁻ t in Ioi (Ψ x), ENNReal.ofReal (p' t)) = ENNReal.ofReal (∫ t in Ioi (Ψ x), p t) := fun x hx => by
      have hp_x : IntegrableOn p (Ioi (Ψ x)) := hp_int.mono_set (Ioi_subset_Ioi (hΨ_pos x hx.2).le)
      rw [ofReal_integral_eq_lintegral_ofReal hp_x
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hp_nn s (lt_trans (hΨ_pos x hx.2) hs))]
      exact (lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
        (Ioi_subset_Ioi (hΨ_pos x hx.2).le) hp_eq).mono fun s hs => by rw [hs])).symm
    have hofReal : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), max (Φ t - a) 0 * p t) =
        ENNReal.ofReal (∫ x in Ioo a 0, ∫ t in Ioi (Ψ x), p t) := by
      rw [hl_lhs, htonelli, setLIntegral_congr_fun measurableSet_Ioo htail_eq,
        ← ofReal_integral_eq_lintegral_ofReal hS_int
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
            setIntegral_nonneg measurableSet_Ioi fun s hs => hp_nn s (lt_trans (hΨ_pos x hx.2) hs))]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (le_max_right _ _) (hp_nn t ht))
      (setIntegral_nonneg measurableSet_Ioo fun x hx =>
        setIntegral_nonneg measurableSet_Ioi fun s hs => hp_nn s (lt_trans (hΨ_pos x hx.2) hs))).mp hofReal
  -- Step C: Mean formula ∫ (-Φ t) * p t = ∫ x in Iio 0, (1 - S (Ψ x))
  have hneg_formula : ∀ (p : ℝ → ℝ), (∀ t ∈ Ioi (0 : ℝ), 0 ≤ p t) → IntegrableOn p (Ioi 0) →
      (∫ t in Ioi (0 : ℝ), p t) = 1 →
      IntegrableOn (fun t => t ^ (-(3 / 4 : ℝ)) * p t) (Ioi 0) →
      IntegrableOn (fun x => 1 - ∫ t in Ioi (Ψ x), p t) (Iio 0) ∧
      (∫ t in Ioi (0 : ℝ), t ^ (-(3 / 4 : ℝ)) * p t) = ∫ x in Iio (0 : ℝ), (1 - ∫ t in Ioi (Ψ x), p t) := by
    intro p hp_nn hp_int hp_mass hp_neg
    have hp_rep : ∃ p' : ℝ → ℝ, Measurable p' ∧ (∀ t, 0 ≤ p' t) ∧ p =ᵐ[volume.restrict (Ioi 0)] p' := by
      refine ⟨fun t => max (hp_int.aestronglyMeasurable.mk p t) 0,
        hp_int.aestronglyMeasurable.measurable_mk.max measurable_const,
        fun _ => le_max_right _ _, ?_⟩
      filter_upwards [hp_int.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with t ht hti
      rw [ht, max_eq_left (by rw [← ht]; exact hp_nn t hti)]
    obtain ⟨p', hp'_meas, hp'_nn, hp_eq⟩ := hp_rep
    have hvol_neg : ∀ t > 0, ENNReal.ofReal (t ^ (-(3 / 4 : ℝ))) =
        ∫⁻ x in Iio (0 : ℝ), (Ioo (Φ t) 0).indicator (fun _ => (1 : ℝ≥0∞)) x := fun t ht => by
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Ioo_subset_Iio_self, setLIntegral_const, one_mul, Real.volume_Ioo,
        sub_neg_eq_add, zero_add]
    have hl_eq : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t ^ (-(3 / 4 : ℝ)) * p t) =
        ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (1 - ∫ t in Ioi (Ψ x), p t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hp_neg
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg (Real.rpow_nonneg ht.le _) (hp_nn t ht))]
      have hcongr1 : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(3 / 4 : ℝ)) * p t)) =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Iio (0 : ℝ),
            (Ioo (Φ t) 0).indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal (p' t) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hp_eq, ae_restrict_mem measurableSet_Ioi] with t ht hti
        rw [ht, ENNReal.ofReal_mul (Real.rpow_nonneg hti.le _), hvol_neg t hti,
          ← lintegral_mul_const _ (measurable_const.indicator measurableSet_Ioo)]
      rw [hcongr1]
      have hmeas_prod : Measurable (fun q : ℝ × ℝ =>
          (Ioo (Φ q.1) 0).indicator (fun _ => (1 : ℝ≥0∞)) q.2 * ENNReal.ofReal (p' q.1)) := by
        have hΦm : Measurable Φ := (measurable_id.pow_const (-(3 / 4 : ℝ))).neg
        have hset : MeasurableSet {q : ℝ × ℝ | Φ q.1 < q.2 ∧ q.2 < 0} :=
          (measurableSet_lt (hΦm.comp measurable_fst) measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const)
        have heq : (fun q : ℝ × ℝ =>
            (Ioo (Φ q.1) 0).indicator (fun _ => (1 : ℝ≥0∞)) q.2 * ENNReal.ofReal (p' q.1)) =
            {q : ℝ × ℝ | Φ q.1 < q.2 ∧ q.2 < 0}.indicator (fun q => ENNReal.ofReal (p' q.1)) := by
          funext ⟨t, x⟩; by_cases h : Φ t < x ∧ x < 0 <;> simp [h]
        rw [heq]
        exact (ENNReal.measurable_ofReal.comp (hp'_meas.comp measurable_fst)).indicator hset
      rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Iio fun x hx => ?_
      have hcongr2 : ∀ t ∈ Ioi (0 : ℝ),
          (Ioo (Φ t) 0).indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal (p' t) =
          (Ioo (0 : ℝ) (Ψ x)).indicator (fun t => ENNReal.ofReal (p' t)) t := fun t ht => by
        have hiff : Φ t < x ↔ t < Ψ x := by
          constructor
          · intro h
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hlt
            · rw [← heq, hΨΦ_eq x hx] at h; exact lt_irrefl _ h
            · exact lt_asymm h ((hΦΨ_iff t ht x hx).mpr hlt)
          · intro h
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hlt
            · rw [heq, hΦΨ_eq t ht] at h; exact lt_irrefl _ h
            · exact lt_asymm h ((hΦΨ_iff t ht x hx).mp hlt)
        by_cases htx : t < Ψ x
        · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hiff.mpr htx, hx⟩), one_mul,
            Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht, htx⟩)]
        · rw [Set.indicator_of_notMem (fun (h : x ∈ Ioo (Φ t) 0) => htx (hiff.mp h.1)), zero_mul,
            Set.indicator_of_notMem (fun (h : t ∈ Ioo 0 (Ψ x)) => htx h.2)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr2, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
      have hsplit : (∫ t in Ioo (0 : ℝ) (Ψ x), p t) = 1 - ∫ t in Ioi (Ψ x), p t := by
        have hu : Ioc (0 : ℝ) (Ψ x) ∪ Ioi (Ψ x) = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (hΨ_pos x hx).le
        have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hp_int.mono_set Ioc_subset_Ioi_self) (hp_int.mono_set (Ioi_subset_Ioi (hΨ_pos x hx).le))
        rw [hu, hp_mass, integral_Ioc_eq_integral_Ioo] at hadd; linarith
      rw [← hsplit, ofReal_integral_eq_lintegral_ofReal (hp_int.mono_set Ioo_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hp_nn t ht.1)]
      exact (lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hp_eq).mono
        fun t ht => by rw [ht])).symm
    have hS_anti : Antitone (fun t : ℝ => ∫ s in Ioi (max t 0), p s) := fun u v huv =>
      setIntegral_mono_set (hp_int.mono_set (Ioi_subset_Ioi (le_max_right u 0)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hp_nn s (lt_of_le_of_lt (le_max_right u 0) hs))
        (Eventually.of_forall (Ioi_subset_Ioi (max_le_max_right 0 huv)))
    have hΨm : Measurable Ψ := measurable_id.neg.pow_const (-(4 / 3 : ℝ))
    have hmeas_Iio : AEStronglyMeasurable (fun x => 1 - ∫ t in Ioi (Ψ x), p t) (volume.restrict (Iio 0)) := by
      refine ((measurable_const (a := (1 : ℝ))).sub (hS_anti.measurable.comp hΨm)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      dsimp only [Pi.sub_apply, Function.comp_apply]
      rw [max_eq_left (hΨ_pos x hx).le]
    have hnn_Iio : ∀ x ∈ Iio (0 : ℝ), 0 ≤ 1 - ∫ t in Ioi (Ψ x), p t := fun x hx => by
      have hle : (∫ t in Ioi (Ψ x), p t) ≤ ∫ t in Ioi (0 : ℝ), p t :=
        setIntegral_mono_set hp_int (ae_restrict_of_forall_mem measurableSet_Ioi hp_nn)
          (Eventually.of_forall (Ioi_subset_Ioi (hΨ_pos x hx).le))
      linarith
    have hint_Iio : IntegrableOn (fun x => 1 - ∫ t in Ioi (Ψ x), p t) (Iio 0) := by
      refine ⟨hmeas_Iio, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : (∫⁻ x in Iio (0 : ℝ), ‖1 - ∫ t in Ioi (Ψ x), p t‖ₑ) =
          ∫⁻ x in Iio (0 : ℝ), ENNReal.ofReal (1 - ∫ t in Ioi (Ψ x), p t) :=
        setLIntegral_congr_fun measurableSet_Iio fun x hx => Real.eNorm_eq_ofReal (hnn_Iio x hx)
      rw [hcongr, ← hl_eq]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_Iio, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_Iio
      (ae_restrict_of_forall_mem measurableSet_Iio hnn_Iio)
    rw [← hl_eq] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Iio hnn_Iio)
      (setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.rpow_nonneg ht.le _) (hp_nn t ht))).mp h1).symm
  -- Step D: For every a < 0, ∫ max(Φ t - a, 0) p₁ ≤ ∫ max(Φ t - a, 0) p₂
  have hneg1 := hneg_formula p₁ hp₁_nn hp₁_int hp₁_mass hp₁_neg
  have hneg2 := hneg_formula p₂ hp₂_nn hp₂_int hp₂_mass hp₂_neg
  have hΔ_int_Iio : IntegrableOn (fun x => ΔS (Ψ x)) (Iio 0) := by
    have heq : (fun x => ΔS (Ψ x)) = fun x => (1 - ∫ t in Ioi (Ψ x), p₂ t) - (1 - ∫ t in Ioi (Ψ x), p₁ t) := by
      funext x; simp only [ΔS, S₁, S₂]; ring
    rw [heq]
    exact hneg2.1.sub hneg1.1
  have hΔ_Iio_nonpos : (∫ x in Iio (0 : ℝ), ΔS (Ψ x)) ≤ 0 := by
    have heq : (fun x => ΔS (Ψ x)) = fun x => (1 - ∫ t in Ioi (Ψ x), p₂ t) - (1 - ∫ t in Ioi (Ψ x), p₁ t) := by
      funext x; simp only [ΔS, S₁, S₂]; ring
    rw [heq, integral_sub hneg2.1 hneg1.1, ← hneg1.2, ← hneg2.2]
    have h1 : (∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₁ t) =
        -(∫ t in Ioi (0 : ℝ), t ^ (-(3 / 4 : ℝ)) * p₁ t) := by
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    have h2 : (∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₂ t) =
        -(∫ t in Ioi (0 : ℝ), t ^ (-(3 / 4 : ℝ)) * p₂ t) := by
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    linarith
  obtain ⟨tstar, htstar0, hΔ_pos, hΔ_neg⟩ := hcross
  have hmax_le_all : ∀ a < (0 : ℝ),
      (∫ t in Ioi (0 : ℝ), max (Φ t - a) 0 * p₁ t) ≤
        ∫ t in Ioi (0 : ℝ), max (Φ t - a) 0 * p₂ t := by
    intro a ha
    rw [(hmax_formula p₁ hp₁_nn hp₁_int a ha).2, (hmax_formula p₂ hp₂_nn hp₂_int a ha).2]
    have hS1_int : IntegrableOn (fun x => ∫ t in Ioi (Ψ x), p₁ t) (Ioo a 0) := by
      have heq : (fun x => ∫ t in Ioi (Ψ x), p₁ t) = fun x => 1 - (1 - ∫ t in Ioi (Ψ x), p₁ t) := by
        funext x; ring
      rw [heq]
      exact (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).sub
        (hneg1.1.mono_set Ioo_subset_Iio_self)
    have hS2_int : IntegrableOn (fun x => ∫ t in Ioi (Ψ x), p₂ t) (Ioo a 0) := by
      have heq : (fun x => ∫ t in Ioi (Ψ x), p₂ t) = fun x => 1 - (1 - ∫ t in Ioi (Ψ x), p₂ t) := by
        funext x; ring
      rw [heq]
      exact (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).sub
        (hneg2.1.mono_set Ioo_subset_Iio_self)
    suffices (∫ x in Ioo a 0, ΔS (Ψ x)) ≤ 0 by
      have hsub : (∫ x in Ioo a 0, ΔS (Ψ x)) =
          (∫ x in Ioo a 0, ∫ t in Ioi (Ψ x), p₁ t) - (∫ x in Ioo a 0, ∫ t in Ioi (Ψ x), p₂ t) :=
        integral_sub hS1_int hS2_int
      linarith
    rcases eq_or_lt_of_le htstar0 with rfl | htstar_pos
    · exact setIntegral_nonpos measurableSet_Ioo fun x hx => hΔ_neg (Ψ x) (hΨ_pos x hx.2)
    · set xstar := Φ tstar
      have hxstar_neg : xstar < 0 := hΦ_neg tstar htstar_pos
      rcases le_or_gt xstar a with hxa | hax
      · refine setIntegral_nonpos measurableSet_Ioo fun x hx => ?_
        have hΨ_gt : tstar < Ψ x := by
          rw [← hΦΨ_eq tstar htstar_pos]
          exact hΨ_strictMono xstar x hxstar_neg hx.2 (lt_of_le_of_lt hxa hx.1)
        exact hΔ_neg (Ψ x) hΨ_gt
      · -- a < xstar: split Iio 0 = Iic a ∪ Ioo a 0
        have hu : Iic a ∪ Ioo a 0 = Iio 0 := Set.Iic_union_Ioo_eq_Iio ha
        have hd : Disjoint (Iic a) (Ioo a 0) :=
          Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1 hx2.1
        have hadd := setIntegral_union hd measurableSet_Ioo
          (hΔ_int_Iio.mono_set (Iic_subset_Iio.mpr ha)) (hΔ_int_Iio.mono_set Ioo_subset_Iio_self)
        rw [hu] at hadd
        have hleft : 0 ≤ ∫ x in Iic a, ΔS (Ψ x) := by
          refine setIntegral_nonneg measurableSet_Iic fun x hx => ?_
          have hx_neg : x < 0 := lt_of_le_of_lt hx ha
          have hΨ_lt : Ψ x < tstar := by
            rw [← hΦΨ_eq tstar htstar_pos]
            exact hΨ_strictMono x xstar hx_neg hxstar_neg (lt_of_le_of_lt hx hax)
          exact hΔ_pos (Ψ x) ⟨hΨ_pos x hx_neg, hΨ_lt⟩
        linarith
  -- Step E: Approximate w by convexApproxIio and pass to the limit by DCT
  obtain ⟨hL_nn, hL_le, hbounds, hdiff_nn, htend⟩ := convexApproxIio_props hw_conv hw_mono hw_nn
  set L := sInf (w '' Iio 0)
  have hineq_m : ∀ (m : ℕ), 2 ≤ m →
      (∫ t in Ioi (0 : ℝ), convexApproxIio w L m (Φ t) * p₁ t) ≤
        ∫ t in Ioi (0 : ℝ), convexApproxIio w L m (Φ t) * p₂ t := by
    intro m hm
    set N := m * m - 1
    set x : ℕ → ℝ := fun k => -(m : ℝ) + (k : ℝ) / m
    set s : ℕ → ℝ := fun k => if k = 0 then 0 else (m : ℝ) * (w (x k) - w (x (k - 1)))
    have hx_neg : ∀ k ∈ Finset.Icc 1 N, x k < 0 := fun k hk => by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hkm : k < m * m := by
        have := (Finset.mem_Icc.mp hk).2
        have : 1 ≤ m * m := by nlinarith
        omega
      have hdiv : (k : ℝ) / m < m := (div_lt_iff₀ hm_pos).mpr (by exact_mod_cast hkm)
      simp only [x]; linarith
    have hexp : ∀ (p : ℝ → ℝ), (∀ t ∈ Ioi (0 : ℝ), 0 ≤ p t) → IntegrableOn p (Ioi 0) →
        (∫ t in Ioi (0 : ℝ), p t) = 1 →
        (∫ t in Ioi (0 : ℝ), convexApproxIio w L m (Φ t) * p t) =
          L + ∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) *
            ∫ t in Ioi (0 : ℝ), max (Φ t - x k) 0 * p t := by
      intro p hp_nn hp_int hp_mass
      have heq : (fun t => convexApproxIio w L m (Φ t) * p t) =
          (fun t => L * p t + ∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * (max (Φ t - x k) 0 * p t)) := by
        funext t
        change (L + ∑ k ∈ Finset.Icc 1 N, (s k - s (k - 1)) * max (Φ t - x k) 0) * p t = _
        simp only [add_mul, Finset.sum_mul, mul_assoc]
      rw [heq, integral_add (hp_int.const_mul L)
        (integrable_finsetSum _ fun k hk => ((hmax_formula p hp_nn hp_int (x k) (hx_neg k hk)).1).const_mul _),
        integral_const_mul, hp_mass, mul_one,
        integral_finsetSum _ fun k hk => ((hmax_formula p hp_nn hp_int (x k) (hx_neg k hk)).1).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [hexp p₁ hp₁_nn hp₁_int hp₁_mass, hexp p₂ hp₂_nn hp₂_int hp₂_mass]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
    exact mul_le_mul_of_nonneg_left (hmax_le_all (x k) (hx_neg k hk)) (hdiff_nn m hm k hk)
  have hdct : ∀ (p : ℝ → ℝ), (∀ t ∈ Ioi (0 : ℝ), 0 ≤ p t) → IntegrableOn p (Ioi 0) →
      IntegrableOn (fun t => w (Φ t) * p t) (Ioi 0) →
      Tendsto (fun m : ℕ => ∫ t in Ioi (0 : ℝ), convexApproxIio w L (m + 2) (Φ t) * p t) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), w (Φ t) * p t)) := by
    intro p hp_nn hp_int hw_int
    refine tendsto_integral_of_dominated_convergence (fun t => w (Φ t) * p t) ?_ hw_int ?_ ?_
    · intro m
      have hΦ_cont : ContinuousOn Φ (Ioi 0) :=
        fun t ht => (continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))).continuousWithinAt.neg
      have hconv_cont : Continuous (fun z : ℝ => convexApproxIio w L (m + 2) z) := by
        unfold convexApproxIio
        refine continuous_const.add ?_
        exact Finset.induction_on (Finset.Icc 1 ((m + 2) * (m + 2) - 1)) (by simp [continuous_const])
          (fun a s ha ih => by
            simp only [Finset.sum_insert ha]
            exact (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).add ih)
      exact ((hconv_cont.comp_continuousOn hΦ_cont).aestronglyMeasurable measurableSet_Ioi).mul
        hp_int.aestronglyMeasurable
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hb := hbounds (m + 2) (by omega) (Φ t) (hΦ_neg t ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_trans hL_nn hb.1) (hp_nn t ht))]
      exact mul_le_mul_of_nonneg_right hb.2 (hp_nn t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (htend (Φ t) (hΦ_neg t ht)).mul_const (p t)
  exact le_of_tendsto_of_tendsto (hdct p₁ hp₁_nn hp₁_int hw_int₁)
    (hdct p₂ hp₂_nn hp₂_int hw_int₂)
    (Filter.Eventually.of_forall fun m => hineq_m (m + 2) (by omega))

/-! ## Section 4: Step 2 — Superlevel Interval Mixture (`AdmissibleCondII`) -/

/-- For any 1D marginal `ρ` of an isotropic even log-concave law and any `φ` satisfying
`AdmissibleCondII`, `E[φ(I)] ≤ E[φ(L)]`. -/
private lemma unifIntervalExp_le_marg_of_condII {ρ : ℝ → ℝ} (hρ : Marg1DProps ρ)
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) (hII : AdmissibleCondII φ)
    (hint_φ : IntegrableOn (fun s => φ s * (2 * ρ s)) (Ioi 0)) :
    unifIntervalExp φ ≤ ∫ s in Ioi (0 : ℝ), φ s * (2 * ρ s) := by
  set rEnn : ℝ → ℝ≥0∞ := fun y => volume {s : ℝ | 0 < s ∧ y < ρ s} with hrEnn_def
  set r : ℝ → ℝ := fun y => (rEnn y).toReal with hr_def
  have hrEnn_anti : Antitone rEnn := fun a b hab =>
    measure_mono fun s hs => ⟨hs.1, lt_of_le_of_lt hab hs.2⟩
  have hr_meas : Measurable r := hrEnn_anti.measurable.ennreal_toReal
  have hr_nn : ∀ y, 0 ≤ r y := fun _ => ENNReal.toReal_nonneg
  -- For y > 0, {s | 0 < s ∧ y < ρ s} is bounded above and equals Ioo 0 (r y) a.e.
  have hslice_ae : ∀ y > (0 : ℝ),
      rEnn y ≠ ⊤ ∧ ({s : ℝ | 0 < s ∧ y < ρ s} : Set ℝ) =ᵐ[volume] Ioo 0 (r y) := by
    intro y hy
    obtain ⟨C, c, hC, hc, hdec⟩ := hρ.exp_decay
    set S : Set ℝ := {s : ℝ | 0 < s ∧ y < ρ s}
    have hbdd : BddAbove (S ∪ {0}) := by
      -- For s ≥ max 0 ((log (C / y) + 1) / c), ρ s ≤ C * exp(-c * s) < y
      set M := max 0 ((Real.log (C / y) + 1) / c)
      refine ⟨M, fun s hs => ?_⟩
      rcases hs with ⟨hs0, hsy⟩ | rfl
      · by_contra hgt; push Not at hgt
        have h1 : (Real.log (C / y) + 1) / c < s := lt_of_le_of_lt (le_max_right _ _) hgt
        have h2 : Real.log (C / y) + 1 < c * s := by
          have := (div_lt_iff₀ hc).mp h1; linarith
        have h3 : C * Real.exp (-c * s) < y := by
          have h4 : Real.exp (-c * s) < y / C := by
            rw [← Real.lt_log_iff_exp_lt (div_pos hy hC), Real.log_div hy.ne' hC.ne']
            have h5 : Real.log (C / y) = Real.log C - Real.log y := Real.log_div hC.ne' hy.ne'
            linarith
          have hmul := mul_lt_mul_of_pos_left h4 hC
          rw [mul_div_cancel₀ y hC.ne'] at hmul
          exact hmul
        linarith [hdec s hs0.le]
      · exact le_max_left _ _
    set R := sSup (S ∪ {0})
    have hR0 : 0 ≤ R := le_csSup hbdd (Or.inr rfl)
    have hIoo_sub : Ioo 0 R ⊆ S := fun s hs => by
      obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup ⟨0, Or.inr rfl⟩ hs.2
      rcases hs' with ⟨_, hs'y⟩ | rfl
      · exact ⟨hs.1, lt_of_lt_of_le hs'y (hρ.antitone hs.1.le (le_trans hs.1.le hss'.le) hss'.le)⟩
      · linarith [hs.1]
    have hS_sub : S ⊆ Ioc 0 R := fun s hs =>
      ⟨hs.1, le_csSup hbdd (Or.inl hs)⟩
    have hvol_eq : volume S = ENNReal.ofReal R := by
      have h1 : volume (Ioo (0 : ℝ) R) ≤ volume S := measure_mono hIoo_sub
      have h2 : volume S ≤ volume (Ioc (0 : ℝ) R) := measure_mono hS_sub
      rw [Real.volume_Ioo, sub_zero] at h1
      rw [Real.volume_Ioc, sub_zero] at h2
      exact le_antisymm h2 h1
    have hne_top : rEnn y ≠ ⊤ := by
      change volume S ≠ ⊤; rw [hvol_eq]; exact ENNReal.ofReal_ne_top
    have hr_eq : r y = R := by
      change (volume S).toReal = R; rw [hvol_eq, ENNReal.toReal_ofReal hR0]
    refine ⟨hne_top, ?_⟩
    rw [hr_eq]
    have hdiff_sub : symmDiff S (Ioo 0 R) ⊆ {R} := by
      intro s hs
      simp only [symmDiff, mem_union, Set.mem_sdiff] at hs
      rcases hs with ⟨hsS, hsnot⟩ | ⟨hsIoo, hsnot⟩
      · have hsIoc := hS_sub hsS
        have : s = R := le_antisymm hsIoc.2 (by
          by_contra hlt; push Not at hlt; exact hsnot ⟨hsIoc.1, hlt⟩)
        exact this
      · exact absurd (hIoo_sub hsIoo) hsnot
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun s hs => hdiff_sub (Or.inl hs)) (measure_singleton R),
      measure_mono_null (fun s hs => hdiff_sub (Or.inr hs)) (measure_singleton R)⟩
  -- Master Tonelli identity for nonnegative measurable f : ℝ → ℝ≥0∞
  have htonelli : ∀ (f : ℝ → ℝ≥0∞), Measurable f →
      (∫⁻ s in Ioi (0 : ℝ), f s * ENNReal.ofReal (2 * ρ s)) =
        ∫⁻ y in Ioo (0 : ℝ) (ρ 0), 2 * ∫⁻ s in Ioo (0 : ℝ) (r y), f s := by
    intro f hf
    have hstep1 : (∫⁻ s in Ioi (0 : ℝ), f s * ENNReal.ofReal (2 * ρ s)) =
        2 * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in Ioo (0 : ℝ) (ρ 0),
          (Ioo (0 : ℝ) (ρ s)).indicator (fun _ => (1 : ℝ≥0∞)) y * f s := by
      have h2 : (∫⁻ s in Ioi (0 : ℝ), f s * ENNReal.ofReal (2 * ρ s)) =
          2 * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (ρ s) * f s := by
        rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), show ENNReal.ofReal 2 = 2 by norm_num]
        ring
      rw [h2]; congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hρs_le : ρ s ≤ ρ 0 := hρ.antitone Set.self_mem_Ici hs.le hs.le
      have hvol : ENNReal.ofReal (ρ s) =
          ∫⁻ y in Ioo (0 : ℝ) (ρ 0), (Ioo (0 : ℝ) (ρ s)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Ioo_inter_Ioo, max_self, min_eq_left hρs_le, setLIntegral_const, one_mul,
          Real.volume_Ioo, sub_zero]
      rw [hvol, ← lintegral_mul_const _ (measurable_const.indicator measurableSet_Ioo)]
    rw [hstep1]
    have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
        (Ioo (0 : ℝ) (ρ p.1)).indicator (fun _ => (1 : ℝ≥0∞)) p.2 * f p.1) := by
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < ρ p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (hρ.measurable.comp measurable_fst))
      have heq : (fun p : ℝ × ℝ =>
          (Ioo (0 : ℝ) (ρ p.1)).indicator (fun _ => (1 : ℝ≥0∞)) p.2 * f p.1) =
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < ρ p.1}.indicator (fun p => f p.1) := by
        funext ⟨s, y⟩; by_cases h : 0 < y ∧ y < ρ s <;> simp [h]
      rw [heq]
      exact (hf.comp measurable_fst).indicator hset
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable,
      ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    congr 1
    have hcongr : ∀ s ∈ Ioi (0 : ℝ),
        (Ioo (0 : ℝ) (ρ s)).indicator (fun _ => (1 : ℝ≥0∞)) y * f s =
        {s : ℝ | 0 < s ∧ y < ρ s}.indicator f s := fun s hs => by
      by_cases hyρ : y < ρ s
      · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hy.1, hyρ⟩), one_mul,
          Set.indicator_of_mem (show s ∈ {s : ℝ | 0 < s ∧ y < ρ s} from ⟨hs, hyρ⟩)]
      · rw [Set.indicator_of_notMem (fun (h : y ∈ Ioo 0 (ρ s)) => hyρ h.2), zero_mul,
          Set.indicator_of_notMem (fun (h : s ∈ {s : ℝ | 0 < s ∧ y < ρ s}) => hyρ h.2)]
    have hset_meas : MeasurableSet {s : ℝ | 0 < s ∧ y < ρ s} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_const hρ.measurable)
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator hset_meas,
      Measure.restrict_restrict hset_meas,
      Set.inter_eq_left.mpr (show {s : ℝ | 0 < s ∧ y < ρ s} ⊆ Ioi 0 from fun s hs => hs.1),
      Measure.restrict_congr_set (hslice_ae y hy.1).2]
  -- Define probability measure μ on ℝ supported on Ioo 0 (ρ 0) with density 2 * r y
  set μ : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) (ρ 0))).withDensity (fun y => ENNReal.ofReal (2 * r y))
  have hμ_univ : μ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 := htonelli (fun _ => 1) measurable_const
    simp only [one_mul, setLIntegral_const, Real.volume_Ioo, sub_zero] at h1
    have hmass : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (2 * ρ s)) = 1 := by
      have hint_2ρ : IntegrableOn (fun s => 2 * ρ s) (Ioi 0) := by
        have hdom := integrableOn_pow_mul_marg hρ 0
        simpa using hdom
      rw [← ofReal_integral_eq_lintegral_ofReal hint_2ρ
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ =>
          show (0 : ℝ) ≤ 2 * ρ s by linarith [hρ.nonneg s]),
        hρ.mass_Ioi, ENNReal.ofReal_one]
    rw [hmass] at h1
    rw [h1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), show ENNReal.ofReal 2 = 2 by norm_num]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  -- Second moment of r under μ: ∫ y, r y ^ 2 ∂μ = 3
  have hr2_int_and_eq : Integrable (fun y => r y ^ 2) μ ∧ (∫ y, r y ^ 2 ∂μ) = 3 := by
    have h1 := htonelli (fun s => ENNReal.ofReal (s ^ 2))
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
    have hsec_lhs : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (2 * ρ s)) = 1 := by
      have hcongr : ∀ s ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (2 * ρ s) = ENNReal.ofReal (s ^ 2 * (2 * ρ s)) :=
        fun s _ => (ENNReal.ofReal_mul (sq_nonneg s)).symm
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_marg hρ 2)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ =>
            mul_nonneg (sq_nonneg s) (by linarith [hρ.nonneg s])),
        hρ.second_moment_Ioi, ENNReal.ofReal_one]
    have hcube : ∀ y : ℝ, (∫⁻ s in Ioo (0 : ℝ) (r y), ENNReal.ofReal (s ^ 2)) =
        ENNReal.ofReal (r y ^ 3 / 3) := fun y => by
      have hderiv : ∀ s ∈ uIcc 0 (r y), HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := fun s _ => by
        have h := (hasDerivAt_pow 3 s).div_const (3 : ℝ)
        convert h using 1; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_pow 2).intervalIntegrable 0 (r y))
      rw [zero_pow (by norm_num), zero_div, sub_zero,
        intervalIntegral.integral_of_le (hr_nn y), integral_Ioc_eq_integral_Ioo] at hftc
      rw [← hftc, ofReal_integral_eq_lintegral_ofReal
        ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ => sq_nonneg s)]
    simp_rw [hcube] at h1
    rw [hsec_lhs] at h1
    have hlint_r2 : (∫⁻ y, ENNReal.ofReal (r y ^ 2) ∂μ) = ENNReal.ofReal 3 := by
      have hwd := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo (0 : ℝ) (ρ 0)))
        (f := fun y => ENNReal.ofReal (2 * r y))
        (ENNReal.measurable_ofReal.comp (measurable_const.mul hr_meas))
        (g := fun y => ENNReal.ofReal (r y ^ 2))
        (ENNReal.measurable_ofReal.comp (hr_meas.pow_const 2))
      rw [show μ = (volume.restrict (Ioo (0 : ℝ) (ρ 0))).withDensity (fun y => ENNReal.ofReal (2 * r y)) from rfl,
        hwd]
      have h3 : ENNReal.ofReal 3 = 3 * 1 := by norm_num
      rw [h3, h1, ← lintegral_const_mul' _ _ (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
      dsimp only [Pi.mul_apply]
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_mul (by linarith [hr_nn y] : 0 ≤ 2 * r y)]
      congr 1; ring
    have hint_r2 : Integrable (fun y => r y ^ 2) μ := by
      refine ⟨(hr_meas.pow_const 2).aestronglyMeasurable, ?_⟩
      simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _), hlint_r2]
      exact ENNReal.ofReal_lt_top
    have hval := ofReal_integral_eq_lintegral_ofReal hint_r2 (Filter.Eventually.of_forall fun y => sq_nonneg (r y))
    rw [hlint_r2] at hval
    exact ⟨hint_r2, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y => sq_nonneg (r y))
      (by norm_num)).mp hval⟩
  -- Apply htonelli to φ and change variables s = u * r y
  have hφ_meas : Measurable (fun s : ℝ => φ |s|) := admissibleFn_measurable hφ
  have hφ_ton : ENNReal.ofReal (∫ s in Ioi (0 : ℝ), φ s * (2 * ρ s)) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (φ (u * r y)) ∂μ := by
    have h1 := htonelli (fun s => ENNReal.ofReal (φ |s|)) (ENNReal.measurable_ofReal.comp hφ_meas)
    have hlhs : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ |s|) * ENNReal.ofReal (2 * ρ s)) =
        ENNReal.ofReal (∫ s in Ioi (0 : ℝ), φ s * (2 * ρ s)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_φ
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
          mul_nonneg (hφ.2.1 s hs.le) (by linarith [hρ.nonneg s]))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [abs_of_pos hs, ENNReal.ofReal_mul (hφ.2.1 s hs.le)]
    rw [hlhs] at h1
    -- For each y, 2 * ∫⁻ s in Ioo 0 (r y), ofReal (φ |s|) = ofReal (2 * r y) * ∫⁻ u in Ioo 0 1, ofReal (φ (u * r y))
    have hscale : ∀ y : ℝ,
        2 * (∫⁻ s in Ioo (0 : ℝ) (r y), ENNReal.ofReal (φ |s|)) =
        ENNReal.ofReal (2 * r y) * ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ (u * r y)) := fun y => by
      rcases eq_or_lt_of_le (hr_nn y) with hry0 | hry_pos
      · simp [← hry0]
      · have hcont : ContinuousOn (fun s => φ s) (Icc 0 (r y)) :=
          hφ.1.mono (fun s hs => hs.1)
        have hint_s : IntegrableOn (fun s => φ s) (Ioo 0 (r y)) :=
          hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hint_u : IntegrableOn (fun u => φ (u * r y)) (Ioo 0 1) := by
          have hc : ContinuousOn (fun u => φ (u * r y)) (Icc 0 1) :=
            hφ.1.comp (continuous_id.mul continuous_const).continuousOn
              (fun u hu => mul_nonneg hu.1 hry_pos.le)
          exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hchg : (∫ s in Ioo (0 : ℝ) (r y), φ s) = r y * ∫ u in Ioo (0 : ℝ) 1, φ (u * r y) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hry_pos.le,
            ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
          have hcomp := intervalIntegral.integral_comp_mul_right (f := φ) (a := (0 : ℝ)) (b := 1) hry_pos.ne'
          simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
          rw [hcomp]; field_simp [hry_pos.ne']
        have h1s : (∫⁻ s in Ioo (0 : ℝ) (r y), ENNReal.ofReal (φ |s|)) =
            ENNReal.ofReal (∫ s in Ioo (0 : ℝ) (r y), φ s) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_s
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => hφ.2.1 s hs.1.le)]
          exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [abs_of_pos hs.1]
        have h1u : (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ (u * r y))) =
            ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1, φ (u * r y)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_u
            (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
              hφ.2.1 _ (mul_nonneg hu.1.le hry_pos.le))).symm
        rw [h1s, h1u, hchg, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * r y)]
        congr 1; ring
    rw [h1]
    have h2 : (∫⁻ y in Ioo (0 : ℝ) (ρ 0), 2 * ∫⁻ s in Ioo (0 : ℝ) (r y), ENNReal.ofReal (φ |s|)) =
        ∫⁻ y, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ (u * r y))) ∂μ := by
      have hmeas_y : Measurable (fun y => ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ (u * r y))) := by
        have hm2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (φ |p.1 * r p.2|)) :=
          ENNReal.measurable_ofReal.comp (hφ_meas.comp (measurable_fst.mul (hr_meas.comp measurable_snd)))
        have hcongr : (fun y => ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ (u * r y))) =
            fun y => ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ |u * r y|) := by
          funext y
          refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
          rw [abs_of_nonneg (mul_nonneg hu.1.le (hr_nn y))]
        rw [hcongr]
        exact hm2.lintegral_prod_left'
      have hwd := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo (0 : ℝ) (ρ 0)))
        (f := fun y => ENNReal.ofReal (2 * r y))
        (ENNReal.measurable_ofReal.comp (measurable_const.mul hr_meas))
        (g := fun y => ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ (u * r y)))
        hmeas_y
      rw [show μ = (volume.restrict (Ioo (0 : ℝ) (ρ 0))).withDensity (fun y => ENNReal.ofReal (2 * r y)) from rfl,
        hwd]
      exact setLIntegral_congr_fun measurableSet_Ioo fun y _ => hscale y
    rw [h2]
    -- Swap u and y integrals by Tonelli
    have hmeas_prod : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (φ |p.2 * r p.1|)) :=
      ENNReal.measurable_ofReal.comp (hφ_meas.comp (measurable_snd.mul (hr_meas.comp measurable_fst)))
    have hsw1 : (∫⁻ y, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ (u * r y))) ∂μ) =
        ∫⁻ y, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (φ |u * r y|)) ∂μ :=
      lintegral_congr fun y => setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
        rw [abs_of_nonneg (mul_nonneg hu.1.le (hr_nn y))]
    have hsw3 : (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (φ |u * r y|) ∂μ) =
        ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (φ (u * r y)) ∂μ :=
      setLIntegral_congr_fun measurableSet_Ioo fun u hu => lintegral_congr fun y => by
        rw [abs_of_nonneg (mul_nonneg hu.1.le (hr_nn y))]
    rw [hsw1, ← hsw3]
    exact lintegral_lintegral_swap (hmeas_prod.aemeasurable (μ := μ.prod (volume.restrict (Ioo (0 : ℝ) 1))))
  -- Apply Jensen's inequality for a.e. u ∈ Ioo 0 1
  have hfin_ae : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (∫⁻ y, ENNReal.ofReal (φ (u * r y)) ∂μ) ≠ ⊤ := by
    have hlt : (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (φ (u * r y)) ∂μ) < ⊤ := by
      rw [← hφ_ton]; exact ENNReal.ofReal_lt_top
    have haemeas : AEMeasurable (fun u => ∫⁻ y, ENNReal.ofReal (φ (u * r y)) ∂μ)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (φ |p.1 * r p.2|)) :=
        ENNReal.measurable_ofReal.comp (hφ_meas.comp (measurable_fst.mul (hr_meas.comp measurable_snd)))
      refine (Measurable.lintegral_prod_right' (ν := μ) hm).aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact lintegral_congr fun y => by rw [abs_of_nonneg (mul_nonneg hu.1.le (hr_nn y))]
    exact (ae_lt_top' haemeas hlt.ne).mono fun u hu => hu.ne
  have hjensen : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal (φ (u * Real.sqrt 3)) ≤ ∫⁻ y, ENNReal.ofReal (φ (u * r y)) ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hfin_ae] with u hu hfin
    set gu : ℝ → ℝ := fun z => φ (Real.sqrt (u ^ 2 * z))
    have hgu_conv : ConvexOn ℝ (Ici 0) gu := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      have hψ := hII.1.2 (mul_nonneg (sq_nonneg u) hx) (mul_nonneg (sq_nonneg u) hy) ha hb hab
      have heq : a • (u ^ 2 * x) + b • (u ^ 2 * y) = u ^ 2 * (a • x + b • y) := by
        simp only [smul_eq_mul]; ring
      simpa only [gu, heq] using hψ
    have hgu_cont : ContinuousOn gu (Ici 0) :=
      hφ.1.comp (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
        (fun z _ => Real.sqrt_nonneg _)
    have hgu_eq : ∀ y, gu (r y ^ 2) = φ (u * r y) := fun y => by
      simp only [gu, ← mul_pow, Real.sqrt_sq (mul_nonneg hu.1.le (hr_nn y))]
    have hgu_int : Integrable (gu ∘ fun y => r y ^ 2) μ := by
      have hcomp : (gu ∘ fun y => r y ^ 2) = fun y => φ (u * r y) := funext hgu_eq
      rw [hcomp]
      refine ⟨?_, ?_⟩
      · have h1 : (fun y => φ (u * r y)) = fun y => φ |u * r y| :=
          funext fun y => by rw [abs_of_nonneg (mul_nonneg hu.1.le (hr_nn y))]
        rw [h1]
        exact (hφ_meas.comp (measurable_const.mul hr_meas)).aestronglyMeasurable
      · simp only [HasFiniteIntegral,
          Real.eNorm_eq_ofReal (hφ.2.1 _ (mul_nonneg hu.1.le (hr_nn _)))]
        exact lt_top_iff_ne_top.mpr hfin
    have hj := hgu_conv.map_integral_le hgu_cont isClosed_Ici
      (Filter.Eventually.of_forall fun y => sq_nonneg (r y)) hr2_int_and_eq.1 hgu_int
    rw [hr2_int_and_eq.2] at hj
    have hgu3 : gu 3 = φ (u * Real.sqrt 3) := by
      simp only [gu, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.1.le]
    rw [hgu3] at hj
    have hcomp : (fun y => gu (r y ^ 2)) = fun y => φ (u * r y) := funext hgu_eq
    rw [hcomp] at hj
    calc ENNReal.ofReal (φ (u * Real.sqrt 3))
        ≤ ENNReal.ofReal (∫ y, φ (u * r y) ∂μ) := ENNReal.ofReal_le_ofReal hj
      _ = ∫⁻ y, ENNReal.ofReal (φ (u * r y)) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal (by rwa [← hcomp])
            (Filter.Eventually.of_forall fun y => hφ.2.1 _ (mul_nonneg hu.1.le (hr_nn y)))
  -- Integrate Jensen inequality over u ∈ Ioo 0 1
  have hfinal_enn : ENNReal.ofReal (unifIntervalExp φ) ≤
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), φ s * (2 * ρ s)) := by
    rw [hφ_ton]
    have hunif_eq : unifIntervalExp φ = ∫ u in Ioo (0 : ℝ) 1, φ (u * Real.sqrt 3) := by
      unfold unifIntervalExp
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (Real.sqrt_nonneg 3),
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hcomp := intervalIntegral.integral_comp_mul_right (f := φ) (a := (0 : ℝ)) (b := 1)
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
      simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
      rw [hcomp]
    have hint_u : IntegrableOn (fun u => φ (u * Real.sqrt 3)) (Ioo 0 1) := by
      have hc : ContinuousOn (fun u => φ (u * Real.sqrt 3)) (Icc 0 1) :=
        hφ.1.comp (continuous_id.mul continuous_const).continuousOn
          (fun u hu => mul_nonneg hu.1 (Real.sqrt_nonneg 3))
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hunif_eq, ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
        hφ.2.1 _ (mul_nonneg hu.1.le (Real.sqrt_nonneg 3)))]
    exact lintegral_mono_ae hjensen
  exact (ENNReal.ofReal_le_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (hφ.2.1 s hs.le) (by linarith [hρ.nonneg s]))).mp hfinal_enn

/-! ## Section 5: Step 3 — Survival Function Comparison (`AdmissibleCondI`) -/

/-- Auxiliary FTC identity: `∫ u in Ioo 0 R, 2 * u * (1 - u / R)^k = 2 * R^2 / ((k + 1) * (k + 2))`. -/
private lemma integral_two_mul_one_sub_div_pow {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (∫ u in Ioo (0 : ℝ) R, 2 * u * (1 - u / R) ^ k) =
      2 * R ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set F : ℝ → ℝ := fun u =>
    -(2 * R / ((k : ℝ) + 1)) * u * (1 - u / R) ^ (k + 1) -
      (2 * R ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (1 - u / R) ^ (k + 2)
  have hderiv : ∀ u ∈ uIcc 0 R, HasDerivAt F (2 * u * (1 - u / R) ^ k) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x / R) (-(1 / R)) u := by
      have := ((hasDerivAt_id u).div_const R).const_sub 1
      convert this using 1
      funext x; simp
    have hp1 : HasDerivAt (fun x : ℝ => (1 - x / R) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - u / R) ^ k * (-(1 / R))) u := by
      have := h1.pow (k + 1)
      convert this using 1; simp
    have hp2 : HasDerivAt (fun x : ℝ => (1 - x / R) ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * (1 - u / R) ^ (k + 1) * (-(1 / R))) u := by
      have := h1.pow (k + 2)
      convert this using 1; simp [show k + 2 - 1 = k + 1 by omega]
    have ht1 : HasDerivAt (fun x : ℝ => -(2 * R / ((k : ℝ) + 1)) * x * (1 - x / R) ^ (k + 1))
        (-(2 * R / ((k : ℝ) + 1)) * 1 * (1 - u / R) ^ (k + 1) +
          -(2 * R / ((k : ℝ) + 1)) * u * (((k + 1 : ℕ) : ℝ) * (1 - u / R) ^ k * (-(1 / R)))) u :=
      ((hasDerivAt_id u).const_mul _).mul hp1
    have ht2 : HasDerivAt (fun x : ℝ => (2 * R ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * (1 - x / R) ^ (k + 2))
        ((2 * R ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
          (((k + 2 : ℕ) : ℝ) * (1 - u / R) ^ (k + 1) * (-(1 / R)))) u :=
      hp2.const_mul _
    convert ht1.sub ht2 using 1
    push_cast
    field_simp [hR.ne', hk1.ne', hk2.ne']
    ring
  have hcont : IntervalIntegrable (fun u : ℝ => 2 * u * (1 - u / R) ^ k) volume 0 R :=
    ((continuous_const.mul continuous_id).mul
      ((continuous_const.sub (continuous_id.div_const R)).pow k)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]
  simp only [F, div_self hR.ne', sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero,
    one_pow, mul_zero, mul_one, zero_sub, sub_neg_eq_add, zero_add]

/-- Tail integral and second moment of `D ~ Exp(√2)`. -/
private lemma densRefD_props :
    let fD : ℝ → ℝ := fun t => Real.sqrt 2 * Real.exp (-(Real.sqrt 2) * t)
    (∀ t ∈ Ioi (0 : ℝ), 0 ≤ fD t) ∧
    IntegrableOn fD (Ioi 0) ∧
    (∀ u ≥ (0 : ℝ), (∫ t in Ioi u, fD t) = Real.exp (-(Real.sqrt 2) * u)) ∧
    IntegrableOn (fun t => t ^ 2 * fD t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ 2 * fD t) = 1 ∧
    (∀ k : ℕ, IntegrableOn (fun t => t ^ k * fD t) (Ioi 0)) := by
  set a := Real.sqrt 2 with ha_def
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have ha_sq : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set fD : ℝ → ℝ := fun t => a * Real.exp (-a * t)
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fD t := fun t _ => mul_nonneg ha_pos.le (Real.exp_pos _).le
  have hint : IntegrableOn fD (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha_pos) 0).const_mul a
  have htail : ∀ u ≥ (0 : ℝ), (∫ t in Ioi u, fD t) = Real.exp (-a * u) := fun u _ => by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha_pos) u]
    field_simp [ha_pos.ne']
  have hpow : ∀ k : ℕ, IntegrableOn (fun t => t ^ k * fD t) (Ioi 0) := fun k => by
    have h : IntegrableOn (fun t => a * (t ^ k * Real.exp (-a * t))) (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg ha_pos k).const_mul a
    exact IntegrableOn.congr_fun h (fun t _ => by simp only [fD]; ring) measurableSet_Ioi
  have hsec : (∫ t in Ioi (0 : ℝ), t ^ 2 * fD t) = 1 := by
    -- Direct FTC on G(t) = -(t^2 + a * t + 1) * exp (-a * t)
    set G : ℝ → ℝ := fun t => -(t ^ 2 + a * t + 1) * Real.exp (-a * t)
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G (t ^ 2 * fD t) t := fun t _ => by
      have hp : HasDerivAt (fun x : ℝ => -(x ^ 2 + a * x + 1)) (-(2 * t + a)) t := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          convert hasDerivAt_pow 2 t using 1; ring
        have h2 : HasDerivAt (fun x : ℝ => a * x) a t := by
          convert (hasDerivAt_id t).const_mul a using 1
          · funext x; simp
          · ring
        have h3 := ((h1.add h2).add_const (1 : ℝ)).neg
        convert h3 using 1
      have he : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
        have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
          convert (hasDerivAt_id t).const_mul (-a) using 1
          · funext x; simp
          · ring
        convert h1.exp using 1; ring
      convert hp.mul he using 1
      simp only [fD]
      have ha2 : a * a = 2 := by rw [← sq, ha_sq]
      calc t ^ 2 * (a * Real.exp (-a * t))
          = (a * t ^ 2 + (a * a - 2) * t) * Real.exp (-a * t) := by rw [ha2]; ring
        _ = -(2 * t + a) * Real.exp (-a * t) + -(t ^ 2 + a * t + 1) * (-a * Real.exp (-a * t)) := by ring
    have htend : Tendsto G atTop (𝓝 0) := by
      -- For t ≥ 0, |G(t)| ≤ (t^2 + a*t + 1) / (1 + (a*t)^3 / 6) → 0
      refine squeeze_zero_norm' (a := fun t => (t ^ 2 + a * t + 1) * (6 / (a ^ 3 * t ^ 3))) ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ t ^ 2 + a * t + 1),
          abs_of_pos (Real.exp_pos _)]
        have hexp : (a * t) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (a * t) :=
          Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha_pos.le ht.le) 3
        have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
        rw [hfac, mul_pow] at hexp
        have hinv : Real.exp (-a * t) ≤ 6 / (a ^ 3 * t ^ 3) := by
          rw [neg_mul, Real.exp_neg]
          have hpos : 0 < a ^ 3 * t ^ 3 / 6 := by positivity
          calc (Real.exp (a * t))⁻¹ ≤ (a ^ 3 * t ^ 3 / 6)⁻¹ :=
                inv_anti₀ hpos hexp
            _ = 6 / (a ^ 3 * t ^ 3) := by rw [inv_div]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      · have h1 : Tendsto (fun t : ℝ => (6 / a ^ 3) * t⁻¹ + (6 / a ^ 2) * (t ^ 2)⁻¹ +
            (6 / a ^ 3) * (t ^ 3)⁻¹) atTop (𝓝 ((6 / a ^ 3) * 0 + (6 / a ^ 2) * 0 + (6 / a ^ 3) * 0)) := by
          refine ((tendsto_inv_atTop_zero.const_mul _).add
            ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul _)).add
            ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))).const_mul _)
        simp only [mul_zero, add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ha_pos.ne', ht.ne']
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hpow 2) htend
    rw [hftc]
    simp [G]
  exact ⟨hnn, hint, htail, hpow 2, hsec, hpow⟩

/-- Step 3 (Density case): `densRefDExp φ ≤ ∫ s in Ioi 0, φ s * (2 * ρ s)` under `AdmissibleCondI`. -/
private lemma densRefDExp_le_marg_of_condI {ρ : ℝ → ℝ} (hρ : Marg1DProps ρ)
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) (hI : AdmissibleCondI φ)
    (hint_φ : IntegrableOn (fun s => φ s * (2 * ρ s)) (Ioi 0)) :
    densRefDExp φ ≤ ∫ s in Ioi (0 : ℝ), φ s * (2 * ρ s) := by
  obtain ⟨hfD_nn, hfD_int, hfD_tail, hfD_sec_int, hfD_sec, hfD_pow⟩ := densRefD_props
  set fD : ℝ → ℝ := fun t => Real.sqrt 2 * Real.exp (-(Real.sqrt 2) * t)
  set S : ℝ → ℝ := fun t => ∫ s in Ioi t, 2 * ρ s
  set SD : ℝ → ℝ := fun t => Real.exp (-(Real.sqrt 2) * t)
  have h2ρ_int : IntegrableOn (fun s => 2 * ρ s) (Ioi 0) := by
    simpa using integrableOn_pow_mul_marg hρ 0
  have h2ρ_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ 2 * ρ s := fun s _ => by linarith [hρ.nonneg s]
  -- S is log-concave on Ici 0 via 1D Prékopa–Leindler
  have hS_logc : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ l : ℝ, 0 < l → l < 1 →
      S t₁ ^ l * S t₂ ^ (1 - l) ≤ S (l * t₁ + (1 - l) * t₂) := by
    intro t₁ t₂ ht₁ ht₂ l hl0 hl1
    have hpl := PDE.PrekopaLeindlerProof.oneDim hl0 hl1
      (f := (Ioi t₁).indicator (fun s => ENNReal.ofReal (2 * ρ s)))
      (g := (Ioi t₂).indicator (fun s => ENNReal.ofReal (2 * ρ s)))
      (k := (Ioi (l * t₁ + (1 - l) * t₂)).indicator (fun s => ENNReal.ofReal (2 * ρ s)))
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul hρ.measurable)).indicator measurableSet_Ioi)
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul hρ.measurable)).indicator measurableSet_Ioi)
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul hρ.measurable)).indicator measurableSet_Ioi)
      fun x y => by
        by_cases hx : x ∈ Ioi t₁
        · by_cases hy : y ∈ Ioi t₂
          · have hxy : l * x + (1 - l) * y ∈ Ioi (l * t₁ + (1 - l) * t₂) := by
              simp only [Set.mem_Ioi] at hx hy ⊢
              nlinarith
            simp only [smul_eq_mul]
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
            have hlc := hρ.logConcave x y l hl0 hl1
            have h2lc : (2 * ρ x) ^ l * (2 * ρ y) ^ (1 - l) ≤ 2 * ρ (l * x + (1 - l) * y) := by
              rw [Real.mul_rpow (by norm_num) (hρ.nonneg x),
                Real.mul_rpow (by norm_num) (hρ.nonneg y)]
              calc (2 : ℝ) ^ l * ρ x ^ l * ((2 : ℝ) ^ (1 - l) * ρ y ^ (1 - l))
                  = ((2 : ℝ) ^ l * (2 : ℝ) ^ (1 - l)) * (ρ x ^ l * ρ y ^ (1 - l)) := by ring
                _ = 2 * (ρ x ^ l * ρ y ^ (1 - l)) := by
                    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel, Real.rpow_one]
                _ ≤ 2 * ρ (l * x + (1 - l) * y) := mul_le_mul_of_nonneg_left hlc (by norm_num)
            calc ENNReal.ofReal (2 * ρ x) ^ l * ENNReal.ofReal (2 * ρ y) ^ (1 - l)
                = ENNReal.ofReal ((2 * ρ x) ^ l * (2 * ρ y) ^ (1 - l)) := by
                  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hρ.nonneg x]) _),
                    ENNReal.ofReal_rpow_of_nonneg (by linarith [hρ.nonneg x]) hl0.le,
                    ENNReal.ofReal_rpow_of_nonneg (by linarith [hρ.nonneg y]) (sub_nonneg.mpr hl1.le)]
              _ ≤ ENNReal.ofReal (2 * ρ (l * x + (1 - l) * y)) := ENNReal.ofReal_le_ofReal h2lc
          · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (sub_pos.mpr hl1), mul_zero]
            exact bot_le
        · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hl0, zero_mul]
          exact bot_le
    have hS_enn : ∀ t ≥ (0 : ℝ), (∫⁻ s, (Ioi t).indicator (fun s => ENNReal.ofReal (2 * ρ s)) s) =
        ENNReal.ofReal (S t) := fun t ht => by
      rw [lintegral_indicator measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal (h2ρ_int.mono_set (Ioi_subset_Ioi ht))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ =>
            show (0 : ℝ) ≤ 2 * ρ s by linarith [hρ.nonneg s])]
    have hcomb_nn : 0 ≤ l * t₁ + (1 - l) * t₂ := by nlinarith
    rw [hS_enn t₁ ht₁, hS_enn t₂ ht₂, hS_enn _ hcomb_nn] at hpl
    have hS_nn : ∀ t ≥ (0 : ℝ), 0 ≤ S t := fun t ht =>
      setIntegral_nonneg measurableSet_Ioi fun s hs => by linarith [hρ.nonneg s]
    have hpl' : ENNReal.ofReal (S t₁ ^ l * S t₂ ^ (1 - l)) ≤
        ENNReal.ofReal (S (l * t₁ + (1 - l) * t₂)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hS_nn t₁ ht₁) _),
        ← ENNReal.ofReal_rpow_of_nonneg (hS_nn t₁ ht₁) hl0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (hS_nn t₂ ht₂) (sub_nonneg.mpr hl1.le)]
      exact hpl
    exact (ENNReal.ofReal_le_ofReal_iff (hS_nn _ hcomb_nn)).mp hpl'
  -- Key log-concavity propagation: if SD t₂ ≤ S t₂ and 0 ≤ t ≤ t₂, then SD t ≤ S t
  have hprop : ∀ t t₂ : ℝ, 0 ≤ t → t ≤ t₂ → SD t₂ ≤ S t₂ → SD t ≤ S t := by
    intro t t₂ ht htt₂ hle
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [SD, mul_zero, Real.exp_zero, S, hρ.mass_Ioi, le_refl]
    · rcases eq_or_lt_of_le htt₂ with rfl | hlt
      · exact hle
      · have ht₂_pos : 0 < t₂ := lt_trans ht_pos hlt
        set l := t / t₂
        have hl0 : 0 < l := div_pos ht_pos ht₂_pos
        have hl1 : l < 1 := (div_lt_one ht₂_pos).mpr hlt
        have hcomb : l * t₂ + (1 - l) * 0 = t := by
          simp only [l]; field_simp [ht₂_pos.ne']; ring
        have hlc := hS_logc t₂ 0 ht₂_pos.le le_rfl l hl0 hl1
        rw [hcomb, show S 0 = 1 from hρ.mass_Ioi, Real.one_rpow, mul_one] at hlc
        have hSD : SD t = SD t₂ ^ l := by
          simp only [SD, ← Real.exp_mul]; congr 1
          simp only [l]; field_simp [ht₂_pos.ne']
        rw [hSD]
        exact (Real.rpow_le_rpow (Real.exp_pos _).le hle hl0.le).trans hlc
  -- Integrability of φ * fD on Ioi 0
  have hint_φD : IntegrableOn (fun t => φ t * fD t) (Ioi 0) := by
    have hdom := (hfD_pow 1).add (hfD_pow 4)
    refine hdom.mono' ?_ ?_
    · have hmeas_eq : (fun t : ℝ => φ t * fD t) =ᵐ[volume.restrict (Ioi 0)]
          (fun t : ℝ => φ |t| * fD t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; rw [abs_of_pos ht]
      exact ((admissibleFn_measurable hφ).mul
        (measurable_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable)).aestronglyMeasurable.congr hmeas_eq.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hle := Potential.admissibleFn_le_max hφ ht.le
      have hle' : φ t ≤ t + t ^ 4 :=
        hle.trans (max_le (le_add_of_nonneg_right (pow_nonneg ht.le 4)) (le_add_of_nonneg_left ht.le))
      simp only [Pi.add_apply, Real.norm_eq_abs, pow_one]
      rw [abs_of_nonneg (mul_nonneg (hφ.2.1 t ht.le) (hfD_nn t ht))]
      have := mul_le_mul_of_nonneg_right hle' (hfD_nn t ht)
      linarith
  -- Apply concave_approx_order with g(z) = φ(√z), p = 2, f₁ = fD, f₂ = 2 * ρ
  set g : ℝ → ℝ := fun z => φ (Real.sqrt z)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hφ.1.comp Real.continuous_sqrt.continuousOn (fun _ _ => Real.sqrt_nonneg _)
  have hg_mono : MonotoneOn g (Ici 0) := fun a _ b _ hab =>
    Potential.admissibleFn_mono hφ (Real.sqrt_nonneg a) (Real.sqrt_nonneg b) (Real.sqrt_le_sqrt hab)
  have hg0 : g 0 = 0 := by simp [g, hφ.2.2.1]
  have hcongr_D : (∫ t in Ioi (0 : ℝ), g (t ^ (2 : ℝ)) * fD t) = densRefDExp φ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [g, Real.rpow_two, Real.sqrt_sq ht.le, fD]
  have hcongr_ρ : (∫ t in Ioi (0 : ℝ), g (t ^ (2 : ℝ)) * (2 * ρ t)) =
      ∫ s in Ioi (0 : ℝ), φ s * (2 * ρ s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [g, Real.rpow_two, Real.sqrt_sq ht.le]
  have hmin_le : ∀ c ≥ (0 : ℝ),
      1 * (∫ t in Ioi (0 : ℝ), min (t ^ (2 : ℝ)) c * fD t) ≤
        1 * (∫ t in Ioi (0 : ℝ), min (t ^ (2 : ℝ)) c * (2 * ρ t)) := by
    intro c hc
    have hpow2 : ∀ (f : ℝ → ℝ), (∫ t in Ioi (0 : ℝ), min (t ^ (2 : ℝ)) c * f t) =
        ∫ t in Ioi (0 : ℝ), min (t ^ (2 : ℕ)) c * f t := fun f =>
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [Real.rpow_two]
    rw [hpow2 fD, hpow2 (fun t => 2 * ρ t)]
    set A : Set ℝ := {t : ℝ | 0 ≤ t ∧ SD t ≤ S t}
    by_cases hbdd : BddAbove A
    · refine tail_crossing_min_le (k := 2) (by omega) zero_le_one zero_le_one
        hfD_nn h2ρ_nn hfD_int h2ρ_int hfD_sec_int (integrableOn_pow_mul_marg hρ 2) ?_
        (by rw [hfD_sec, hρ.second_moment_Ioi]) hc
      have hA_ne : A.Nonempty := ⟨0, le_rfl, by simp [SD, S, hρ.mass_Ioi]⟩
      set t₀ := sSup A
      have ht₀0 : 0 ≤ t₀ := le_csSup hbdd ⟨le_rfl, by simp [SD, S, hρ.mass_Ioi]⟩
      refine ⟨t₀, ht₀0, fun u hu => ?_, fun u hu => ?_⟩
      · simp only [one_mul, hfD_tail u hu.1.le]
        obtain ⟨t₂, ht₂A, hut₂⟩ := exists_lt_of_lt_csSup hA_ne hu.2
        exact hprop u t₂ hu.1.le hut₂.le ht₂A.2
      · simp only [one_mul, hfD_tail u (le_trans ht₀0 hu.le)]
        have hnot : u ∉ A := fun hmem => not_lt_of_ge (le_csSup hbdd hmem) hu
        by_contra hlt; push Not at hlt
        exact hnot ⟨le_trans ht₀0 hu.le, hlt.le⟩
    · -- Unbounded A: SD u ≤ S u for ALL u ≥ 0!
      simp only [one_mul]
      rw [(integral_min_pow_eq_tail (k := 2) (by omega) hfD_nn hfD_int hc).2,
        (integral_min_pow_eq_tail (k := 2) (by omega) h2ρ_nn h2ρ_int hc).2]
      have hS_ge : ∀ u ≥ (0 : ℝ), SD u ≤ S u := fun u hu => by
        have hex : ∃ t₂ ∈ A, u < t₂ := by
          by_contra hall; push Not at hall; exact hbdd ⟨u, hall⟩
        obtain ⟨t₂, ht₂A, hut₂⟩ := hex
        exact hprop u t₂ hu hut₂.le ht₂A.2
      have hS1 := (integral_pow_eq_tail (k := 2) (by omega) hfD_nn hfD_int hfD_sec_int).1
      have hS2 := (integral_pow_eq_tail (k := 2) (by omega) h2ρ_nn h2ρ_int
        (integrableOn_pow_mul_marg hρ 2)).1
      refine setIntegral_mono_on (hS1.mono_set Ioo_subset_Ioi_self)
        (hS2.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun u hu => ?_
      rw [hfD_tail u hu.1.le]
      exact mul_le_mul_of_nonneg_left (hS_ge u hu.1.le)
        (mul_nonneg (by norm_num) (pow_nonneg hu.1.le _))
  have hmain := concave_approx_order hI.1 hg_cont hg_mono hg0 (by norm_num : (0 : ℝ) < 2)
    zero_le_one zero_le_one hfD_nn h2ρ_nn hfD_int.aestronglyMeasurable h2ρ_int.aestronglyMeasurable
    (hint_φD.congr_fun (fun t ht => by simp [Real.sqrt_sq ht.le]) measurableSet_Ioi)
    (hint_φ.congr_fun (fun t ht => by simp [Real.sqrt_sq ht.le]) measurableSet_Ioi)
    hmin_le
    (fun c hc => ((integral_min_pow_eq_tail (k := 2) (by omega) hfD_nn hfD_int hc).1).congr_fun
      (fun t _ => by rw [Real.rpow_two]) measurableSet_Ioi)
    (fun c hc => ((integral_min_pow_eq_tail (k := 2) (by omega) h2ρ_nn h2ρ_int hc).1).congr_fun
      (fun t _ => by rw [Real.rpow_two]) measurableSet_Ioi)
  rw [one_mul, one_mul, hcongr_D, hcongr_ρ] at hmain
  exact hmain

/-- Tail integral and second moment of the body reference variable `D` (`n = m + 1 ≥ 3`). -/
private lemma bodyRefD_props {m : ℕ} (hm : 2 ≤ m) :
    let H := HConst (m + 1)
    let fD : ℝ → ℝ := (Ioo 0 H).indicator (fun t => ((m + 1 : ℝ) / H) * (1 - t / H) ^ m)
    (0 < H) ∧
    (∀ t ∈ Ioi (0 : ℝ), 0 ≤ fD t) ∧
    IntegrableOn fD (Ioi 0) ∧
    (∀ u ≥ (0 : ℝ), (∫ t in Ioi u, fD t) = if u < H then (1 - u / H) ^ (m + 1) else 0) ∧
    IntegrableOn (fun t => t ^ 2 * fD t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ 2 * fD t) = 1 ∧
    (∀ k : ℕ, IntegrableOn (fun t => t ^ k * fD t) (Ioi 0)) := by
  set H := HConst (m + 1) with hH_def
  have hH_pos : 0 < H := Real.sqrt_pos.mpr (by positivity)
  have hH_sq : H ^ 2 = (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) / 2 :=
    Real.sq_sqrt (by positivity)
  set fD : ℝ → ℝ := (Ioo 0 H).indicator (fun t => ((m + 1 : ℝ) / H) * (1 - t / H) ^ m)
  have hfD_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fD t := fun t _ => by
    dsimp only [fD]
    by_cases ht : t ∈ Ioo 0 H
    · rw [Set.indicator_of_mem ht]
      have h1 : 0 ≤ 1 - t / H := sub_nonneg.mpr ((div_le_one hH_pos).mpr ht.2.le)
      positivity
    · rw [Set.indicator_of_notMem ht]
  have hfD_cont : ContinuousOn (fun t : ℝ => ((m + 1 : ℝ) / H) * (1 - t / H) ^ m) (Icc 0 H) :=
    (continuous_const.mul ((continuous_const.sub (continuous_id.div_const H)).pow m)).continuousOn
  have hfD_int : IntegrableOn fD (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact hfD_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpow : ∀ k : ℕ, IntegrableOn (fun t => t ^ k * fD t) (Ioi 0) := fun k => by
    have heq : (fun t => t ^ k * fD t) =
        (Ioo 0 H).indicator (fun t => t ^ k * (((m + 1 : ℝ) / H) * (1 - t / H) ^ m)) := by
      funext t; by_cases ht : t ∈ Ioo 0 H <;> simp [fD, ht]
    rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact ((continuous_pow k).continuousOn.mul hfD_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have htail : ∀ u ≥ (0 : ℝ), (∫ t in Ioi u, fD t) = if u < H then (1 - u / H) ^ (m + 1) else 0 := by
    intro u hu
    rw [setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_eq_left hu]
    by_cases huH : u < H
    · rw [ite_eq_left_iff.mpr (fun h => absurd huH h),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huH.le]
      have hderiv : ∀ t ∈ uIcc u H,
          HasDerivAt (fun x : ℝ => -((1 - x / H) ^ (m + 1))) (((m + 1 : ℝ) / H) * (1 - t / H) ^ m) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => 1 - x / H) (-(1 / H)) t := by
          convert ((hasDerivAt_id t).div_const H).const_sub 1 using 1
          funext x; simp
        have h2 := (h1.pow (m + 1)).neg
        convert h2 using 1
        push_cast; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul ((continuous_const.sub (continuous_id.div_const H)).pow m)).intervalIntegrable u H)
      rw [hftc, div_self hH_pos.ne', sub_self, zero_pow (Nat.succ_ne_zero m), neg_zero, zero_sub, neg_neg]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h huH), Set.Ioo_eq_empty huH, setIntegral_empty]
  have hsec : (∫ t in Ioi (0 : ℝ), t ^ 2 * fD t) = 1 := by
    rw [(integral_pow_eq_tail (k := 2) (by omega) hfD_nn hfD_int (hpow 2)).2]
    have hcongr : (∫ u in Ioi (0 : ℝ), ((2 : ℕ) : ℝ) * u ^ (2 - 1) * ∫ s in Ioi u, fD s) =
        ∫ u in Ioo (0 : ℝ) H, 2 * u * (1 - u / H) ^ (m + 1) := by
      have heq : ∀ u ∈ Ioi (0 : ℝ), ((2 : ℕ) : ℝ) * u ^ (2 - 1) * (∫ s in Ioi u, fD s) =
          (Ioo 0 H).indicator (fun u => 2 * u * (1 - u / H) ^ (m + 1)) u := fun u hu => by
        rw [htail u hu.le, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
        by_cases huH : u < H
        · rw [ite_eq_left_iff.mpr (fun h => absurd huH h),
            Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hu, huH⟩)]; norm_num
        · rw [ite_eq_right_iff.mpr (fun h => absurd h huH), mul_zero,
            Set.indicator_of_notMem (fun (h : u ∈ Ioo 0 H) => huH h.2)]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr Ioo_subset_Ioi_self]
    rw [hcongr, integral_two_mul_one_sub_div_pow hH_pos (m + 1), hH_sq]
    have h1 : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 2) := by positivity
    field_simp [h1.ne', h2.ne']
  exact ⟨hH_pos, hfD_nn, hfD_int, htail, hpow 2, hsec, hpow⟩

/-- Step 3 (Body case): `bodyRefDExp (m + 1) φ ≤ ∫ s in Ioi 0, φ s * (2 * margReal (unifDensity K) s)`
for `IsIsotropicBody K` (`m + 1 ≥ 3`) and `AdmissibleCondI φ`. -/
private lemma bodyRefDExp_le_marg_of_condI {m : ℕ} (hm : 2 ≤ m)
    {K : Set (Vec (m + 1))} (hK : IsIsotropicBody K)
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) (hI : AdmissibleCondI φ)
    (hint_φ : IntegrableOn (fun s => φ s * (2 * margReal (unifDensity K) s)) (Ioi 0)) :
    bodyRefDExp (m + 1) φ ≤ ∫ s in Ioi (0 : ℝ), φ s * (2 * margReal (unifDensity K) s) := by
  have hglc := unifDensity_isIsotropicLogConcave hK
  have hρ := margReal_props hglc
  set ρ := margReal (unifDensity K)
  set S : ℝ → ℝ := fun t => ∫ s in Ioi t, 2 * ρ s
  have hvolK_pos := volume_real_pos_symConvexBody hK.body
  have hK_meas : MeasurableSet K := hK.body.compact.isClosed.measurableSet
  have h2ρ_int : IntegrableOn (fun s => 2 * ρ s) (Ioi 0) := by
    simpa using integrableOn_pow_mul_marg hρ 0
  have h2ρ_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ 2 * ρ s := fun s _ => by linarith [hρ.nonneg s]
  -- Express S(t) = 2 * volume.real (K ∩ {x | t < x 0}) / volume.real K for t ≥ 0
  have hS_vol : ∀ t ≥ (0 : ℝ),
      S t = 2 * volume.real (K ∩ {x : Vec (m + 1) | t < x 0}) / volume.real K := by
    intro t ht
    have hset_meas : MeasurableSet {x : Vec (m + 1) | t < x 0} :=
      measurableSet_lt measurable_const (measurable_pi_apply 0)
    have hl := lintegral_margEnn_mul hglc.density.measurable
      (h := (Ioi t).indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator measurableSet_Ioi)
    have hl_rhs : (∫⁻ s : ℝ, (Ioi t).indicator (fun _ => (1 : ℝ≥0∞)) s * margEnn (unifDensity K) s) =
        ENNReal.ofReal (S t / 2) := by
      have hcongr : (fun s : ℝ => (Ioi t).indicator (fun _ => (1 : ℝ≥0∞)) s * margEnn (unifDensity K) s) =
          (Ioi t).indicator (fun s => ENNReal.ofReal (ρ s)) := by
        funext s; by_cases hs : s ∈ Ioi t
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, one_mul, ofReal_margReal hglc.density]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul]
      rw [hcongr, lintegral_indicator measurableSet_Ioi]
      have hdiv : S t / 2 = ∫ s in Ioi t, ρ s := by
        simp only [S, integral_const_mul]; ring
      have hρ_int_t : IntegrableOn ρ (Ioi t) :=
        IntegrableOn.congr_fun ((h2ρ_int.mono_set (Ioi_subset_Ioi ht)).const_mul (1 / 2))
          (fun s _ => by ring) measurableSet_Ioi
      rw [hdiv, ofReal_integral_eq_lintegral_ofReal hρ_int_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ => hρ.nonneg s)]
    have hl_lhs : (∫⁻ x : Vec (m + 1),
        (Ioi t).indicator (fun _ => (1 : ℝ≥0∞)) (x 0) * ENNReal.ofReal (unifDensity K x)) =
        ENNReal.ofReal (volume.real (K ∩ {x : Vec (m + 1) | t < x 0}) / volume.real K) := by
      have hcongr : (fun x : Vec (m + 1) =>
          (Ioi t).indicator (fun _ => (1 : ℝ≥0∞)) (x 0) * ENNReal.ofReal (unifDensity K x)) =
          (K ∩ {x : Vec (m + 1) | t < x 0}).indicator (fun _ => ENNReal.ofReal ((volume.real K)⁻¹)) := by
        funext x
        by_cases hxK : x ∈ K <;> by_cases hxt : t < x 0
        · rw [Set.indicator_of_mem (show x 0 ∈ Ioi t from hxt), one_mul,
            Set.indicator_of_mem (Set.mem_inter hxK hxt), unifDensity, Set.indicator_of_mem hxK]
        · rw [Set.indicator_of_notMem (show x 0 ∉ Ioi t from hxt), zero_mul,
            Set.indicator_of_notMem (fun (h : x ∈ K ∩ {x : Vec (m + 1) | t < x 0}) => hxt h.2)]
        · rw [Set.indicator_of_mem (show x 0 ∈ Ioi t from hxt), one_mul,
            Set.indicator_of_notMem (fun (h : x ∈ K ∩ {x : Vec (m + 1) | t < x 0}) => hxK h.1),
            unifDensity, Set.indicator_of_notMem hxK, ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem (show x 0 ∉ Ioi t from hxt), zero_mul,
            Set.indicator_of_notMem (fun (h : x ∈ K ∩ {x : Vec (m + 1) | t < x 0}) => hxK h.1)]
      rw [hcongr, lintegral_indicator (hK_meas.inter hset_meas), setLIntegral_const,
        show volume (K ∩ {x : Vec (m + 1) | t < x 0}) =
          ENNReal.ofReal (volume.real (K ∩ {x : Vec (m + 1) | t < x 0})) from
          (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hK.body.compact.measure_lt_top.ne
            (measure_mono Set.inter_subset_left))).symm,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hvolK_pos.le), mul_comm, div_eq_mul_inv]
    rw [hl_lhs, hl_rhs] at hl
    have heq := (ENNReal.ofReal_eq_ofReal_iff
      (div_nonneg ENNReal.toReal_nonneg hvolK_pos.le)
      (div_nonneg (setIntegral_nonneg measurableSet_Ioi fun s _ => by linarith [hρ.nonneg s]) (by norm_num))).mp hl
    change S t = 2 * volume.real (K ∩ {x : Vec (m + 1) | t < x 0}) / volume.real K
    change volume.real (K ∩ {x : Vec (m + 1) | t < x 0}) / volume.real K = S t / 2 at heq
    rw [mul_div_assoc]; linarith
  -- Support endpoint Hv = sSup {x 0 | x ∈ K}
  set X0 : Set ℝ := (fun x : Vec (m + 1) => x 0) '' K
  have hX0_ne : X0.Nonempty := ⟨0, 0, interior_subset (zero_mem_interior_symConvexBody hK.body), rfl⟩
  have hX0_bdd : BddAbove X0 :=
    (hK.body.compact.image (continuous_apply 0)).bddAbove
  set Hv : ℝ := sSup X0 with hHv_def
  have hHv_pos : 0 < Hv := by
    have h0int := zero_mem_interior_symConvexBody hK.body
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    obtain ⟨ε, hε, hball⟩ := h0int
    set xε : Vec (m + 1) := Pi.single 0 (ε / 2)
    have hxε_mem : xε ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      intro i
      by_cases hi : i = 0
      · subst hi; simp only [xε, Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
      · simp [xε, Pi.single_eq_of_ne hi, hε])
    have hxε_val : xε 0 = ε / 2 := by simp [xε]
    have hle : ε / 2 ≤ Hv := le_csSup hX0_bdd ⟨xε, hxε_mem, hxε_val⟩
    linarith
  -- For 0 ≤ t < Hv, volume (K ∩ {x | t < x 0}) > 0 and ≠ ⊤
  have hslice_pos : ∀ t : ℝ, t < Hv →
      volume (K ∩ {x : Vec (m + 1) | t < x 0}) ≠ 0 ∧
      volume (K ∩ {x : Vec (m + 1) | t < x 0}) ≠ ⊤ := by
    intro t ht
    refine ⟨?_, ne_top_of_le_ne_top hK.body.compact.measure_lt_top.ne (measure_mono Set.inter_subset_left)⟩
    obtain ⟨r, ⟨x₁, hx₁K, rfl⟩, htr⟩ := exists_lt_of_lt_csSup hX0_ne ht
    have h0int := zero_mem_interior_symConvexBody hK.body
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    obtain ⟨ε, hε, hball⟩ := h0int
    -- Choose small δ ∈ (0, 1) so that (1 - δ) • x₁ + δ • ball 0 ε ⊆ K ∩ {x | t < x 0}
    set δ : ℝ := min (1 / 2) ((x₁ 0 - t) / (2 * (|x₁ 0| + ε + 1)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr htr) (by positivity))
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hball_sub : Metric.ball ((1 - δ) • x₁) (δ * ε) ⊆ K ∩ {x : Vec (m + 1) | t < x 0} := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      set w : Vec (m + 1) := δ⁻¹ • (z - (1 - δ) • x₁)
      have hw_ball : w ∈ Metric.ball (0 : Vec (m + 1)) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ0)]
        have h1 := mul_lt_mul_of_pos_left hz (inv_pos.mpr hδ0)
        rw [← mul_assoc, inv_mul_cancel₀ hδ0.ne', one_mul] at h1
        exact h1
      have hwK : w ∈ K := hball hw_ball
      have hz_eq : z = (1 - δ) • x₁ + δ • w := by
        simp only [w, smul_inv_smul₀ hδ0.ne', add_sub_cancel]
      refine ⟨?_, ?_⟩
      · rw [hz_eq]; exact hK.body.convex hx₁K hwK (sub_nonneg.mpr hδ1.le) hδ0.le (sub_add_cancel 1 δ)
      · have hnorm0 : |z 0 - (1 - δ) * x₁ 0| < δ * ε := by
          have h1 : ‖z 0 - (1 - δ) * x₁ 0‖ ≤ ‖z - (1 - δ) • x₁‖ := by
            simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using norm_le_pi_norm (z - (1 - δ) • x₁) 0
          exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using h1) hz
        have hδ_bound : δ * (|x₁ 0| + ε) < x₁ 0 - t := by
          have hle : δ ≤ (x₁ 0 - t) / (2 * (|x₁ 0| + ε + 1)) := min_le_right _ _
          have hden : (0 : ℝ) < |x₁ 0| + ε + 1 := by positivity
          calc δ * (|x₁ 0| + ε)
              ≤ (x₁ 0 - t) / (2 * (|x₁ 0| + ε + 1)) * (|x₁ 0| + ε) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ < (x₁ 0 - t) / (2 * (|x₁ 0| + ε + 1)) * (2 * (|x₁ 0| + ε + 1)) := by
                refine mul_lt_mul_of_pos_left (by linarith [abs_nonneg (x₁ 0)])
                  (div_pos (sub_pos.mpr htr) (by positivity))
            _ = x₁ 0 - t := div_mul_cancel₀ _ (by positivity)
        have h1 : -(δ * ε) < z 0 - (1 - δ) * x₁ 0 := by linarith [neg_abs_le (z 0 - (1 - δ) * x₁ 0)]
        have h2 : -δ * x₁ 0 ≥ -(δ * |x₁ 0|) := by nlinarith [le_abs_self (x₁ 0)]
        simp only [Set.mem_ofPred_eq]
        linarith
    have hpos : 0 < volume (Metric.ball ((1 - δ) • x₁) (δ * ε)) :=
      isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (mul_pos hδ0 hε))
    exact (lt_of_lt_of_le hpos (measure_mono hball_sub)).ne'
  -- Brunn–Minkowski: t ↦ S(t)^(1/(m+1)) is concave on [0, Hv)
  set p : ℝ := 1 / ((m + 1 : ℕ) : ℝ) with hp_def
  have hp_pos : 0 < p := by positivity
  have hS_conc : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < Hv → 0 ≤ t₂ → t₂ < Hv →
      ∀ l : ℝ, 0 < l → l < 1 →
      (1 - l) * S t₁ ^ p + l * S t₂ ^ p ≤ S ((1 - l) * t₁ + l * t₂) ^ p := by
    intro t₁ t₂ ht₁ ht₁H ht₂ ht₂H l hl0 hl1
    set A₁ : Set (Vec (m + 1)) := K ∩ {x | t₁ < x 0}
    set A₂ : Set (Vec (m + 1)) := K ∩ {x | t₂ < x 0}
    set C : Set (Vec (m + 1)) := K ∩ {x | (1 - l) * t₁ + l * t₂ < x 0}
    have hA₁m : MeasurableSet A₁ := hK_meas.inter (measurableSet_lt measurable_const (measurable_pi_apply 0))
    have hA₂m : MeasurableSet A₂ := hK_meas.inter (measurableSet_lt measurable_const (measurable_pi_apply 0))
    have hCm : MeasurableSet C := hK_meas.inter (measurableSet_lt measurable_const (measurable_pi_apply 0))
    have h1l_pos : 0 < 1 - l := sub_pos.mpr hl1
    have hsub : (1 - l) • A₁ + l • A₂ ⊆ C := by
      rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
      refine ⟨hK.body.convex hx₁.1 hx₂.1 h1l_pos.le hl0.le (sub_add_cancel 1 l), ?_⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hx₁0 : t₁ < x₁ 0 := hx₁.2
      have hx₂0 : t₂ < x₂ 0 := hx₂.2
      nlinarith
    have ⟨hA₁_0, hA₁_t⟩ := hslice_pos t₁ ht₁H
    have ⟨hA₂_0, hA₂_t⟩ := hslice_pos t₂ ht₂H
    have hvol1 : volume ((1 - l) • A₁) = ENNReal.ofReal ((1 - l) ^ (m + 1)) * volume A₁ := by
      rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos h1l_pos _)]
    have hvol2 : volume (l • A₂) = ENNReal.ofReal (l ^ (m + 1)) * volume A₂ := by
      rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hl0 _)]
    have hbm := PDE.BrunnMinkowskiProof.brunn_minkowski_subset (d := m + 1) (Nat.succ_pos m)
      (hA₁m.const_smul₀ _) (hA₂m.const_smul₀ _)
      (by rw [hvol1]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos h1l_pos _)).ne' hA₁_0)
      (by rw [hvol2]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hl0 _)).ne' hA₂_0)
      (by rw [hvol1]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA₁_t)
      (by rw [hvol2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA₂_t)
      hCm hsub
    rw [hvol1, hvol2,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg h1l_pos.le _) hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hl0.le _) hp_pos.le] at hbm
    have hp1 : ((1 - l) ^ (m + 1)) ^ p = 1 - l := by
      rw [hp_def, one_div]; exact Real.pow_rpow_inv_natCast h1l_pos.le (Nat.succ_ne_zero m)
    have hp2 : (l ^ (m + 1)) ^ p = l := by
      rw [hp_def, one_div]; exact Real.pow_rpow_inv_natCast hl0.le (Nat.succ_ne_zero m)
    rw [hp1, hp2] at hbm
    -- Convert ENNReal inequality to real inequality
    have hC_t : volume C ≠ ⊤ :=
      ne_top_of_le_ne_top hK.body.compact.measure_lt_top.ne (measure_mono Set.inter_subset_left)
    have hbm_real : (1 - l) * (volume.real A₁) ^ p + l * (volume.real A₂) ^ p ≤ (volume.real C) ^ p := by
      rw [← ENNReal.ofReal_toReal hA₁_t, ← ENNReal.ofReal_toReal hA₂_t, ← ENNReal.ofReal_toReal hC_t,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
        ← ENNReal.ofReal_mul h1l_pos.le, ← ENNReal.ofReal_mul hl0.le,
        ← ENNReal.ofReal_add (mul_nonneg h1l_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (mul_nonneg hl0.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))] at hbm
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ENNReal.toReal_nonneg _)).mp hbm
    -- Multiply by (2 / volume.real K)^p
    have hcomb_nn : 0 ≤ (1 - l) * t₁ + l * t₂ := by nlinarith
    rw [hS_vol t₁ ht₁, hS_vol t₂ ht₂, hS_vol _ hcomb_nn]
    have hscale : ∀ v ≥ (0 : ℝ), (2 * v / volume.real K) ^ p = (2 / volume.real K) ^ p * v ^ p := fun v hv => by
      rw [mul_div_right_comm, Real.mul_rpow (by positivity) hv]
    rw [hscale (volume.real A₁) ENNReal.toReal_nonneg,
      hscale (volume.real A₂) ENNReal.toReal_nonneg,
      hscale (volume.real C) ENNReal.toReal_nonneg]
    have hfac : 0 ≤ (2 / volume.real K) ^ p := Real.rpow_nonneg (by positivity) p
    calc (1 - l) * ((2 / volume.real K) ^ p * (volume.real A₁) ^ p) +
          l * ((2 / volume.real K) ^ p * (volume.real A₂) ^ p)
        = (2 / volume.real K) ^ p * ((1 - l) * (volume.real A₁) ^ p + l * (volume.real A₂) ^ p) := by ring
      _ ≤ (2 / volume.real K) ^ p * (volume.real C) ^ p := mul_le_mul_of_nonneg_left hbm_real hfac
  -- Chord bound on [0, Hv): 1 - t / Hv ≤ S(t)^p
  have hchord : ∀ t : ℝ, 0 ≤ t → t < Hv → 1 - t / Hv ≤ S t ^ p := by
    intro t ht htH
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [S, hρ.mass_Ioi]
    · -- For any t₂ ∈ (t, Hv), S t ^ p ≥ 1 - t / t₂; let t₂ → Hv⁻
      have hge : ∀ t₂ : ℝ, t < t₂ → t₂ < Hv → 1 - t / t₂ ≤ S t ^ p := fun t₂ htt₂ ht₂H => by
        have ht₂_pos : 0 < t₂ := lt_trans ht_pos htt₂
        set l := t / t₂
        have hl0 : 0 < l := div_pos ht_pos ht₂_pos
        have hl1 : l < 1 := (div_lt_one ht₂_pos).mpr htt₂
        have hcomb : (1 - l) * 0 + l * t₂ = t := by
          simp only [l]; field_simp [ht₂_pos.ne']; ring
        have hc := hS_conc 0 t₂ le_rfl hHv_pos ht₂_pos.le ht₂H l hl0 hl1
        rw [hcomb, show S 0 = 1 from hρ.mass_Ioi, Real.one_rpow, mul_one] at hc
        have hS2_nn : 0 ≤ S t₂ ^ p := Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioi fun s _ => by linarith [hρ.nonneg s]) p
        nlinarith
      by_contra hlt; push Not at hlt
      -- Pick t₂ < Hv close enough to Hv that S t ^ p < 1 - t / t₂
      have h1 : t / Hv < 1 - S t ^ p := by linarith
      have h1m_pos : 0 < 1 - S t ^ p := lt_trans (div_pos ht_pos hHv_pos) h1
      set t₂ := max ((t + Hv) / 2) ((t / (1 - S t ^ p) + Hv) / 2)
      have htt₂ : t < t₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ht₂H : t₂ < Hv := by
        refine max_lt (by linarith) ?_
        have : t / (1 - S t ^ p) < Hv := (div_lt_iff₀ h1m_pos).mpr (by
          have := (div_lt_iff₀ hHv_pos).mp h1; linarith)
        linarith
      have h2 : t / (1 - S t ^ p) < t₂ := lt_of_lt_of_le (by
        have : t / (1 - S t ^ p) < Hv := (div_lt_iff₀ h1m_pos).mpr (by
          have := (div_lt_iff₀ hHv_pos).mp h1; linarith)
        linarith) (le_max_right _ _)
      have h3 : t / t₂ < 1 - S t ^ p := by
        rw [div_lt_iff₀ (lt_trans ht_pos htt₂)]
        have := (div_lt_iff₀ h1m_pos).mp h2
        linarith
      linarith [hge t₂ htt₂ ht₂H]
  -- Deduce Hv ≤ HConst (m + 1) from E[L^2] = 1
  set H := HConst (m + 1)
  have hH_pos : 0 < H := Real.sqrt_pos.mpr (by positivity)
  have hHv_le_H : Hv ≤ H := by
    have h1 : 2 * Hv ^ 2 / (((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 2) ≤ 1 := by
      rw [div_div, ← integral_two_mul_one_sub_div_pow hHv_pos (m + 1)]
      have hS_tail := integral_pow_eq_tail (k := 2) (by omega) h2ρ_nn h2ρ_int
        (integrableOn_pow_mul_marg hρ 2)
      calc (∫ u in Ioo (0 : ℝ) Hv, 2 * u * (1 - u / Hv) ^ (m + 1))
          ≤ ∫ u in Ioo (0 : ℝ) Hv, ((2 : ℕ) : ℝ) * u ^ (2 - 1) * S u := by
            refine setIntegral_mono_on
              (((continuous_const.mul continuous_id).mul
                ((continuous_const.sub (continuous_id.div_const Hv)).pow (m + 1))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              (hS_tail.1.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun u hu => ?_
            rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
            refine mul_le_mul_of_nonneg_left ?_ (by linarith [hu.1])
            have hbase : 0 ≤ 1 - u / Hv := sub_nonneg.mpr ((div_le_one hHv_pos).mpr hu.2.le)
            have hpow_le := pow_le_pow_left₀ hbase (hchord u hu.1.le hu.2) (m + 1)
            have hS_nn : 0 ≤ S u := setIntegral_nonneg measurableSet_Ioi fun s _ => by linarith [hρ.nonneg s]
            rw [hp_def, one_div, Real.rpow_inv_natCast_pow hS_nn (Nat.succ_ne_zero m)] at hpow_le
            exact hpow_le
        _ ≤ ∫ u in Ioi (0 : ℝ), ((2 : ℕ) : ℝ) * u ^ (2 - 1) * S u :=
            setIntegral_mono_set hS_tail.1
              (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
                mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.le _))
                  (setIntegral_nonneg measurableSet_Ioi fun s _ => by linarith [hρ.nonneg s]))
              (Eventually.of_forall Ioo_subset_Ioi_self)
        _ = 1 := by simpa [S] using hS_tail.2.symm.trans hρ.second_moment_Ioi
    have hH_sq : H ^ 2 = (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) / 2 :=
      Real.sq_sqrt (by positivity)
    have hsq_le : Hv ^ 2 ≤ H ^ 2 := by
      rw [div_div, div_le_one (by positivity)] at h1
      rw [hH_sq]; linarith
    nlinarith [sq_nonneg (H - Hv)]
  -- For t ≥ Hv, S t = 0
  have hS_zero_ge : ∀ t ≥ Hv, S t = 0 := fun t ht => by
    rw [hS_vol t (le_trans hHv_pos.le ht)]
    have hempty : K ∩ {x : Vec (m + 1) | t < x 0} = ∅ := by
      ext x; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hxK
      exact le_trans (le_csSup hX0_bdd ⟨x, hxK, rfl⟩) ht
    rw [hempty, measureReal_empty, mul_zero, zero_div]
  -- Assemble bodyRefD_props and apply tail_crossing_min_le + concave_approx_order
  obtain ⟨_, hfD_nn, hfD_int, hfD_tail, hfD_sec_int, hfD_sec, hfD_pow⟩ := bodyRefD_props hm
  set fD : ℝ → ℝ := (Ioo 0 H).indicator (fun t => ((m + 1 : ℝ) / H) * (1 - t / H) ^ m)
  have hint_φD : IntegrableOn (fun t => φ t * fD t) (Ioi 0) := by
    have hdom := (hfD_pow 1).add (hfD_pow 4)
    refine hdom.mono' ?_ ?_
    · have hmeas_eq : (fun t : ℝ => φ t * fD t) =ᵐ[volume.restrict (Ioi 0)]
          (fun t : ℝ => φ |t| * fD t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; rw [abs_of_pos ht]
      refine ((admissibleFn_measurable hφ).mul hfD_int.aestronglyMeasurable.measurable_mk).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hfD_int.aestronglyMeasurable.ae_eq_mk] with t ht hf
      change φ |t| * hfD_int.aestronglyMeasurable.mk fD t = φ t * fD t
      rw [abs_of_pos ht, ← hf]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hle := Potential.admissibleFn_le_max hφ ht.le
      have hle' : φ t ≤ t + t ^ 4 :=
        hle.trans (max_le (le_add_of_nonneg_right (pow_nonneg ht.le 4)) (le_add_of_nonneg_left ht.le))
      simp only [Pi.add_apply, Real.norm_eq_abs, pow_one]
      rw [abs_of_nonneg (mul_nonneg (hφ.2.1 t ht.le) (hfD_nn t ht))]
      have := mul_le_mul_of_nonneg_right hle' (hfD_nn t ht)
      linarith
  -- Single-crossing between SD and S
  have hcross : ∃ t₀ ≥ (0 : ℝ),
      (∀ u ∈ Ioo 0 t₀, 1 * (∫ s in Ioi u, fD s) ≤ 1 * S u) ∧
      (∀ u ∈ Ioi t₀, 1 * S u ≤ 1 * (∫ s in Ioi u, fD s)) := by
    set A : Set ℝ := {t : ℝ | 0 ≤ t ∧ t < Hv ∧ 1 - t / H ≤ S t ^ p}
    have hA_ne : A.Nonempty := ⟨0, le_rfl, hHv_pos, by simp [S, hρ.mass_Ioi]⟩
    have hA_bdd : BddAbove A := ⟨Hv, fun t ht => ht.2.1.le⟩
    set t₀ := sSup A
    have ht₀0 : 0 ≤ t₀ := le_csSup hA_bdd ⟨le_rfl, hHv_pos, by simp [S, hρ.mass_Ioi]⟩
    have ht₀H : t₀ ≤ Hv := csSup_le hA_ne fun t ht => ht.2.1.le
    refine ⟨t₀, ht₀0, fun u hu => ?_, fun u hu => ?_⟩
    · simp only [one_mul, hfD_tail u hu.1.le]
      have huHv : u < Hv := lt_of_lt_of_le hu.2 ht₀H
      have huH : u < H := lt_of_lt_of_le huHv hHv_le_H
      rw [ite_eq_left_iff.mpr (fun h => absurd huH h)]
      obtain ⟨t₂, ht₂A, hut₂⟩ := exists_lt_of_lt_csSup hA_ne hu.2
      have ht₂_pos : 0 < t₂ := lt_trans hu.1 hut₂
      set l := u / t₂
      have hl0 : 0 < l := div_pos hu.1 ht₂_pos
      have hl1 : l < 1 := (div_lt_one ht₂_pos).mpr hut₂
      have hcomb : (1 - l) * 0 + l * t₂ = u := by
        simp only [l]; field_simp [ht₂_pos.ne']; ring
      have hc := hS_conc 0 t₂ le_rfl hHv_pos ht₂A.1 ht₂A.2.1 l hl0 hl1
      rw [hcomb, show S 0 = 1 from hρ.mass_Ioi, Real.one_rpow, mul_one] at hc
      have hlin : 1 - u / H ≤ S u ^ p := by
        have h1 : (1 - l) + l * (1 - t₂ / H) = 1 - u / H := by
          simp only [l]; field_simp [ht₂_pos.ne', hH_pos.ne']; ring
        have h2 : (1 - l) + l * (1 - t₂ / H) ≤ (1 - l) + l * S t₂ ^ p := by
          linarith [mul_le_mul_of_nonneg_left ht₂A.2.2 hl0.le]
        linarith
      have hbase : 0 ≤ 1 - u / H := sub_nonneg.mpr ((div_le_one hH_pos).mpr huH.le)
      have hpow_le := pow_le_pow_left₀ hbase hlin (m + 1)
      have hS_nn : 0 ≤ S u := setIntegral_nonneg measurableSet_Ioi fun s _ => by linarith [hρ.nonneg s]
      rw [hp_def, one_div, Real.rpow_inv_natCast_pow hS_nn (Nat.succ_ne_zero m)] at hpow_le
      exact hpow_le
    · simp only [one_mul, hfD_tail u (le_trans ht₀0 hu.le)]
      rcases lt_or_ge u Hv with huHv | huHv
      · have huH : u < H := lt_of_lt_of_le huHv hHv_le_H
        rw [ite_eq_left_iff.mpr (fun h => absurd huH h)]
        have hnot : u ∉ A := fun hmem => not_lt_of_ge (le_csSup hA_bdd hmem) hu
        have hlt : S u ^ p < 1 - u / H := by
          by_contra hge; push Not at hge
          exact hnot ⟨le_trans ht₀0 hu.le, huHv, hge⟩
        have hS_nn : 0 ≤ S u := setIntegral_nonneg measurableSet_Ioi fun s _ => by linarith [hρ.nonneg s]
        have hpow_le := pow_le_pow_left₀ (Real.rpow_nonneg hS_nn p) hlt.le (m + 1)
        rw [hp_def, one_div, Real.rpow_inv_natCast_pow hS_nn (Nat.succ_ne_zero m)] at hpow_le
        exact hpow_le
      · rw [hS_zero_ge u huHv]
        by_cases huH : u < H
        · rw [ite_eq_left_iff.mpr (fun h => absurd huH h)]; exact pow_nonneg (sub_nonneg.mpr ((div_le_one hH_pos).mpr huH.le)) _
        · rw [ite_eq_right_iff.mpr (fun h => absurd h huH)]
  set g : ℝ → ℝ := fun z => φ (Real.sqrt z)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hφ.1.comp Real.continuous_sqrt.continuousOn (fun _ _ => Real.sqrt_nonneg _)
  have hg_mono : MonotoneOn g (Ici 0) := fun a _ b _ hab =>
    Potential.admissibleFn_mono hφ (Real.sqrt_nonneg a) (Real.sqrt_nonneg b) (Real.sqrt_le_sqrt hab)
  have hg0 : g 0 = 0 := by simp [g, hφ.2.2.1]
  have hcongr_D : (∫ t in Ioi (0 : ℝ), g (t ^ (2 : ℝ)) * fD t) = bodyRefDExp (m + 1) φ := by
    have heq : (fun t : ℝ => g (t ^ (2 : ℝ)) * fD t) =
        (Ioo 0 H).indicator (fun t => φ t * (((m + 1 : ℕ) : ℝ) / H * (1 - t / H) ^ (m + 1 - 1))) := by
      funext t
      by_cases ht : t ∈ Ioo 0 H
      · rw [Set.indicator_of_mem ht]
        simp only [fD, Set.indicator_of_mem ht, g, Real.rpow_two, Real.sqrt_sq ht.1.le,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      · rw [Set.indicator_of_notMem ht]; simp [fD, ht]
    rw [heq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Ioo_subset_Ioi_self]
    rfl
  have hcongr_ρ : (∫ t in Ioi (0 : ℝ), g (t ^ (2 : ℝ)) * (2 * ρ t)) =
      ∫ s in Ioi (0 : ℝ), φ s * (2 * ρ s) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp [g, Real.sqrt_sq ht.le]
  have hmain := concave_approx_order hI.1 hg_cont hg_mono hg0 (by norm_num : (0 : ℝ) < 2)
    zero_le_one zero_le_one hfD_nn h2ρ_nn hfD_int.aestronglyMeasurable h2ρ_int.aestronglyMeasurable
    (hint_φD.congr_fun (fun t ht => by simp [Real.sqrt_sq ht.le]) measurableSet_Ioi)
    (hint_φ.congr_fun (fun t ht => by simp [Real.sqrt_sq ht.le]) measurableSet_Ioi)
    (fun c hc => by
      have hpow2 : ∀ (f : ℝ → ℝ), (∫ t in Ioi (0 : ℝ), min (t ^ (2 : ℝ)) c * f t) =
          ∫ t in Ioi (0 : ℝ), min (t ^ (2 : ℕ)) c * f t := fun f =>
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [Real.rpow_two]
      rw [hpow2 fD, hpow2 (fun t => 2 * ρ t)]
      exact tail_crossing_min_le (k := 2) (by omega) zero_le_one zero_le_one
        hfD_nn h2ρ_nn hfD_int h2ρ_int hfD_sec_int (integrableOn_pow_mul_marg hρ 2)
        hcross (by rw [hfD_sec, hρ.second_moment_Ioi]) hc)
    (fun c hc => ((integral_min_pow_eq_tail (k := 2) (by omega) hfD_nn hfD_int hc).1).congr_fun
      (fun t _ => by rw [Real.rpow_two]) measurableSet_Ioi)
    (fun c hc => ((integral_min_pow_eq_tail (k := 2) (by omega) h2ρ_nn h2ρ_int hc).1).congr_fun
      (fun t _ => by rw [Real.rpow_two]) measurableSet_Ioi)
  rw [one_mul, one_mul, hcongr_D, hcongr_ρ] at hmain
  exact hmain

/-! ## Section 6: Steps 4 & 5, Reference Densities, and Main Theorems -/

/-- Fourth moment of `I ~ Unif[0, √3]`: `E[I^4] = 9 / 5 > 0`. -/
private lemma unifIntervalExp_pow_four : unifIntervalExp (fun t => t ^ 4) = 9 / 5 := by
  unfold unifIntervalExp
  have hderiv : ∀ t ∈ uIcc 0 (Real.sqrt 3), HasDerivAt (fun x : ℝ => x ^ 5 / 5) (t ^ 4) t := fun t _ => by
    have h := (hasDerivAt_pow 5 t).div_const (5 : ℝ)
    convert h using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow 4).intervalIntegrable 0 (Real.sqrt 3))
  rw [zero_pow (by norm_num), zero_div, sub_zero,
    intervalIntegral.integral_of_le (Real.sqrt_nonneg 3), integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : (Real.sqrt 3) ^ 5 = 9 * Real.sqrt 3 := by
    calc (Real.sqrt 3) ^ 5 = ((Real.sqrt 3) ^ 2) ^ 2 * Real.sqrt 3 := by ring
      _ = 3 ^ 2 * Real.sqrt 3 := by rw [hs3]
      _ = 9 * Real.sqrt 3 := by ring
  rw [h5]
  field_simp [hs3_pos.ne']

/-- Unified Step 4: for any antitone probability density `fY` on `Ioi 0` with finite 4th moment,
parameters `0 < d ≤ M` satisfying the 4th-moment bound `E[Y^4] / E[I^4] ≤ M * d^3` (`hB4`), and
`AdmissibleFn φ` with `AdmissibleCondII φ`, we have `d * E[φ(Y / d)] ≤ M * E[φ(I)]`. -/
private lemma refY_le_unifInterval_of_antitone {fY : ℝ → ℝ} {d M : ℝ}
    (hfY_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fY t) (hfY_int : IntegrableOn fY (Ioi 0))
    (hfY_mass : (∫ t in Ioi (0 : ℝ), fY t) = 1)
    (hfY_anti : AntitoneOn fY (Ioi 0))
    (hfY_pow4 : IntegrableOn (fun t => t ^ 4 * fY t) (Ioi 0))
    (hd0 : 0 < d) (hdM : d ≤ M)
    (hB4 : (∫ t in Ioi (0 : ℝ), t ^ 4 * fY t) / unifIntervalExp (fun t => t ^ 4) ≤ M * d ^ 3)
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) (hII : AdmissibleCondII φ) :
    d * (∫ t in Ioi (0 : ℝ), φ (t / d) * fY t) ≤ M * unifIntervalExp φ := by
  have hM_nn : 0 ≤ M := le_trans hd0.le hdM
  set f₁ : ℝ → ℝ := fun s => d * fY (d * s)
  set f₂ : ℝ → ℝ := (Ioo 0 (Real.sqrt 3)).indicator (fun _ => (Real.sqrt 3)⁻¹)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hf₁_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f₁ s := fun s hs =>
    mul_nonneg hd0.le (hfY_nn (d * s) (mul_pos hd0 hs))
  have hf₂_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f₂ s := fun s _ => by
    dsimp only [f₂]
    by_cases hs : s ∈ Ioo 0 (Real.sqrt 3)
    · rw [Set.indicator_of_mem hs]; exact inv_nonneg.mpr hs3_pos.le
    · rw [Set.indicator_of_notMem hs]
  have hscale_int : ∀ (F : ℝ → ℝ),
      IntegrableOn (fun t => F (t / d) * fY t) (Ioi 0) ↔
      IntegrableOn (fun s => F s * f₁ s) (Ioi 0) := fun F => by
    have hcomp := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun t => F (t / d) * fY t) 0 hd0
    simp only [mul_zero] at hcomp
    rw [← hcomp]
    refine ⟨fun h => IntegrableOn.congr_fun (h.const_mul d) (fun s _ => by
      simp only [f₁, mul_div_cancel_left₀ _ hd0.ne']; ring) measurableSet_Ioi,
      fun h => IntegrableOn.congr_fun (h.const_mul d⁻¹) (fun s _ => by
        simp only [f₁, mul_div_cancel_left₀ _ hd0.ne']; field_simp [hd0.ne']) measurableSet_Ioi⟩
  have hscale_eq : ∀ (F : ℝ → ℝ),
      (∫ t in Ioi (0 : ℝ), F (t / d) * fY t) = ∫ s in Ioi (0 : ℝ), F s * f₁ s := fun F => by
    have h := integral_comp_mul_left_Ioi (fun t => F (t / d) * fY t) 0 hd0
    simp only [mul_zero, smul_eq_mul, mul_div_cancel_left₀ _ hd0.ne'] at h
    have hmul := congrArg (d * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul, ← integral_const_mul] at hmul
    rw [← hmul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp only [f₁]; ring
  have hf₁_int : IntegrableOn f₁ (Ioi 0) := by
    have h := (hscale_int (fun _ => 1)).mp (by simpa using hfY_int)
    simpa using h
  have hf₁_mass : (∫ s in Ioi (0 : ℝ), f₁ s) = 1 := by
    have h := hscale_eq (fun _ => 1)
    simp only [one_mul] at h
    rw [← h, hfY_mass]
  have hf₁_anti : AntitoneOn f₁ (Ioi 0) := fun a ha b hb hab =>
    mul_le_mul_of_nonneg_left (hfY_anti (mul_pos hd0 ha) (mul_pos hd0 hb)
      (mul_le_mul_of_nonneg_left hab hd0.le)) hd0.le
  have hf₁_pow4 : IntegrableOn (fun s => s ^ 4 * f₁ s) (Ioi 0) := by
    have h1 : IntegrableOn (fun t => (t / d) ^ 4 * fY t) (Ioi 0) :=
      IntegrableOn.congr_fun (hfY_pow4.const_mul ((d ^ 4)⁻¹)) (fun t _ => by
        rw [div_pow]; ring) measurableSet_Ioi
    exact (hscale_int (fun s => s ^ 4)).mp h1
  have hf₁_pow4_eq : (∫ s in Ioi (0 : ℝ), s ^ 4 * f₁ s) = (∫ t in Ioi (0 : ℝ), t ^ 4 * fY t) / d ^ 4 := by
    rw [← hscale_eq (fun s => s ^ 4)]
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), (t / d) ^ 4 * fY t = (d ^ 4)⁻¹ * (t ^ 4 * fY t) := fun t _ => by
      rw [div_pow]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, div_eq_inv_mul]
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hf₂_pow4 : IntegrableOn (fun s => s ^ 4 * f₂ s) (Ioi 0) := by
    have heq : (fun s => s ^ 4 * f₂ s) = (Ioo 0 (Real.sqrt 3)).indicator (fun s => s ^ 4 * (Real.sqrt 3)⁻¹) := by
      funext s; by_cases hs : s ∈ Ioo 0 (Real.sqrt 3) <;> simp [f₂, hs]
    rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact ((continuous_pow 4).mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf₂_tail : ∀ u ≥ (0 : ℝ), (∫ s in Ioi u, f₂ s) = if u < Real.sqrt 3 then 1 - u / Real.sqrt 3 else 0 := by
    intro u hu
    rw [setIntegral_indicator measurableSet_Ioo, Ioi_inter_Ioo, max_eq_left hu]
    by_cases hu3 : u < Real.sqrt 3
    · rw [ite_eq_left_iff.mpr (fun h => absurd hu3 h), setIntegral_const, Real.volume_real_Ioo_of_le hu3.le, smul_eq_mul]
      field_simp [hs3_pos.ne']
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hu3), Set.Ioo_eq_empty hu3, setIntegral_empty]
  have hf₂_pow4_eq : (∫ s in Ioi (0 : ℝ), s ^ 4 * f₂ s) = unifIntervalExp (fun t => t ^ 4) := by
    have heq : (fun s => s ^ 4 * f₂ s) = (Ioo 0 (Real.sqrt 3)).indicator (fun s => (Real.sqrt 3)⁻¹ * s ^ 4) := by
      funext s; by_cases hs : s ∈ Ioo 0 (Real.sqrt 3) <;> simp [f₂, hs, mul_comm]
    rw [heq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Ioo_subset_Ioi_self,
      integral_const_mul]; rfl
  -- S₁(u) = ∫ s in Ioi u, f₁ s is convex on Ici 0 because f₁ is antitone on Ioi 0
  set S₁ : ℝ → ℝ := fun u => ∫ s in Ioi u, f₁ s
  have hS₁_conv : ConvexOn ℝ (Ici 0) S₁ := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    -- WLOG x ≤ y by symmetry
    suffices hord : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
        S₁ (α * u + β * v) ≤ α * S₁ u + β * S₁ v by
      simp only [smul_eq_mul]
      rcases le_total x y with hxy | hyx
      · exact hord x y hx hxy a b ha hb hab
      · rw [add_comm (a * x), add_comm (a * S₁ x)]
        exact hord y x hy hyx b a hb ha (by linarith)
    intro u v hu huv α β hα hβ hαβ
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · have h1 : α * u + β * u = u := by rw [← add_mul, hαβ, one_mul]
      have h2 : α * S₁ u + β * S₁ u = S₁ u := by rw [← add_mul, hαβ, one_mul]
      rw [h1, h2]
    · rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        rw [hβ1]; simp
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          rw [hα1]; simp
        · set w := α * u + β * v
          have huw : u < w := by nlinarith
          have hwv : w < v := by nlinarith
          have hw0 : 0 < w := lt_of_le_of_lt hu huw
          have hdiff : ∀ p q : ℝ, 0 ≤ p → p ≤ q → S₁ p - S₁ q = ∫ s in Ioo p q, f₁ s := fun p q hp hpq => by
            have hu' : Ioc p q ∪ Ioi q = Ioi p := Set.Ioc_union_Ioi_eq_Ioi hpq
            have hadd := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hf₁_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hp)))
              (hf₁_int.mono_set (Ioi_subset_Ioi (le_trans hp hpq)))
            rw [hu', integral_Ioc_eq_integral_Ioo] at hadd
            simp only [S₁]; linarith
          have hleft : (w - u) * f₁ w ≤ ∫ s in Ioo u w, f₁ s := by
            calc (w - u) * f₁ w = ∫ _ in Ioo u w, f₁ w := by
                  rw [setIntegral_const, Real.volume_real_Ioo_of_le huw.le, smul_eq_mul]
              _ ≤ ∫ s in Ioo u w, f₁ s :=
                  setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
                    (hf₁_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hu))) measurableSet_Ioo
                    fun s hs => hf₁_anti (lt_of_le_of_lt hu hs.1) hw0 hs.2.le
          have hright : (∫ s in Ioo w v, f₁ s) ≤ (v - w) * f₁ w := by
            calc ∫ s in Ioo w v, f₁ s ≤ ∫ _ in Ioo w v, f₁ w :=
                  setIntegral_mono_on (hf₁_int.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hw0.le)))
                    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioo
                    fun s hs => hf₁_anti hw0 (lt_trans hw0 hs.1) hs.1.le
              _ = (v - w) * f₁ w := by
                  rw [setIntegral_const, Real.volume_real_Ioo_of_le hwv.le, smul_eq_mul]
          have h1 := hdiff u w hu huw.le
          have h2 := hdiff w v hw0.le hwv.le
          have hwu : α * (w - u) = β * (v - w) := by
            simp only [w]; nlinarith
          have hcomb : α * (S₁ u - S₁ w) ≥ β * (S₁ w - S₁ v) := by
            rw [h1, h2]
            calc α * (∫ s in Ioo u w, f₁ s) ≥ α * ((w - u) * f₁ w) :=
                  mul_le_mul_of_nonneg_left hleft hα
              _ = β * ((v - w) * f₁ w) := by linarith [congrArg (· * f₁ w) hwu]
              _ ≥ β * (∫ s in Ioo w v, f₁ s) := mul_le_mul_of_nonneg_left hright hβ
          have hsumw : α * S₁ w + β * S₁ w = S₁ w := by rw [← add_mul, hαβ, one_mul]
          linarith
  -- Single crossing of Δ(u) = d * S₁(u) - M * (1 - u / √3) on [0, √3]
  set Δ : ℝ → ℝ := fun u => d * S₁ u - M * (1 - u / Real.sqrt 3)
  have hΔ_conv : ConvexOn ℝ (Icc 0 (Real.sqrt 3)) Δ := by
    refine ⟨convex_Icc 0 (Real.sqrt 3), fun x hx y hy a b ha hb hab => ?_⟩
    have hc := hS₁_conv.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul, Δ] at hc ⊢
    have haff : 1 - (a * x + b * y) / Real.sqrt 3 =
        a * (1 - x / Real.sqrt 3) + b * (1 - y / Real.sqrt 3) := by
      have : a + b = 1 := hab
      field_simp [hs3_pos.ne']; nlinarith
    rw [haff]
    nlinarith
  have hcross : ∃ t₀ ≥ (0 : ℝ),
      (∀ u ∈ Ioo 0 t₀, d * S₁ u ≤ M * (∫ s in Ioi u, f₂ s)) ∧
      (∀ u ∈ Ioi t₀, M * (∫ s in Ioi u, f₂ s) ≤ d * S₁ u) := by
    set A : Set ℝ := {u ∈ Icc 0 (Real.sqrt 3) | Δ u ≤ 0}
    have h0A : (0 : ℝ) ∈ A := by
      refine ⟨⟨le_rfl, hs3_pos.le⟩, ?_⟩
      simp only [Δ, S₁, hf₁_mass, zero_div, sub_zero, mul_one]; linarith
    have hA_ne : A.Nonempty := ⟨0, h0A⟩
    have hA_bdd : BddAbove A := ⟨Real.sqrt 3, fun u hu => hu.1.2⟩
    set t₀ := sSup A
    have ht₀0 : 0 ≤ t₀ := le_csSup hA_bdd h0A
    have ht₀3 : t₀ ≤ Real.sqrt 3 := csSup_le hA_ne fun u hu => hu.1.2
    refine ⟨t₀, ht₀0, fun u hu => ?_, fun u hu => ?_⟩
    · have hu3 : u < Real.sqrt 3 := lt_of_lt_of_le hu.2 ht₀3
      rw [hf₂_tail u hu.1.le, ite_eq_left_iff.mpr (fun h => absurd hu3 h)]
      obtain ⟨t₂, ht₂A, hut₂⟩ := exists_lt_of_lt_csSup hA_ne hu.2
      have ht₂_pos : 0 < t₂ := lt_trans hu.1 hut₂
      set l := u / t₂
      have hl0 : 0 ≤ l := div_nonneg hu.1.le ht₂_pos.le
      have hl1 : l ≤ 1 := (div_le_one ht₂_pos).mpr hut₂.le
      have hcomb : (1 - l) • (0 : ℝ) + l • t₂ = u := by
        simp only [smul_eq_mul, l]; field_simp [ht₂_pos.ne']; ring
      have hc := hΔ_conv.2 ⟨le_rfl, hs3_pos.le⟩ ht₂A.1 (sub_nonneg.mpr hl1) hl0 (sub_add_cancel 1 l)
      rw [hcomb] at hc
      simp only [smul_eq_mul] at hc
      have hΔ0 : Δ 0 ≤ 0 := h0A.2
      have hΔu : Δ u ≤ 0 := le_trans hc (by nlinarith [ht₂A.2])
      simp only [Δ] at hΔu; linarith
    · rw [hf₂_tail u (le_trans ht₀0 hu.le)]
      by_cases hu3 : u < Real.sqrt 3
      · rw [ite_eq_left_iff.mpr (fun h => absurd hu3 h)]
        have hnot : u ∉ A := fun hmem => not_lt_of_ge (le_csSup hA_bdd hmem) hu
        have hΔu : 0 ≤ Δ u := by
          by_contra hlt; push Not at hlt
          exact hnot ⟨⟨le_trans ht₀0 hu.le, hu3.le⟩, hlt.le⟩
        simp only [Δ] at hΔu; linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hu3), mul_zero]
        exact mul_nonneg hd0.le (setIntegral_nonneg measurableSet_Ioi fun s hs =>
          hf₁_nn s (lt_of_le_of_lt (le_trans ht₀0 hu.le) hs))
  -- Fourth moment inequality: d * ∫ s^4 f₁ ≤ M * ∫ s^4 f₂
  have hmom4 : d * (∫ s in Ioi (0 : ℝ), s ^ 4 * f₁ s) ≤ M * (∫ s in Ioi (0 : ℝ), s ^ 4 * f₂ s) := by
    rw [hf₁_pow4_eq, hf₂_pow4_eq]
    have hI4_pos : 0 < unifIntervalExp (fun t => t ^ 4) := by
      rw [unifIntervalExp_pow_four]; norm_num
    have h1 := (div_le_iff₀ hI4_pos).mp hB4
    calc d * ((∫ t in Ioi (0 : ℝ), t ^ 4 * fY t) / d ^ 4)
        = (∫ t in Ioi (0 : ℝ), t ^ 4 * fY t) / d ^ 3 := by field_simp [hd0.ne']
      _ ≤ (M * d ^ 3 * unifIntervalExp (fun t => t ^ 4)) / d ^ 3 :=
          div_le_div_of_nonneg_right h1 (pow_nonneg hd0.le 3)
      _ = M * unifIntervalExp (fun t => t ^ 4) := by field_simp [hd0.ne']
  -- Integrability of φ * f₁ and φ * f₂ on Ioi 0
  have hf₁_pow1 : IntegrableOn (fun s => s * f₁ s) (Ioi 0) := by
    refine (hf₁_int.add hf₁_pow4).mono'
      (continuous_id.aestronglyMeasurable.mul hf₁_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le (hf₁_nn s hs))]
    have h1 : s ≤ 1 + s ^ 4 := by
      rcases le_total s 1 with hle | hge
      · linarith [pow_nonneg hs.le 4]
      · have h2 : s ≤ s ^ 2 := by nlinarith
        have h3 : s ^ 2 ≤ s ^ 4 := by nlinarith [sq_nonneg s]
        linarith
    have := mul_le_mul_of_nonneg_right h1 (hf₁_nn s hs)
    linarith
  have hint_φ1 : IntegrableOn (fun s => φ s * f₁ s) (Ioi 0) := by
    refine (hf₁_pow1.add hf₁_pow4).mono' ?_ ?_
    · have hmeas_eq : (fun s : ℝ => φ s * f₁ s) =ᵐ[volume.restrict (Ioi 0)]
          (fun s : ℝ => φ |s| * f₁ s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; rw [abs_of_pos hs]
      exact ((admissibleFn_measurable hφ).aestronglyMeasurable.mul hf₁_int.aestronglyMeasurable).congr hmeas_eq.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hle := Potential.admissibleFn_le_max hφ hs.le
      have hle' : φ s ≤ s + s ^ 4 :=
        hle.trans (max_le (le_add_of_nonneg_right (pow_nonneg hs.le 4)) (le_add_of_nonneg_left hs.le))
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ.2.1 s hs.le) (hf₁_nn s hs))]
      have := mul_le_mul_of_nonneg_right hle' (hf₁_nn s hs)
      linarith
  have hint_φ2 : IntegrableOn (fun s => φ s * f₂ s) (Ioi 0) := by
    have heq : (fun s => φ s * f₂ s) = (Ioo 0 (Real.sqrt 3)).indicator (fun s => φ s * (Real.sqrt 3)⁻¹) := by
      funext s; by_cases hs : s ∈ Ioo 0 (Real.sqrt 3) <;> simp [f₂, hs]
    rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact ((hφ.1.mono (fun s (hs : s ∈ Icc 0 (Real.sqrt 3)) => hs.1)).mul continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  -- Apply concave_approx_order with h(z) = φ(z^(1/4)), p = 4
  set h : ℝ → ℝ := fun z => φ (z ^ (1 / 4 : ℝ))
  have hh_cont : ContinuousOn h (Ici 0) :=
    hφ.1.comp (continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn
      (fun z hz => Real.rpow_nonneg hz _)
  have hh_mono : MonotoneOn h (Ici 0) := fun a ha b _ hab =>
    Potential.admissibleFn_mono hφ (Real.rpow_nonneg ha _) (Real.rpow_nonneg (le_trans ha hab) _)
      (Real.rpow_le_rpow ha hab (by norm_num))
  have hh0 : h 0 = 0 := by simp [h, hφ.2.2.1]
  have hh_eq : ∀ s > (0 : ℝ), h (s ^ (4 : ℝ)) = φ s := fun s hs => by
    simp only [h, ← Real.rpow_mul hs.le]; norm_num
  have hcongr_1 : (∫ s in Ioi (0 : ℝ), h (s ^ (4 : ℝ)) * f₁ s) = ∫ t in Ioi (0 : ℝ), φ (t / d) * fY t := by
    rw [hscale_eq φ]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [hh_eq s hs]
  have hcongr_2 : (∫ s in Ioi (0 : ℝ), h (s ^ (4 : ℝ)) * f₂ s) = unifIntervalExp φ := by
    have heq : ∀ s ∈ Ioi (0 : ℝ), h (s ^ (4 : ℝ)) * f₂ s =
        (Ioo 0 (Real.sqrt 3)).indicator (fun s => (Real.sqrt 3)⁻¹ * φ s) s := fun s hs => by
      rw [hh_eq s hs]
      by_cases hs3 : s ∈ Ioo 0 (Real.sqrt 3) <;> simp [f₂, hs3, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Ioo_subset_Ioi_self, integral_const_mul]; rfl
  have hmain := concave_approx_order hII.2 hh_cont hh_mono hh0 (by norm_num : (0 : ℝ) < 4)
    hd0.le hM_nn hf₁_nn hf₂_nn hf₁_int.aestronglyMeasurable hf₂_int.aestronglyMeasurable
    (IntegrableOn.congr_fun hint_φ1 (fun s hs => by change φ s * f₁ s = h (s ^ (4 : ℝ)) * f₁ s; rw [hh_eq s hs]) measurableSet_Ioi)
    (IntegrableOn.congr_fun hint_φ2 (fun s hs => by change φ s * f₂ s = h (s ^ (4 : ℝ)) * f₂ s; rw [hh_eq s hs]) measurableSet_Ioi)
    (fun c hc => by
      have hpow4 : ∀ (f : ℝ → ℝ), (∫ s in Ioi (0 : ℝ), min (s ^ (4 : ℝ)) c * f s) =
          ∫ s in Ioi (0 : ℝ), min (s ^ (4 : ℕ)) c * f s := fun f =>
        setIntegral_congr_fun measurableSet_Ioi fun s _ => by norm_cast
      rw [hpow4 f₁, hpow4 f₂]
      exact tail_crossing_min_le (k := 4) (by omega) hd0.le hM_nn hf₁_nn hf₂_nn
        hf₁_int hf₂_int hf₁_pow4 hf₂_pow4 hcross hmom4 hc)
    (fun c hc => ((integral_min_pow_eq_tail (k := 4) (by omega) hf₁_nn hf₁_int hc).1).congr_fun
      (fun s _ => by norm_cast) measurableSet_Ioi)
    (fun c hc => ((integral_min_pow_eq_tail (k := 4) (by omega) hf₂_nn hf₂_int hc).1).congr_fun
      (fun s _ => by norm_cast) measurableSet_Ioi)
  rw [hcongr_1, hcongr_2] at hmain
  exact hmain

/-- Quadratic sign-pattern lemma: for `a > 0`, `Q(t) = a t^2 + b t + c` is `≥ 0` outside a single
subinterval `(t₁, t₂) ⊆ (0, ∞)` and `≤ 0` inside `(t₁, t₂)`. -/
private lemma quadratic_sign_pattern {a b c : ℝ} (ha : 0 < a) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
      (∀ t ∈ Ioo 0 t₁, 0 ≤ a * t ^ 2 + b * t + c) ∧
      (∀ t ∈ Ioo t₁ t₂, a * t ^ 2 + b * t + c ≤ 0) ∧
      (∀ t ∈ Ioi t₂, 0 ≤ a * t ^ 2 + b * t + c) := by
  set D := b ^ 2 - 4 * a * c
  by_cases hD : D ≤ 0
  · refine ⟨0, 0, le_rfl, le_rfl, fun _ ht => absurd ht.2 (not_lt.mpr ht.1.le),
      fun _ ht => absurd ht.2 (not_lt.mpr ht.1.le), fun t _ => ?_⟩
    have hsq : 4 * a * (a * t ^ 2 + b * t + c) = (2 * a * t + b) ^ 2 - D := by
      simp only [D]; ring
    have hpos : 0 ≤ 4 * a * (a * t ^ 2 + b * t + c) := by
      rw [hsq]; linarith [sq_nonneg (2 * a * t + b)]
    nlinarith
  · push Not at hD
    set r₁ := (-b - Real.sqrt D) / (2 * a)
    set r₂ := (-b + Real.sqrt D) / (2 * a)
    have hr12 : r₁ ≤ r₂ := by
      simp only [r₁, r₂]
      exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg D]) (by positivity)
    have hfac : ∀ t : ℝ, a * t ^ 2 + b * t + c = a * (t - r₁) * (t - r₂) := fun t => by
      have hsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD.le
      simp only [r₁, r₂]
      field_simp [ha.ne']
      nlinarith [hsq, show D = b ^ 2 - 4 * a * c from rfl]
    refine ⟨max 0 r₁, max 0 r₂, le_max_left _ _, max_le_max_left 0 hr12,
      fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hfac t]
      have h1 : t < r₁ := by
        by_contra hge; push Not at hge
        have : max 0 r₁ ≤ t := max_le ht.1.le hge
        linarith [ht.2]
      have h2 : t < r₂ := lt_of_lt_of_le h1 hr12
      have hprod : 0 ≤ (t - r₁) * (t - r₂) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      rw [mul_assoc]; exact mul_nonneg ha.le hprod
    · rw [hfac t]
      have h1 : r₁ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      have h2 : t < r₂ := by
        by_contra hge; push Not at hge
        have : max 0 r₂ ≤ t := max_le (le_trans (le_max_left _ _) ht.1.le) hge
        linarith [ht.2]
      have hprod : (t - r₁) * (t - r₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos ha.le hprod
    · rw [hfac t]
      have h2 : r₂ < t := lt_of_le_of_lt (le_max_right _ _) ht
      have h1 : r₁ < t := lt_of_le_of_lt hr12 h2
      have hprod : 0 ≤ (t - r₁) * (t - r₂) := mul_nonneg (by linarith) (by linarith)
      rw [mul_assoc]; exact mul_nonneg ha.le hprod

/-- Unified Step 5: `d * E[φ(Y / d)] ≤ M * E[φ(D)]` under `AdmissibleCondI φ` given the
size-biased sign pattern `-, +, -` and moment inequalities `hMA`, `hq`. -/
private lemma refY_le_refD_of_sign_pattern {fY fD : ℝ → ℝ} {d M : ℝ}
    (hfY_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fY t) (hfD_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fD t)
    (hfY_int1 : IntegrableOn (fun t => t * fY t) (Ioi 0))
    (hfD_int1 : IntegrableOn (fun t => t * fD t) (Ioi 0))
    (hfY_int4 : IntegrableOn (fun t => t ^ 4 * fY t) (Ioi 0))
    (hfD_int4 : IntegrableOn (fun t => t ^ 4 * fD t) (Ioi 0))
    (hfY_intq : IntegrableOn (fun t => t ^ (1 / 4 : ℝ) * fY t) (Ioi 0))
    (hfD_intq : IntegrableOn (fun t => t ^ (1 / 4 : ℝ) * fD t) (Ioi 0))
    (hEY_pos : 0 < ∫ t in Ioi (0 : ℝ), t * fY t)
    (hED_pos : 0 < ∫ t in Ioi (0 : ℝ), t * fD t)
    (hEDq_pos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t)
    (hd0 : 0 < d)
    (hMA : (∫ t in Ioi (0 : ℝ), t * fY t) / (∫ t in Ioi (0 : ℝ), t * fD t) ≤ M)
    (hq : ((∫ t in Ioi (0 : ℝ), t * fY t) / (∫ t in Ioi (0 : ℝ), t * fD t)) *
        d ^ ((1 / 4 : ℝ) - 1) ≤
      (∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fY t) /
        (∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t))
    (hsign : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
      (∀ t ∈ Ioo 0 t₁, (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t) ≤
        (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t) ∧
      (∀ t ∈ Ioo t₁ t₂, (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t ≤
        (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t)) ∧
      (∀ t ∈ Ioi t₂, (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t) ≤
        (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t))
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) (hI : AdmissibleCondI φ) :
    d * (∫ t in Ioi (0 : ℝ), φ (t / d) * fY t) ≤ M * (∫ t in Ioi (0 : ℝ), φ t * fD t) := by
  set EY := ∫ t in Ioi (0 : ℝ), t * fY t
  set ED := ∫ t in Ioi (0 : ℝ), t * fD t
  set A := EY / ED
  set p₁ : ℝ → ℝ := fun t => (d ^ 2 / EY) * t * fY (d * t)
  set p₂ : ℝ → ℝ := fun t => (1 / ED) * t * fD t
  have hp₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ p₁ t := fun t ht =>
    mul_nonneg (mul_nonneg (by positivity) ht.le) (hfY_nn (d * t) (mul_pos hd0 ht))
  have hp₂_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ p₂ t := fun t ht =>
    mul_nonneg (mul_nonneg (by positivity) ht.le) (hfD_nn t ht)
  -- Scaling helper for p₁: ∫ F t * p₁ t = (d / EY) * ∫ F (s / d) * s * fY s
  have hscale_p1_int : ∀ (F : ℝ → ℝ),
      IntegrableOn (fun s => F (s / d) * (s * fY s)) (Ioi 0) →
      IntegrableOn (fun t => F t * p₁ t) (Ioi 0) := fun F hF => by
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun s => F (s / d) * (s * fY s)) 0 hd0).mpr (by simpa using hF)
    exact IntegrableOn.congr_fun (hcomp.const_mul (d / EY)) (fun t _ => by
      simp only [p₁, mul_div_cancel_left₀ _ hd0.ne']; ring) measurableSet_Ioi
  have hscale_p1_eq : ∀ (F : ℝ → ℝ),
      (∫ t in Ioi (0 : ℝ), F t * p₁ t) = (1 / EY) * ∫ s in Ioi (0 : ℝ), F (s / d) * (s * fY s) := by
    intro F
    have h := integral_comp_mul_left_Ioi (fun s => F (s / d) * (s * fY s)) 0 hd0
    simp only [mul_zero, smul_eq_mul, mul_div_cancel_left₀ _ hd0.ne'] at h
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), F t * p₁ t = (d / EY) * (F t * (d * t * fY (d * t))) := fun t _ => by
      simp only [p₁]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, h]
    field_simp [hd0.ne', hEY_pos.ne']
  have hp₁_int : IntegrableOn p₁ (Ioi 0) := by
    simpa using hscale_p1_int (fun _ => 1) (by simpa using hfY_int1)
  have hp₁_mass : (∫ t in Ioi (0 : ℝ), p₁ t) = 1 := by
    have h := hscale_p1_eq (fun _ => 1)
    simp only [one_mul] at h
    rw [h, one_div_mul_cancel hEY_pos.ne']
  have hp₂_int : IntegrableOn p₂ (Ioi 0) :=
    IntegrableOn.congr_fun (hfD_int1.const_mul (1 / ED)) (fun t _ => by simp only [p₂]; ring) measurableSet_Ioi
  have hp₂_mass : (∫ t in Ioi (0 : ℝ), p₂ t) = 1 := by
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), p₂ t = (1 / ED) * (t * fD t) := fun t _ => by
      simp only [p₂]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      one_div_mul_cancel hED_pos.ne']
  have hp₁_neg : IntegrableOn (fun t => t ^ (-(3 / 4 : ℝ)) * p₁ t) (Ioi 0) := by
    refine hscale_p1_int (fun t => t ^ (-(3 / 4 : ℝ))) ?_
    refine IntegrableOn.congr_fun (hfY_intq.const_mul (d ^ (3 / 4 : ℝ))) (fun s hs => ?_) measurableSet_Ioi
    rw [Real.div_rpow hs.le hd0.le, Real.rpow_neg hd0.le, div_inv_eq_mul]
    have hpow : s ^ (-(3 / 4 : ℝ)) * s = s ^ (1 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs]; norm_num
    calc d ^ (3 / 4 : ℝ) * (s ^ (1 / 4 : ℝ) * fY s)
        = d ^ (3 / 4 : ℝ) * ((s ^ (-(3 / 4 : ℝ)) * s) * fY s) := by rw [hpow]
      _ = s ^ (-(3 / 4 : ℝ)) * d ^ (3 / 4 : ℝ) * (s * fY s) := by ring
  have hp₂_neg : IntegrableOn (fun t => t ^ (-(3 / 4 : ℝ)) * p₂ t) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hfD_intq.const_mul (1 / ED)) (fun t ht => ?_) measurableSet_Ioi
    have hpow : t ^ (-(3 / 4 : ℝ)) * t = t ^ (1 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; norm_num
    simp only [p₂]
    calc 1 / ED * (t ^ (1 / 4 : ℝ) * fD t)
        = 1 / ED * ((t ^ (-(3 / 4 : ℝ)) * t) * fD t) := by rw [hpow]
      _ = t ^ (-(3 / 4 : ℝ)) * (1 / ED * t * fD t) := by ring
  have hmean_le : (∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₁ t) ≤
      ∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₂ t := by
    have h1 : (∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₁ t) =
        -(d ^ (3 / 4 : ℝ) / EY * ∫ s in Ioi (0 : ℝ), s ^ (1 / 4 : ℝ) * fY s) := by
      have hneg : (∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₁ t) =
          -(∫ t in Ioi (0 : ℝ), t ^ (-(3 / 4 : ℝ)) * p₁ t) := by
        rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
      rw [hneg, hscale_p1_eq (fun t => t ^ (-(3 / 4 : ℝ)))]
      have hcongr : ∀ s ∈ Ioi (0 : ℝ),
          (s / d) ^ (-(3 / 4 : ℝ)) * (s * fY s) = d ^ (3 / 4 : ℝ) * (s ^ (1 / 4 : ℝ) * fY s) := fun s hs => by
        rw [Real.div_rpow hs.le hd0.le, Real.rpow_neg hd0.le, div_inv_eq_mul]
        have hpow : s ^ (-(3 / 4 : ℝ)) * s = s ^ (1 / 4 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs]; norm_num
        calc s ^ (-(3 / 4 : ℝ)) * d ^ (3 / 4 : ℝ) * (s * fY s)
            = d ^ (3 / 4 : ℝ) * ((s ^ (-(3 / 4 : ℝ)) * s) * fY s) := by ring
          _ = d ^ (3 / 4 : ℝ) * (s ^ (1 / 4 : ℝ) * fY s) := by rw [hpow]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
      ring
    have h2 : (∫ t in Ioi (0 : ℝ), -(t ^ (-(3 / 4 : ℝ))) * p₂ t) =
        -(1 / ED * ∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t) := by
      have hcongr : ∀ t ∈ Ioi (0 : ℝ),
          -(t ^ (-(3 / 4 : ℝ))) * p₂ t = -(1 / ED) * (t ^ (1 / 4 : ℝ) * fD t) := fun t ht => by
        have hpow : t ^ (-(3 / 4 : ℝ)) * t = t ^ (1 / 4 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht]; norm_num
        simp only [p₂]
        calc -(t ^ (-(3 / 4 : ℝ))) * (1 / ED * t * fD t)
            = -(1 / ED) * ((t ^ (-(3 / 4 : ℝ)) * t) * fD t) := by ring
          _ = -(1 / ED) * (t ^ (1 / 4 : ℝ) * fD t) := by rw [hpow]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
      ring
    rw [h1, h2]
    -- Rearrange hq: (EY / ED) * d^(-3/4) ≤ E[Y^(1/4)] / E[D^(1/4)]
    have hdq_eq : d ^ ((1 / 4 : ℝ) - 1) = (d ^ (3 / 4 : ℝ))⁻¹ := by
      rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hd0.le]
    rw [hdq_eq] at hq
    have hq1 : (EY / ED) * (d ^ (3 / 4 : ℝ))⁻¹ * (∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t) ≤
        ∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fY t :=
      (le_div_iff₀ hEDq_pos).mp hq
    have hpos_fac : 0 < d ^ (3 / 4 : ℝ) / EY := div_pos (Real.rpow_pos_of_pos hd0 _) hEY_pos
    have hq2 := mul_le_mul_of_nonneg_left hq1 hpos_fac.le
    have hlhs : d ^ (3 / 4 : ℝ) / EY *
        (EY / ED * (d ^ (3 / 4 : ℝ))⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t) =
        1 / ED * ∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t := by
      field_simp [hEY_pos.ne', hED_pos.ne', (Real.rpow_pos_of_pos hd0 (3 / 4 : ℝ)).ne']
    rw [hlhs] at hq2
    linarith
  -- Extract w from AdmissibleCondI φ
  obtain ⟨_, w, hw_conv, hw_mono, hw_eq⟩ := hI
  have hw_nn : ∀ x < (0 : ℝ), 0 ≤ w x := fun x hx => by
    set t := (-x) ^ (-(4 / 3 : ℝ))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (neg_pos.mpr hx) _
    have hx_eq : -(t ^ (-(3 / 4 : ℝ))) = x := by
      simp only [t, ← Real.rpow_mul (neg_pos.mpr hx).le]; norm_num
    rw [← hx_eq, ← hw_eq t ht_pos]
    exact div_nonneg (hφ.2.1 t ht_pos.le) ht_pos.le
  -- Integrability of w (-t^(-3/4)) * pᵢ t = (φ t / t) * pᵢ t
  have hφ_le_div : ∀ t > (0 : ℝ), φ t / t ≤ 1 + t ^ 3 := fun t ht => by
    have hle := Potential.admissibleFn_le_max hφ ht.le
    have h1 : φ t ≤ t + t ^ 4 :=
      hle.trans (max_le (le_add_of_nonneg_right (pow_nonneg ht.le 4)) (le_add_of_nonneg_left ht.le))
    rw [div_le_iff₀ ht]; linarith
  have hw_int₁ : IntegrableOn (fun t => w (-(t ^ (-(3 / 4 : ℝ)))) * p₁ t) (Ioi 0) := by
    refine hscale_p1_int (fun t => w (-(t ^ (-(3 / 4 : ℝ))))) ?_
    have hdom : IntegrableOn (fun s => (1 + (s / d) ^ 3) * (s * fY s)) (Ioi 0) := by
      have h4 : IntegrableOn (fun s => (d ^ 3)⁻¹ * (s ^ 4 * fY s)) (Ioi 0) :=
        hfY_int4.const_mul _
      exact IntegrableOn.congr_fun (hfY_int1.add h4) (fun s _ => by
        simp only [Pi.add_apply]; rw [div_pow]; ring) measurableSet_Ioi
    refine hdom.mono' ?_ ?_
    · have hcongr : (fun s : ℝ => w (-((s / d) ^ (-(3 / 4 : ℝ)))) * (s * fY s)) =ᵐ[volume.restrict (Ioi 0)]
          (fun s : ℝ => (φ |s / d| / (s / d)) * (s * fY s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [← hw_eq (s / d) (div_pos hs hd0), abs_of_pos (div_pos hs hd0)]
      have hmeas : AEStronglyMeasurable (fun s : ℝ => (φ |s / d| / (s / d)) * (s * fY s))
          (volume.restrict (Ioi 0)) :=
        (((admissibleFn_measurable hφ).comp (measurable_id.div_const d)).div
          (measurable_id.div_const d)).aestronglyMeasurable.mul hfY_int1.aestronglyMeasurable
      exact hmeas.congr hcongr.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [← hw_eq (s / d) (div_pos hs hd0), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (div_nonneg (hφ.2.1 _ (div_pos hs hd0).le) (div_pos hs hd0).le)
          (mul_nonneg hs.le (hfY_nn s hs)))]
      exact mul_le_mul_of_nonneg_right (hφ_le_div (s / d) (div_pos hs hd0))
        (mul_nonneg hs.le (hfY_nn s hs))
  have hw_int₂ : IntegrableOn (fun t => w (-(t ^ (-(3 / 4 : ℝ)))) * p₂ t) (Ioi 0) := by
    have hdom : IntegrableOn (fun t => (1 / ED) * (t * fD t + t ^ 4 * fD t)) (Ioi 0) :=
      (hfD_int1.add hfD_int4).const_mul (1 / ED)
    refine hdom.mono' ?_ ?_
    · have hcongr : (fun t : ℝ => w (-(t ^ (-(3 / 4 : ℝ)))) * p₂ t) =ᵐ[volume.restrict (Ioi 0)]
          (fun t : ℝ => (φ |t| / t) * p₂ t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [← hw_eq t ht, abs_of_pos ht]
      exact (((admissibleFn_measurable hφ).div measurable_id).aestronglyMeasurable.mul
        hp₂_int.aestronglyMeasurable).congr hcongr.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← hw_eq t ht, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (div_nonneg (hφ.2.1 t ht.le) ht.le) (hp₂_nn t ht))]
      have h1 := mul_le_mul_of_nonneg_right (hφ_le_div t ht) (hp₂_nn t ht)
      have h2 : (1 + t ^ 3) * p₂ t = (1 / ED) * (t * fD t + t ^ 4 * fD t) := by
        simp only [p₂]; ring
      linarith
  have hord := size_biased_order hw_conv hw_mono hw_nn hp₁_nn hp₂_nn hp₁_int hp₂_int
    hp₁_mass hp₂_mass hp₁_neg hp₂_neg hmean_le hw_int₁ hw_int₂ hsign
  -- Convert back to d * E[φ(Y / d)] ≤ A * E[φ(D)] ≤ M * E[φ(D)]
  have h1 : (∫ t in Ioi (0 : ℝ), w (-(t ^ (-(3 / 4 : ℝ)))) * p₁ t) =
      (d / EY) * ∫ s in Ioi (0 : ℝ), φ (s / d) * fY s := by
    rw [hscale_p1_eq (fun t => w (-(t ^ (-(3 / 4 : ℝ)))))]
    have hcongr : ∀ s ∈ Ioi (0 : ℝ),
        w (-((s / d) ^ (-(3 / 4 : ℝ)))) * (s * fY s) = d * (φ (s / d) * fY s) := fun s hs => by
      rw [← hw_eq (s / d) (div_pos hs hd0)]
      field_simp [hd0.ne', hs.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    ring
  have h2 : (∫ t in Ioi (0 : ℝ), w (-(t ^ (-(3 / 4 : ℝ)))) * p₂ t) =
      (1 / ED) * ∫ t in Ioi (0 : ℝ), φ t * fD t := by
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        w (-(t ^ (-(3 / 4 : ℝ)))) * p₂ t = (1 / ED) * (φ t * fD t) := fun t ht => by
      rw [← hw_eq t ht]; simp only [p₂]; field_simp [ht.ne', hED_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  rw [h1, h2] at hord
  have hA_ineq : d * (∫ s in Ioi (0 : ℝ), φ (s / d) * fY s) ≤
      A * (∫ t in Ioi (0 : ℝ), φ t * fD t) := by
    have hmul := mul_le_mul_of_nonneg_left hord hEY_pos.le
    have hlhs : EY * (d / EY * ∫ s in Ioi (0 : ℝ), φ (s / d) * fY s) =
        d * ∫ s in Ioi (0 : ℝ), φ (s / d) * fY s := by field_simp [hEY_pos.ne']
    have hrhs : EY * (1 / ED * ∫ t in Ioi (0 : ℝ), φ t * fD t) =
        A * ∫ t in Ioi (0 : ℝ), φ t * fD t := by simp only [A]; ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hφD_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), φ t * fD t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (hφ.2.1 t ht.le) (hfD_nn t ht)
  exact hA_ineq.trans (mul_le_mul_of_nonneg_right hMA hφD_nn)

/-- 1D marginal density of `bodyRefYExp` for `n = m + 1 ≥ 3`. -/
private lemma bodyRefY_density {m : ℕ} (hm : 2 ≤ m) :
    let R0 := Real.sqrt (((m + 1 : ℕ) : ℝ) + 2)
    let C := (∫ s in Ioo (0 : ℝ) R0, (1 - s ^ 2 / R0 ^ 2) ^ ((m : ℝ) / 2))⁻¹
    let fY : ℝ → ℝ := (Ioo (0 : ℝ) R0).indicator (fun s => C * (1 - s ^ 2 / R0 ^ 2) ^ ((m : ℝ) / 2))
    (0 < R0) ∧
    (0 < C) ∧
    (∀ s ∈ Ioi (0 : ℝ), 0 ≤ fY s) ∧
    IntegrableOn fY (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), fY s) = 1 ∧
    AntitoneOn fY (Ioi 0) ∧
    (∀ d > (0 : ℝ), ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Ici 0) → (∀ t ≥ 0, 0 ≤ ψ t) →
      bodyRefYExp (m + 1) (Nat.succ_pos m) d ψ = ∫ s in Ioi (0 : ℝ), ψ (s / d) * fY s) := by
  set R0 := Real.sqrt (((m + 1 : ℕ) : ℝ) + 2) with hR0_def
  have hR0_pos : 0 < R0 := Real.sqrt_pos.mpr (by positivity)
  have hR0_sq : R0 ^ 2 = ((m + 1 : ℕ) : ℝ) + 2 := Real.sq_sqrt (by positivity)
  set g0 : ℝ → ℝ := fun s => (1 - s ^ 2 / R0 ^ 2) ^ ((m : ℝ) / 2)
  have hg0_cont : ContinuousOn g0 (Icc 0 R0) :=
    ((continuous_const.sub ((continuous_pow 2).div_const (R0 ^ 2))).rpow_const
      (fun _ => Or.inr (by positivity : 0 ≤ (m : ℝ) / 2))).continuousOn
  have hg0_pos : ∀ s ∈ Ioo (0 : ℝ) R0, 0 < g0 s := fun s hs => by
    apply Real.rpow_pos_of_pos
    have : s ^ 2 < R0 ^ 2 := by nlinarith [hs.1, hs.2]
    rw [sub_pos, div_lt_one (sq_pos_of_pos hR0_pos)]
    exact this
  have hg0_int : IntegrableOn g0 (Ioo 0 R0) :=
    hg0_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI_pos : 0 < ∫ s in Ioo (0 : ℝ) R0, g0 s := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => (hg0_pos s hs).le) hg0_int]
    have hsub : Ioo (0 : ℝ) R0 ⊆ Function.support g0 ∩ Ioo 0 R0 := fun s hs =>
      ⟨(hg0_pos s hs).ne', hs⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hR0_pos)
      (measure_mono hsub)
  set C := (∫ s in Ioo (0 : ℝ) R0, g0 s)⁻¹
  have hC_pos : 0 < C := inv_pos.mpr hI_pos
  set fY : ℝ → ℝ := (Ioo (0 : ℝ) R0).indicator (fun s => C * g0 s)
  have hfY_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ fY s := fun s _ => by
    dsimp only [fY]
    by_cases hs : s ∈ Ioo 0 R0
    · rw [Set.indicator_of_mem hs]; exact mul_nonneg hC_pos.le (hg0_pos s hs).le
    · rw [Set.indicator_of_notMem hs]
  have hfY_int : IntegrableOn fY (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact hg0_int.const_mul C
  have hfY_mass : (∫ s in Ioi (0 : ℝ), fY s) = 1 := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Ioo_subset_Ioi_self,
      integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  have hfY_anti : AntitoneOn fY (Ioi 0) := by
    intro a ha b hb hab
    dsimp only [fY]
    by_cases hbR : b < R0
    · have haR : a < R0 := lt_of_le_of_lt hab hbR
      rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ha, haR⟩),
        Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hb, hbR⟩)]
      refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
      refine Real.rpow_le_rpow (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hR0_pos)).mpr (by nlinarith [hb.out, hbR]))) ?_ (by positivity)
      have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [ha.out]
      linarith [div_le_div_of_nonneg_right hsq (sq_pos_of_pos hR0_pos).le]
    · rw [Set.indicator_of_notMem (fun (h : b ∈ Ioo 0 R0) => hbR h.2)]
      exact hfY_nn a ha
  -- Compute slice volume of scaledBall (m + 1) via e := piFinSuccAbove 0
  set Bm : Set (Vec m) := {y : Vec m | sqNormVec y ≤ 1}
  have hBm_meas : MeasurableSet Bm := by
    have hc : Continuous (fun y : Vec m => sqNormVec y) := by
      unfold sqNormVec innerVec
      exact Finset.induction_on Finset.univ (by simp [continuous_const]) (fun i s hi ih => by
        simp only [Finset.sum_insert hi]
        exact ((continuous_apply i).mul (continuous_apply i)).add ih)
    exact isClosed_le hc continuous_const |>.measurableSet
  have hBm_pos : 0 < volume Bm ∧ volume Bm ≠ ⊤ := by
    have hsub1 : Metric.ball (0 : Vec m) (1 / Real.sqrt (m : ℝ)) ⊆ Bm := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (div_pos zero_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))))] at hy
      change ∑ i : Fin m, y i * y i ≤ 1
      have hterm : ∀ i : Fin m, y i * y i ≤ 1 / (m : ℝ) := fun i => by
        have h1 : |y i| < 1 / Real.sqrt (m : ℝ) := by simpa [Real.norm_eq_abs] using hy i
        have h2 : |y i| ^ 2 ≤ (1 / Real.sqrt (m : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1.le 2
        rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg m), sq] at h2
        exact h2
      calc ∑ i : Fin m, y i * y i ≤ ∑ _i : Fin m, (1 / (m : ℝ)) := Finset.sum_le_sum fun i _ => hterm i
        _ = (m : ℝ) * (1 / (m : ℝ)) := by simp
        _ = 1 := mul_one_div_cancel (by exact_mod_cast (by omega : m ≠ 0))
    have hsub2 : Bm ⊆ Metric.closedBall (0 : Vec m) 1 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      have h1 : y i * y i ≤ ∑ j : Fin m, y j * y j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
      have h2 : y i ^ 2 ≤ 1 := by rw [sq]; exact h1.trans hy
      nlinarith [sq_abs (y i), abs_nonneg (y i)]
    refine ⟨lt_of_lt_of_le (isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr
      (div_pos zero_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m)))))) (measure_mono hsub1),
      ne_top_of_le_ne_top (isCompact_closedBall (0 : Vec m) 1).measure_lt_top.ne (measure_mono hsub2)⟩
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hsq_split : ∀ (s : ℝ) (y : Vec m), sqNormVec (e.symm (s, y)) = s ^ 2 + sqNormVec y := fun s y => by
    simp [sqNormVec, innerVec, Fin.sum_univ_succ, sq, e, MeasurableEquiv.piFinSuccAbove]
  have hball_meas : MeasurableSet (scaledBall (m + 1)) := by
    have hc : Continuous (fun x : Vec (m + 1) => sqNormVec x) := by
      unfold sqNormVec innerVec
      exact Finset.induction_on Finset.univ (by simp [continuous_const]) (fun i s hi ih => by
        simp only [Finset.sum_insert hi]
        exact ((continuous_apply i).mul (continuous_apply i)).add ih)
    exact (isClosed_le hc continuous_const).measurableSet
  -- Slice volume formula for every s : ℝ
  have hslice_vol : ∀ s : ℝ,
      volume {y : Vec m | e.symm (s, y) ∈ scaledBall (m + 1)} =
        if |s| < R0 then ENNReal.ofReal (R0 ^ m * g0 |s|) * volume Bm else 0 := by
    intro s
    by_cases hs : |s| < R0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hs h)]
      have hdiff_pos : 0 < R0 ^ 2 - s ^ 2 := by
        have hlt : s ^ 2 < R0 ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
        linarith
      have hrad_pos : 0 < Real.sqrt (R0 ^ 2 - s ^ 2) := Real.sqrt_pos.mpr hdiff_pos
      set r := Real.sqrt (R0 ^ 2 - s ^ 2)
      have hset_eq : {y : Vec m | e.symm (s, y) ∈ scaledBall (m + 1)} = r • Bm := by
        ext y
        simp only [Set.mem_ofPred_eq, scaledBall, hsq_split, ← hR0_sq, Set.mem_smul_set]
        constructor
        · intro hy
          refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hrad_pos.ne' y⟩
          change sqNormVec (r⁻¹ • y) ≤ 1
          have hsm : sqNormVec (r⁻¹ • y) = (r ^ 2)⁻¹ * sqNormVec y := by
            simp only [sqNormVec, innerVec_smul_left, innerVec_smul_right, sq]; ring
          rw [hsm, Real.sq_sqrt hdiff_pos.le, inv_mul_le_iff₀ hdiff_pos]
          linarith
        · rintro ⟨z, hz, rfl⟩
          have hsm : sqNormVec (r • z) = r ^ 2 * sqNormVec z := by
            simp only [sqNormVec, innerVec_smul_left, innerVec_smul_right, sq]; ring
          rw [hsm, Real.sq_sqrt hdiff_pos.le]
          have hz1 : sqNormVec z ≤ 1 := hz
          nlinarith
      rw [hset_eq, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hrad_pos m)]
      congr 2
      have hrm : r ^ m = R0 ^ m * g0 |s| := by
        have h1 : r = R0 * Real.sqrt (1 - |s| ^ 2 / R0 ^ 2) := by
          have hmul : R0 ^ 2 * (1 - |s| ^ 2 / R0 ^ 2) = R0 ^ 2 - s ^ 2 := by
            rw [sq_abs s]; field_simp [hR0_pos.ne']
          rw [show r = Real.sqrt (R0 ^ 2 * (1 - |s| ^ 2 / R0 ^ 2)) by rw [hmul],
            Real.sqrt_mul (sq_nonneg R0), Real.sqrt_sq hR0_pos.le]
        rw [h1, mul_pow]
        congr 1
        have hbase : 0 ≤ 1 - |s| ^ 2 / R0 ^ 2 := by
          rw [sub_nonneg, div_le_one (sq_pos_of_pos hR0_pos)]
          nlinarith [abs_nonneg s]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
        simp only [g0]; congr 1; ring
      rw [hrm]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]
      push Not at hs
      have hsub : {y : Vec m | e.symm (s, y) ∈ scaledBall (m + 1)} ⊆ {0} := by
        intro y hy
        simp only [Set.mem_ofPred_eq, scaledBall, hsq_split, ← hR0_sq] at hy
        have hs2 : R0 ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; nlinarith [hR0_pos]
        have hy0 : sqNormVec y = 0 := le_antisymm (by linarith) (innerVec_self_nonneg y)
        rw [Set.mem_singleton_iff]
        by_contra hne
        exact (innerVec_self_pos_of_ne_zero hne).ne' hy0
      have h0vol : (volume : Measure (Vec m)) {0} = 0 := by
        have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
        exact measure_singleton 0
      exact measure_mono_null hsub h0vol
  -- Tonelli for any measurable F : ℝ → ℝ≥0∞
  have hton_ball : ∀ (F : ℝ → ℝ≥0∞), Measurable F →
      (∫⁻ x : Vec (m + 1), F |x 0| * (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x) =
      ENNReal.ofReal (2 * R0 ^ m) * volume Bm * ∫⁻ s in Ioo (0 : ℝ) R0, F s * ENNReal.ofReal (g0 s) := by
    intro F hF
    have hmp : MeasurePreserving e.symm (volume : Measure (ℝ × Vec m)) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod]
    have hm_prod : Measurable (fun p : ℝ × Vec m =>
        F |e.symm p 0| * (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm p)) :=
      (hF.comp (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp e.symm.measurable))).mul
        ((measurable_const.indicator hball_meas).comp e.symm.measurable)
    rw [lintegral_prod _ hm_prod.aemeasurable]
    have hinner : ∀ s : ℝ,
        (∫⁻ y : Vec m, F |e.symm (s, y) 0| * (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (s, y))) =
        (Ioo (-R0) R0).indicator (fun s => ENNReal.ofReal (R0 ^ m) * volume Bm * (F |s| * ENNReal.ofReal (g0 |s|))) s := by
      intro s
      have h0 : ∀ y : Vec m, e.symm (s, y) 0 = s := fun y => piFinSuccAbove_symm_zero s y
      simp_rw [h0]
      have hcm := lintegral_const_mul (μ := (volume : Measure (Vec m))) (F |s|)
        (f := fun y : Vec m => (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (s, y)))
        ((measurable_const.indicator hball_meas).comp (e.symm.measurable.comp measurable_prodMk_left))
      rw [hcm]
      have hind : (fun y : Vec m => (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (s, y))) =
          {y : Vec m | e.symm (s, y) ∈ scaledBall (m + 1)}.indicator (fun _ => (1 : ℝ≥0∞)) := rfl
      have hs_meas : MeasurableSet {y : Vec m | e.symm (s, y) ∈ scaledBall (m + 1)} :=
        hball_meas.preimage (e.symm.measurable.comp measurable_prodMk_left)
      rw [hind, lintegral_indicator_const hs_meas, one_mul, hslice_vol s]
      by_cases hs : |s| < R0
      · have hmem : s ∈ Ioo (-R0) R0 := abs_lt.mp hs
        rw [ite_eq_left_iff.mpr (fun h => absurd hs h), Set.indicator_of_mem hmem,
          ENNReal.ofReal_mul (pow_nonneg hR0_pos.le m)]
        ring
      · have hnot : s ∉ Ioo (-R0) R0 := fun h => hs (abs_lt.mpr h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hs), Set.indicator_of_notMem hnot, mul_zero]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ioo,
      lintegral_const_mul' (ENNReal.ofReal (R0 ^ m) * volume Bm) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBm_pos.2)]
    -- Split Ioo (-R0) R0 into Ioo (-R0) 0 and Ioo 0 R0 using evenness
    have hsplit : (∫⁻ s in Ioo (-R0) R0, F |s| * ENNReal.ofReal (g0 |s|)) =
        2 * ∫⁻ s in Ioo (0 : ℝ) R0, F s * ENNReal.ofReal (g0 s) := by
      have hdisj : Disjoint (Ioo (-R0) 0) (Ico (0 : ℝ) R0) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1.2
      have hunion : Ioo (-R0) 0 ∪ Ico (0 : ℝ) R0 = Ioo (-R0) R0 :=
        Set.Ioo_union_Ico_eq_Ioo (neg_lt_zero.mpr hR0_pos) hR0_pos.le
      rw [← hunion, lintegral_union measurableSet_Ico hdisj,
        Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      have hneg : (∫⁻ s in Ioo (-R0) 0, F |s| * ENNReal.ofReal (g0 |s|)) =
          ∫⁻ s in Ioo (0 : ℝ) R0, F s * ENNReal.ofReal (g0 s) := by
        have hmp_neg : MeasurePreserving (fun s : ℝ => -s) (volume.restrict (Ioo 0 R0))
            (volume.restrict (Ioo (-R0) 0)) := by
          have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
            (s := Ioo (-R0) 0) measurableSet_Ioo
          have hpre : (fun s : ℝ => -s) ⁻¹' Ioo (-R0) 0 = Ioo 0 R0 := by
            ext s; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          rwa [hpre] at h
        rw [← hmp_neg.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        simp [abs_neg, abs_of_pos hs.1]
      have hpos : (∫⁻ s in Ioo (0 : ℝ) R0, F |s| * ENNReal.ofReal (g0 |s|)) =
          ∫⁻ s in Ioo (0 : ℝ) R0, F s * ENNReal.ofReal (g0 s) :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [abs_of_pos hs.1]
      rw [hneg, hpos, ← two_mul]
    rw [hsplit, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), show ENNReal.ofReal 2 = 2 by norm_num]
    ring
  -- Compute volume (scaledBall (m + 1)) from hton_ball with F = 1
  have hvol_ball : volume (scaledBall (m + 1)) =
      ENNReal.ofReal (2 * R0 ^ m) * volume Bm * ENNReal.ofReal (∫ s in Ioo (0 : ℝ) R0, g0 s) := by
    have h1 := hton_ball (fun _ => 1) measurable_const
    simp only [one_mul] at h1
    rw [lintegral_indicator hball_meas, setLIntegral_const, one_mul] at h1
    rw [h1, ofReal_integral_eq_lintegral_ofReal hg0_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => (hg0_pos s hs).le)]
  have hvol_ball_real : volume.real (scaledBall (m + 1)) =
      2 * R0 ^ m * volume.real Bm * ∫ s in Ioo (0 : ℝ) R0, g0 s := by
    have hBm_real_eq : volume Bm = ENNReal.ofReal (volume.real Bm) := (ENNReal.ofReal_toReal hBm_pos.2).symm
    have hreal : volume (scaledBall (m + 1)) =
        ENNReal.ofReal (2 * R0 ^ m * volume.real Bm * ∫ s in Ioo (0 : ℝ) R0, g0 s) := by
      rw [hvol_ball, hBm_real_eq, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    rw [Measure.real, hreal, ENNReal.toReal_ofReal (by positivity)]
  have hvol_ball_pos : 0 < volume.real (scaledBall (m + 1)) := by
    rw [hvol_ball_real]
    have hBm_rpos : 0 < volume.real Bm := ENNReal.toReal_pos hBm_pos.1.ne' hBm_pos.2
    positivity
  have hball_ne_top : volume (scaledBall (m + 1)) ≠ ⊤ := by
    rw [hvol_ball]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBm_pos.2) ENNReal.ofReal_ne_top
  -- Express bodyRefYExp (m + 1) _ d ψ as ∫ s in Ioi 0, ψ (s / d) * fY s
  refine ⟨hR0_pos, hC_pos, hfY_nn, hfY_int, hfY_mass, hfY_anti, fun d hd0 ψ hψ_cont hψ_nn => ?_⟩
  have hψ_meas : Measurable (fun s : ℝ => ψ (|s| / d)) :=
    (hψ_cont.comp_continuous (continuous_abs.div_const d) (fun s => div_nonneg (abs_nonneg s) hd0.le)).measurable
  have hint_lhs : Integrable (fun x : Vec (m + 1) => ψ (|x 0| / d) * unifDensity (scaledBall (m + 1)) x) volume := by
    have hbdd : ∃ M : ℝ, ∀ s ∈ Icc 0 (R0 / d), ψ s ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
        (hψ_cont.mono (fun s hs => hs.1))).bddAbove
      exact ⟨M, fun s hs => hM ⟨s, hs, rfl⟩⟩
    obtain ⟨M, hM⟩ := hbdd
    have hunif_int : Integrable (unifDensity (scaledBall (m + 1))) volume := by
      rw [unifDensity, integrable_indicator_iff hball_meas]
      exact integrableOn_const hball_ne_top
    refine (hunif_int.const_mul (max M 0)).mono'
      (((hψ_meas.comp (measurable_pi_apply 0)).mul (measurable_const.indicator hball_meas)).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ scaledBall (m + 1)
    · have hx0 : |x 0| ≤ R0 := by
        have h1 : x 0 * x 0 ≤ sqNormVec x :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ 0)
        have h2 : |x 0| ^ 2 ≤ R0 ^ 2 := by rw [sq_abs, sq, hR0_sq]; exact h1.trans hx
        nlinarith [abs_nonneg (x 0)]
      have hmem : |x 0| / d ∈ Icc 0 (R0 / d) :=
        ⟨div_nonneg (abs_nonneg _) hd0.le, div_le_div_of_nonneg_right hx0 hd0.le⟩
      have hunif_nn : 0 ≤ unifDensity (scaledBall (m + 1)) x := by
        rw [unifDensity, Set.indicator_of_mem hx]; exact inv_nonneg.mpr hvol_ball_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ_nn _ hmem.1) hunif_nn)]
      exact mul_le_mul_of_nonneg_right (le_trans (hM _ hmem) (le_max_left M 0)) hunif_nn
    · simp [unifDensity, Set.indicator_of_notMem hx]
  have hint_rhs : IntegrableOn (fun s => ψ (s / d) * fY s) (Ioi 0) := by
    have heq : (fun s => ψ (s / d) * fY s) = (Ioo 0 R0).indicator (fun s => ψ (s / d) * (C * g0 s)) := by
      funext s; by_cases hs : s ∈ Ioo 0 R0 <;> simp [fY, hs]
    rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    have hc : ContinuousOn (fun s => ψ (s / d) * (C * g0 s)) (Icc 0 R0) :=
      (hψ_cont.comp (continuous_id.div_const d).continuousOn (fun s (hs : s ∈ Icc 0 R0) => div_nonneg hs.1 hd0.le)).mul
        (continuousOn_const.mul hg0_cont)
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hofReal : ENNReal.ofReal (bodyRefYExp (m + 1) (Nat.succ_pos m) d ψ) =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), ψ (s / d) * fY s) := by
    change ENNReal.ofReal (∫ x : Vec (m + 1), ψ (|x 0| / d) * unifDensity (scaledBall (m + 1)) x) =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), ψ (s / d) * fY s)
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (Filter.Eventually.of_forall fun x => by
      refine mul_nonneg (hψ_nn _ (div_nonneg (abs_nonneg _) hd0.le)) ?_
      unfold unifDensity; by_cases hx : x ∈ scaledBall (m + 1)
      · rw [Set.indicator_of_mem hx]; exact inv_nonneg.mpr hvol_ball_pos.le
      · rw [Set.indicator_of_notMem hx])]
    have hcongr1 : (fun x : Vec (m + 1) => ENNReal.ofReal (ψ (|x 0| / d) * unifDensity (scaledBall (m + 1)) x)) =
        fun x => ENNReal.ofReal ((volume.real (scaledBall (m + 1)))⁻¹) *
          (ENNReal.ofReal (ψ (|x 0| / d)) * (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x) := by
      funext x
      by_cases hx : x ∈ scaledBall (m + 1)
      · rw [unifDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one,
          ENNReal.ofReal_mul (hψ_nn _ (div_nonneg (abs_nonneg _) hd0.le)), mul_comm]
      · rw [unifDensity, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero,
          mul_zero, ENNReal.ofReal_zero, mul_zero]
    rw [hcongr1, lintegral_const_mul' (ENNReal.ofReal ((volume.real (scaledBall (m + 1)))⁻¹)) _ ENNReal.ofReal_ne_top]
    have hton := hton_ball (fun s => ENNReal.ofReal (ψ (|s| / d))) (ENNReal.measurable_ofReal.comp hψ_meas)
    have hton' : (∫⁻ x : Vec (m + 1), ENNReal.ofReal (ψ (|x 0| / d)) *
        (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x) =
        ENNReal.ofReal (2 * R0 ^ m) * volume Bm *
          ∫⁻ s in Ioo (0 : ℝ) R0, ENNReal.ofReal (ψ (s / d)) * ENNReal.ofReal (g0 s) := by
      have heq1 : (∫⁻ x : Vec (m + 1), ENNReal.ofReal (ψ (|x 0| / d)) *
          (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x) =
          ∫⁻ x : Vec (m + 1), ENNReal.ofReal (ψ (|(|x 0|)| / d)) *
            (scaledBall (m + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        refine lintegral_congr fun x => by rw [abs_abs]
      rw [heq1, hton]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [abs_of_pos hs.1]
    rw [hton']
    have hcoeff : ENNReal.ofReal ((volume.real (scaledBall (m + 1)))⁻¹) *
        (ENNReal.ofReal (2 * R0 ^ m) * volume Bm) = ENNReal.ofReal C := by
      rw [hvol_ball_real, ← ENNReal.ofReal_toReal hBm_pos.2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      congr 1
      have hBm_rpos' : (volume Bm).toReal ≠ 0 := (ENNReal.toReal_pos hBm_pos.1.ne' hBm_pos.2).ne'
      simp only [C, Measure.real]
      field_simp [hR0_pos.ne', hBm_rpos', hI_pos.ne']
    rw [← mul_assoc, hcoeff, ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    have hcongr_rhs : (∫⁻ s in Ioo (0 : ℝ) R0,
        ENNReal.ofReal C * (ENNReal.ofReal (ψ (s / d)) * ENNReal.ofReal (g0 s))) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (ψ (s / d) * fY s) := by
      have hind : ∀ s ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (ψ (s / d) * fY s) =
          (Ioo 0 R0).indicator (fun s => ENNReal.ofReal C * (ENNReal.ofReal (ψ (s / d)) * ENNReal.ofReal (g0 s))) s := fun s hs => by
        dsimp only [fY]
        by_cases hsR : s ∈ Ioo 0 R0
        · rw [Set.indicator_of_mem hsR, Set.indicator_of_mem hsR,
            ENNReal.ofReal_mul (hψ_nn _ (div_nonneg hs.le hd0.le)),
            ENNReal.ofReal_mul hC_pos.le]
          ring
        · rw [Set.indicator_of_notMem hsR, Set.indicator_of_notMem hsR, mul_zero, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hind, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    rw [hcongr_rhs, ← ofReal_integral_eq_lintegral_ofReal hint_rhs
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        mul_nonneg (hψ_nn _ (div_nonneg hs.le hd0.le)) (hfY_nn s hs))]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => by
    refine mul_nonneg (hψ_nn _ (div_nonneg (abs_nonneg _) hd0.le)) ?_
    unfold unifDensity; by_cases hx : x ∈ scaledBall (m + 1)
    · rw [Set.indicator_of_mem hx]; exact inv_nonneg.mpr hvol_ball_pos.le
    · rw [Set.indicator_of_notMem hx])
    (setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (hψ_nn _ (div_nonneg hs.le hd0.le)) (hfY_nn s hs))).mp hofReal

/-- 1D marginal density of `densRefYExp` (half-Gaussian `√(2/π) exp(-t^2 / 2)` on `Ioi 0`). -/
private lemma densRefY_density :
    let fY : ℝ → ℝ := fun t => 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
    (∀ t ∈ Ioi (0 : ℝ), 0 ≤ fY t) ∧
    IntegrableOn fY (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), fY t) = 1 ∧
    AntitoneOn fY (Ioi 0) ∧
    (∀ k : ℕ, IntegrableOn (fun t => t ^ k * fY t) (Ioi 0)) ∧
    (∀ d > (0 : ℝ), ∀ ψ : ℝ → ℝ,
      densRefYExp d ψ = ∫ t in Ioi (0 : ℝ), ψ (t / d) * fY t) := by
  set c := (Real.sqrt (2 * Real.pi))⁻¹ with hc_def
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  set fY : ℝ → ℝ := fun t => 2 * c * Real.exp (-(t ^ 2) / 2)
  have hfY_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fY t := fun t _ => mul_nonneg (by positivity) (Real.exp_pos _).le
  have hgauss_int : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) volume := by
    have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; congr 1; ring
  have hgauss_val : (∫ t : ℝ, Real.exp (-(t ^ 2) / 2)) = Real.sqrt (2 * Real.pi) := by
    have h := integral_gaussian (1 / 2 : ℝ)
    have heq : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = fun t => Real.exp (-(t ^ 2) / 2) := by
      funext t; congr 1; ring
    rw [heq] at h
    rw [h, div_div_eq_mul_div, div_one, mul_comm]
  have hfY_int : IntegrableOn fY (Ioi 0) := (hgauss_int.const_mul (2 * c)).integrableOn
  have heven_int : ∀ F : ℝ → ℝ, (∀ t, F (-t) = F t) →
      (∫ t : ℝ, F t) = ∫ t in Ioi (0 : ℝ), 2 * F t := fun F hFe => by
    by_cases hFi : Integrable F volume
    · have hsplit : (∫ t : ℝ, F t) = (∫ t in Iic (0 : ℝ), F t) + (∫ t in Ioi (0 : ℝ), F t) := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hFi.integrableOn hFi.integrableOn,
          Iic_union_Ioi, setIntegral_univ]
      have hneg : (∫ t in Iic (0 : ℝ), F t) = ∫ t in Ioi (0 : ℝ), F t := by
        rw [← neg_zero, ← integral_comp_neg_Ioi (c := (0 : ℝ))]
        simp only [neg_zero, hFe]
      rw [hsplit, hneg, ← two_mul, ← integral_const_mul]
    · have hni : ¬ IntegrableOn (fun t => 2 * F t) (Ioi 0) := by
        intro hi
        have hIoi : IntegrableOn F (Ioi 0) :=
          IntegrableOn.congr_fun (hi.const_mul (1 / 2 : ℝ)) (fun t _ => by ring) measurableSet_Ioi
        have hIio : IntegrableOn F (Iio 0) := by
          have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
          have hpre : (fun t : ℝ => -t) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext t; simp
          have h1 : IntegrableOn (F ∘ (fun t : ℝ => -t)) ((fun t : ℝ => -t) ⁻¹' Iio 0) volume := by
            rw [hpre]
            exact IntegrableOn.congr_fun hIoi (fun t _ => (hFe t).symm) measurableSet_Ioi
          exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp h1
        have hIic : IntegrableOn F (Iic 0) :=
          hIio.congr_set_ae Iio_ae_eq_Iic.symm
        have hall : IntegrableOn F univ := by
          rw [← Iic_union_Ioi]; exact hIic.union hIoi
        exact hFi (integrableOn_univ.mp hall)
      rw [integral_undef hFi, integral_undef hni]
  have hfY_mass : (∫ t in Ioi (0 : ℝ), fY t) = 1 := by
    have h := heven_int (fun t => c * Real.exp (-(t ^ 2) / 2)) (fun t => by simp)
    rw [integral_const_mul, hgauss_val, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'] at h
    rw [h]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [fY]; ring
  have hfY_anti : AntitoneOn fY (Ioi 0) := fun a ha b _ hab => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have : a ^ 2 ≤ b ^ 2 := by nlinarith [ha.le]
    linarith
  have hpow : ∀ k : ℕ, IntegrableOn (fun t => t ^ k * fY t) (Ioi 0) := fun k => by
    -- exp(-t^2 / 2) ≤ exp (1/2) * exp(-t) on [0, ∞) since (t - 1)^2 ≥ 0
    have hdom := (integrableOn_pow_mul_exp_neg zero_lt_one k).const_mul (2 * c * Real.exp (1 / 2))
    refine hdom.mono'
      (((continuous_pow k).mul (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_pow 2).neg.div_const 2)))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht.le k) (hfY_nn t ht))]
    have hexp : Real.exp (-(t ^ 2) / 2) ≤ Real.exp (1 / 2) * Real.exp (-1 * t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 1)])
    calc t ^ k * (2 * c * Real.exp (-(t ^ 2) / 2))
        ≤ t ^ k * (2 * c * (Real.exp (1 / 2) * Real.exp (-1 * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (pow_nonneg ht.le k)
      _ = 2 * c * Real.exp (1 / 2) * (t ^ k * Real.exp (-1 * t)) := by ring
  refine ⟨hfY_nn, hfY_int, hfY_mass, hfY_anti, hpow, fun d _ ψ => ?_⟩
  unfold densRefYExp
  rw [heven_int (fun t => ψ (|t| / d) * (c * Real.exp (-(t ^ 2) / 2))) (fun t => by simp)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [abs_of_pos ht]; simp only [fY]; ring

/-! ## Main Theorems: Lemma 2.1 (Body Case and Density Case) -/

theorem lem_2_1_scalar_body_proof {n : ℕ} (hn : 3 ≤ n)
    {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (u : UnitSphere n) {d M : ℝ}
    (hd0 : 0 < d) (hdM : d ≤ M)
    (hMA : bodyRefYExp n (by omega) 1 id / bodyRefDExp n id ≤ M)
    (hB4 : bodyRefYExp n (by omega) 1 (fun t => t ^ 4) / unifIntervalExp (fun t => t ^ 4) ≤ M * d ^ 3)
    (hq : (bodyRefYExp n (by omega) 1 id / bodyRefDExp n id) * d ^ ((1 / 4 : ℝ) - 1) ≤
      bodyRefYExp n (by omega) 1 (fun t => t ^ (1 / 4 : ℝ)) /
        bodyRefDExp n (fun t => t ^ (1 / 4 : ℝ)))
    (hda : aConst n < d)
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    d * bodyRefYExp n (by omega) d φ ≤
      M * ∫ x, φ |innerVec u.1 x| * unifDensity K x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  -- Step 0: Rotate K so u becomes e_0
  obtain ⟨K', hK', hrot⟩ := rotate_isotropic_body (Nat.succ_pos m) hK u
  rw [hrot φ]
  have hglc : IsIsotropicLogConcave (unifDensity K') := unifDensity_isIsotropicLogConcave hK'
  have hρ := margReal_props (m := m) hglc
  obtain ⟨hint_φ, hmarg_eq⟩ := integral_phi_eq_marg (m := m) hglc hφ
  change d * bodyRefYExp (m + 1) (Nat.succ_pos m) d φ ≤ M * ∫ y : Vec (m + 1), φ |y 0| * unifDensity K' y
  rw [hmarg_eq]
  -- Extract 1D density of bodyRefYExp
  obtain ⟨hR0_pos, hC_pos, hfY_nn, hfY_int, hfY_mass, hfY_anti, hY_eq⟩ := bodyRefY_density hm
  set R0 := Real.sqrt (((m + 1 : ℕ) : ℝ) + 2)
  set C := (∫ s in Ioo (0 : ℝ) R0, (1 - s ^ 2 / R0 ^ 2) ^ ((m : ℝ) / 2))⁻¹
  set fY : ℝ → ℝ := (Ioo (0 : ℝ) R0).indicator (fun s => C * (1 - s ^ 2 / R0 ^ 2) ^ ((m : ℝ) / 2))
  have hM_nn : 0 ≤ M := le_trans hd0.le hdM
  have hfY_pow : ∀ k : ℕ, IntegrableOn (fun s => s ^ k * fY s) (Ioi 0) := fun k => by
    have heq : (fun s => s ^ k * fY s) =
        (Ioo 0 R0).indicator (fun s => s ^ k * (C * (1 - s ^ 2 / R0 ^ 2) ^ ((m : ℝ) / 2))) := by
      funext s; by_cases hs : s ∈ Ioo 0 R0 <;> simp [fY, hs]
    rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    have hc : ContinuousOn (fun s => s ^ k * (C * (1 - s ^ 2 / R0 ^ 2) ^ ((m : ℝ) / 2))) (Icc 0 R0) :=
      ((continuous_pow k).mul (continuous_const.mul
        ((continuous_const.sub ((continuous_pow 2).div_const (R0 ^ 2))).rpow_const
          (fun _ => Or.inr (by positivity : 0 ≤ (m : ℝ) / 2))))).continuousOn
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [hY_eq d hd0 φ hφ.1 hφ.2.1]
  rcases hφ.2.2.2.2 with hI | hII
  · -- Case (i): d E[φ(Y/d)] ≤ M E[φ(D)] ≤ M E[φ(L)]
    have hstep3 := bodyRefDExp_le_marg_of_condI hm hK' hφ hI hint_φ
    obtain ⟨hH_pos, hfD_nn, hfD_int, _, _, _, hfD_pow⟩ := bodyRefD_props hm
    set H := HConst (m + 1)
    set fD : ℝ → ℝ := (Ioo 0 H).indicator (fun t => ((m + 1 : ℝ) / H) * (1 - t / H) ^ m)
    have hD_eq : ∀ ψ : ℝ → ℝ, bodyRefDExp (m + 1) ψ = ∫ t in Ioi (0 : ℝ), ψ t * fD t := fun ψ => by
      unfold bodyRefDExp
      have heq : (fun t => ψ t * fD t) =
          (Ioo 0 H).indicator (fun t => ψ t * (((m + 1 : ℕ) : ℝ) / H * (1 - t / H) ^ (m + 1 - 1))) := by
        funext t; by_cases ht : t ∈ Ioo 0 H
        · simp [fD, ht, Nat.cast_add, Nat.cast_one]
        · simp [fD, ht]
      rw [heq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hY1_eq : bodyRefYExp (m + 1) (Nat.succ_pos m) 1 id = ∫ s in Ioi (0 : ℝ), s * fY s := by
      rw [hY_eq 1 zero_lt_one id continuousOn_id (fun _ ht => ht)]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp
    have hYq_eq : bodyRefYExp (m + 1) (Nat.succ_pos m) 1 (fun t => t ^ (1 / 4 : ℝ)) =
        ∫ s in Ioi (0 : ℝ), s ^ (1 / 4 : ℝ) * fY s := by
      rw [hY_eq 1 zero_lt_one (fun t => t ^ (1 / 4 : ℝ))
        (continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn
        (fun t ht => Real.rpow_nonneg ht _)]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp
    have hD1_eq : bodyRefDExp (m + 1) id = ∫ t in Ioi (0 : ℝ), t * fD t := hD_eq id
    have hDq_eq : bodyRefDExp (m + 1) (fun t => t ^ (1 / 4 : ℝ)) =
        ∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t := hD_eq (fun t => t ^ (1 / 4 : ℝ))
    have hfY_int1 : IntegrableOn (fun s => s * fY s) (Ioi 0) := by simpa using hfY_pow 1
    have hfD_int1 : IntegrableOn (fun t => t * fD t) (Ioi 0) := by simpa using hfD_pow 1
    have hfY_intq : IntegrableOn (fun s => s ^ (1 / 4 : ℝ) * fY s) (Ioi 0) := by
      refine (hfY_int.add hfY_int1).mono'
        ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable.mul
          hfY_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (hfY_nn s hs))]
      have h1 : s ^ (1 / 4 : ℝ) ≤ 1 + s := by
        rcases le_total s 1 with hle | hge
        · have hs0 : 0 < s := hs
          linarith [Real.rpow_le_one hs0.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        · have : s ^ (1 / 4 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
          rw [Real.rpow_one] at this; linarith
      simp only [Pi.add_apply]; nlinarith [hfY_nn s hs]
    have hfD_intq : IntegrableOn (fun t => t ^ (1 / 4 : ℝ) * fD t) (Ioi 0) := by
      refine (hfD_int.add hfD_int1).mono'
        ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable.mul
          hfD_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (hfD_nn t ht))]
      have h1 : t ^ (1 / 4 : ℝ) ≤ 1 + t := by
        rcases le_total t 1 with hle | hge
        · have ht0 : 0 < t := ht
          linarith [Real.rpow_le_one ht0.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        · have : t ^ (1 / 4 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
          rw [Real.rpow_one] at this; linarith
      simp only [Pi.add_apply]; nlinarith [hfD_nn t ht]
    have hEY_pos : 0 < ∫ s in Ioi (0 : ℝ), s * fY s := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => mul_nonneg hs.le (hfY_nn s hs)) hfY_int1]
      have hsub : Ioo 0 R0 ⊆ Function.support (fun s => s * fY s) ∩ Ioi 0 := fun s hs => by
        refine ⟨?_, hs.1⟩
        rw [Function.mem_support]; dsimp only [fY]; rw [Set.indicator_of_mem hs]
        have h1 : 0 < 1 - s ^ 2 / R0 ^ 2 := by
          rw [sub_pos, div_lt_one (sq_pos_of_pos hR0_pos)]; nlinarith [hs.1, hs.2]
        exact (mul_pos hs.1 (mul_pos hC_pos (Real.rpow_pos_of_pos h1 _))).ne'
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hR0_pos)
        (measure_mono hsub)
    have hED_pos : 0 < ∫ t in Ioi (0 : ℝ), t * fD t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg ht.le (hfD_nn t ht)) hfD_int1]
      have hsub : Ioo 0 H ⊆ Function.support (fun t => t * fD t) ∩ Ioi 0 := fun t ht => by
        refine ⟨?_, ht.1⟩
        rw [Function.mem_support]; dsimp only [fD]; rw [Set.indicator_of_mem ht]
        have h1 : 0 < 1 - t / H := sub_pos.mpr ((div_lt_one hH_pos).mpr ht.2)
        exact (mul_pos ht.1 (mul_pos (div_pos (by positivity) hH_pos) (pow_pos h1 m))).ne'
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hH_pos)
        (measure_mono hsub)
    have hEDq_pos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg (Real.rpow_nonneg ht.le _) (hfD_nn t ht)) hfD_intq]
      have hsub : Ioo 0 H ⊆ Function.support (fun t => t ^ (1 / 4 : ℝ) * fD t) ∩ Ioi 0 := fun t ht => by
        refine ⟨?_, ht.1⟩
        rw [Function.mem_support]; dsimp only [fD]; rw [Set.indicator_of_mem ht]
        have h1 : 0 < 1 - t / H := sub_pos.mpr ((div_lt_one hH_pos).mpr ht.2)
        exact (mul_pos (Real.rpow_pos_of_pos ht.1 _)
          (mul_pos (div_pos (by positivity) hH_pos) (pow_pos h1 m))).ne'
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hH_pos)
        (measure_mono hsub)
    -- Sign pattern of p₁ - p₂ via quadratic_sign_pattern (using R = R0 / d < H from hda)
    have hsign : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
        (∀ t ∈ Ioo 0 t₁, (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t) ≤
          (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t) ∧
        (∀ t ∈ Ioo t₁ t₂, (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t ≤
          (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t)) ∧
        (∀ t ∈ Ioi t₂, (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t) ≤
          (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t) := by
      set R := R0 / d
      have hR_pos : 0 < R := div_pos hR0_pos hd0
      have hR_lt_H : R < H := by
        -- aConst (m + 1) = √(2 / (m + 2)) < d ↔ R0 / d < HConst (m + 1)
        have hda_sq : 2 / (((m + 1 : ℕ) : ℝ) + 1) < d ^ 2 := by
          have := pow_lt_pow_left₀ hda (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [aConst, Real.sq_sqrt (by positivity)] at this
        have hR0_sq : R0 ^ 2 = ((m + 1 : ℕ) : ℝ) + 2 := Real.sq_sqrt (by positivity)
        have hH_sq : H ^ 2 = (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) / 2 :=
          Real.sq_sqrt (by positivity)
        have hsq : R ^ 2 < H ^ 2 := by
          simp only [R, div_pow, hR0_sq, hH_sq]
          rw [div_lt_iff₀ (sq_pos_of_pos hd0)]
          have h1 : 2 < d ^ 2 * (((m + 1 : ℕ) : ℝ) + 1) := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1)).mp hda_sq
            linarith
          nlinarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 2 by positivity]
        nlinarith [sq_nonneg (H - R)]
      set EY := ∫ s in Ioi (0 : ℝ), s * fY s
      set ED := ∫ s in Ioi (0 : ℝ), s * fD s
      set c0 := (d ^ 2 / EY * C) / (1 / ED * (((m + 1 : ℝ)) / H))
      have hc0_pos : 0 < c0 := by positivity
      set c1 := c0 ^ (-(2 / (m : ℝ)))
      have hc1_pos : 0 < c1 := Real.rpow_pos_of_pos hc0_pos _
      -- On (0, R): p₁ t ≤ p₂ t ↔ 1 - t^2 / R^2 ≤ c1 * (1 - t / H)^2
      --   ↔ (1 / R^2 + c1 / H^2) * t^2 + (-2 * c1 / H) * t + (c1 - 1) ≥ 0
      set qa := 1 / R ^ 2 + c1 / H ^ 2
      set qb := -(2 * c1 / H)
      set qc := c1 - 1
      have hqa_pos : 0 < qa := by positivity
      obtain ⟨r₁, r₂, hr₁0, hr₁₂, hq1, hq2, hq3⟩ := quadratic_sign_pattern (a := qa) (b := qb) (c := qc) hqa_pos
      have hQ_eq : ∀ t : ℝ, qa * t ^ 2 + qb * t + qc = c1 * (1 - t / H) ^ 2 - (1 - t ^ 2 / R ^ 2) := fun t => by
        simp only [qa, qb, qc]; ring
      have hiff_le : ∀ t ∈ Ioo 0 R,
          ((d ^ 2 / EY) * t * fY (d * t) ≤ (1 / ED) * t * fD t ↔ 0 ≤ qa * t ^ 2 + qb * t + qc) := by
        intro t ht
        have hdt : d * t ∈ Ioo 0 R0 := ⟨mul_pos hd0 ht.1, by
          have := (lt_div_iff₀ hd0).mp ht.2; linarith⟩
        have htH : t ∈ Ioo 0 H := ⟨ht.1, lt_trans ht.2 hR_lt_H⟩
        dsimp only [fY, fD]
        rw [Set.indicator_of_mem hdt, Set.indicator_of_mem htH, hQ_eq t]
        have h1mR : 0 < 1 - t ^ 2 / R ^ 2 := by
          rw [sub_pos, div_lt_one (sq_pos_of_pos hR_pos)]; nlinarith [ht.1, ht.2]
        have h1mH : 0 < 1 - t / H := sub_pos.mpr ((div_lt_one hH_pos).mpr htH.2)
        have hdt_sq : (d * t) ^ 2 / R0 ^ 2 = t ^ 2 / R ^ 2 := by
          simp only [R]; field_simp [hd0.ne', hR0_pos.ne']
        rw [hdt_sq]
        have hpow_m : (1 - t / H) ^ m = ((1 - t / H) ^ 2) ^ ((m : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h1mH.le]
          congr 1; ring
        have hc1_pow : c1 ^ ((m : ℝ) / 2) = c0⁻¹ := by
          simp only [c1, ← Real.rpow_mul hc0_pos.le]
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          have : -(2 / (m : ℝ)) * ((m : ℝ) / 2) = -1 := by field_simp [hm_ne]
          rw [this, Real.rpow_neg_one]
        have hK_pos : 0 < 1 / ED * ((m + 1 : ℝ) / H) := by positivity
        have hrew : (d ^ 2 / EY) * t * (C * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)) ≤
            (1 / ED) * t * (((m + 1 : ℝ) / H) * (1 - t / H) ^ m) ↔
            c0 * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2) ≤ (1 - t / H) ^ m := by
          have hl : (d ^ 2 / EY) * t * (C * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)) =
              t * (1 / ED * ((m + 1 : ℝ) / H)) * (c0 * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)) := by
            simp only [c0]; field_simp [hEY_pos.ne', hED_pos.ne', hH_pos.ne']
          have hr : (1 / ED) * t * (((m + 1 : ℝ) / H) * (1 - t / H) ^ m) =
              t * (1 / ED * ((m + 1 : ℝ) / H)) * (1 - t / H) ^ m := by ring
          rw [hl, hr, mul_le_mul_iff_right₀ (mul_pos ht.1 hK_pos)]
        rw [hrew, hpow_m]
        constructor
        · intro h
          have h1 : (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2) ≤ (c1 * (1 - t / H) ^ 2) ^ ((m : ℝ) / 2) := by
            rw [Real.mul_rpow hc1_pos.le (sq_nonneg _), hc1_pow]
            calc (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)
                = c0⁻¹ * (c0 * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)) := by field_simp [hc0_pos.ne']
              _ ≤ c0⁻¹ * ((1 - t / H) ^ 2) ^ ((m : ℝ) / 2) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc0_pos).le
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h1mR.le _) h1 (by positivity : 0 ≤ 2 / (m : ℝ))
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          rw [← Real.rpow_mul h1mR.le, ← Real.rpow_mul (mul_nonneg hc1_pos.le (sq_nonneg _)),
            show (m : ℝ) / 2 * (2 / (m : ℝ)) = 1 by field_simp [hm_ne], Real.rpow_one, Real.rpow_one] at h2
          linarith
        · intro h
          have h1 : 1 - t ^ 2 / R ^ 2 ≤ c1 * (1 - t / H) ^ 2 := by linarith
          have h2 := Real.rpow_le_rpow h1mR.le h1 (by positivity : 0 ≤ (m : ℝ) / 2)
          rw [Real.mul_rpow hc1_pos.le (sq_nonneg _), hc1_pow] at h2
          have h3 := mul_le_mul_of_nonneg_left h2 hc0_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hc0_pos.ne', one_mul] at h3
          exact h3
      have hiff_ge : ∀ t ∈ Ioo 0 R,
          ((1 / ED) * t * fD t ≤ (d ^ 2 / EY) * t * fY (d * t) ↔ qa * t ^ 2 + qb * t + qc ≤ 0) := by
        intro t ht
        have hdt : d * t ∈ Ioo 0 R0 := ⟨mul_pos hd0 ht.1, by
          have := (lt_div_iff₀ hd0).mp ht.2; linarith⟩
        have htH : t ∈ Ioo 0 H := ⟨ht.1, lt_trans ht.2 hR_lt_H⟩
        dsimp only [fY, fD]
        rw [Set.indicator_of_mem hdt, Set.indicator_of_mem htH, hQ_eq t]
        have h1mR : 0 < 1 - t ^ 2 / R ^ 2 := by
          rw [sub_pos, div_lt_one (sq_pos_of_pos hR_pos)]; nlinarith [ht.1, ht.2]
        have h1mH : 0 < 1 - t / H := sub_pos.mpr ((div_lt_one hH_pos).mpr htH.2)
        have hdt_sq : (d * t) ^ 2 / R0 ^ 2 = t ^ 2 / R ^ 2 := by
          simp only [R]; field_simp [hd0.ne', hR0_pos.ne']
        rw [hdt_sq]
        have hpow_m : (1 - t / H) ^ m = ((1 - t / H) ^ 2) ^ ((m : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h1mH.le]
          congr 1; ring
        have hc1_pow : c1 ^ ((m : ℝ) / 2) = c0⁻¹ := by
          simp only [c1, ← Real.rpow_mul hc0_pos.le]
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          have : -(2 / (m : ℝ)) * ((m : ℝ) / 2) = -1 := by field_simp [hm_ne]
          rw [this, Real.rpow_neg_one]
        have hK_pos : 0 < 1 / ED * ((m + 1 : ℝ) / H) := by positivity
        have hrew : (1 / ED) * t * (((m + 1 : ℝ) / H) * (1 - t / H) ^ m) ≤
            (d ^ 2 / EY) * t * (C * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)) ↔
            (1 - t / H) ^ m ≤ c0 * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2) := by
          have hl : (d ^ 2 / EY) * t * (C * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)) =
              t * (1 / ED * ((m + 1 : ℝ) / H)) * (c0 * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)) := by
            simp only [c0]; field_simp [hEY_pos.ne', hED_pos.ne', hH_pos.ne']
          have hr : (1 / ED) * t * (((m + 1 : ℝ) / H) * (1 - t / H) ^ m) =
              t * (1 / ED * ((m + 1 : ℝ) / H)) * (1 - t / H) ^ m := by ring
          rw [hl, hr, mul_le_mul_iff_right₀ (mul_pos ht.1 hK_pos)]
        rw [hrew, hpow_m]
        constructor
        · intro h
          have h1 : (c1 * (1 - t / H) ^ 2) ^ ((m : ℝ) / 2) ≤ (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2) := by
            rw [Real.mul_rpow hc1_pos.le (sq_nonneg _), hc1_pow]
            calc c0⁻¹ * ((1 - t / H) ^ 2) ^ ((m : ℝ) / 2)
                ≤ c0⁻¹ * (c0 * (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc0_pos).le
              _ = (1 - t ^ 2 / R ^ 2) ^ ((m : ℝ) / 2) := by field_simp [hc0_pos.ne']
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hc1_pos.le (sq_nonneg _)) _) h1
            (by positivity : 0 ≤ 2 / (m : ℝ))
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          rw [← Real.rpow_mul h1mR.le, ← Real.rpow_mul (mul_nonneg hc1_pos.le (sq_nonneg _)),
            show (m : ℝ) / 2 * (2 / (m : ℝ)) = 1 by field_simp [hm_ne], Real.rpow_one, Real.rpow_one] at h2
          linarith
        · intro h
          have h1 : c1 * (1 - t / H) ^ 2 ≤ 1 - t ^ 2 / R ^ 2 := by linarith
          have h2 := Real.rpow_le_rpow (mul_nonneg hc1_pos.le (sq_nonneg _)) h1 (by positivity : 0 ≤ (m : ℝ) / 2)
          rw [Real.mul_rpow hc1_pos.le (sq_nonneg _), hc1_pow] at h2
          have h3 := mul_le_mul_of_nonneg_left h2 hc0_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hc0_pos.ne', one_mul] at h3
          exact h3
      refine ⟨min r₁ R, min r₂ R, le_min hr₁0 hR_pos.le, min_le_min_right R hr₁₂,
        fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
      · have htR : t < R := lt_of_lt_of_le ht.2 (min_le_right _ _)
        have htr₁ : t < r₁ := lt_of_lt_of_le ht.2 (min_le_left _ _)
        exact (hiff_le t ⟨ht.1, htR⟩).mpr (hq1 t ⟨ht.1, htr₁⟩)
      · have htR : t < R := lt_of_lt_of_le ht.2 (min_le_right _ _)
        have htr₁ : r₁ < t := by
          by_contra hle; push Not at hle
          rcases le_total r₁ R with h | h
          · rw [min_eq_left h] at ht; linarith [ht.1]
          · rw [min_eq_right h] at ht; linarith [ht.1]
        have htr₂ : t < r₂ := lt_of_lt_of_le ht.2 (min_le_left _ _)
        exact (hiff_ge t ⟨lt_of_le_of_lt (le_min hr₁0 hR_pos.le) ht.1, htR⟩).mpr (hq2 t ⟨htr₁, htr₂⟩)
      · rcases lt_or_ge t R with htR | htR
        · have htr₂ : r₂ < t := by
            by_contra hle; push Not at hle
            rcases le_total r₂ R with h | h
            · rw [min_eq_left h] at ht; linarith [ht.out]
            · rw [min_eq_right h] at ht; linarith [ht.out]
          exact (hiff_le t ⟨lt_of_le_of_lt (le_min (le_trans hr₁0 hr₁₂) hR_pos.le) ht, htR⟩).mpr (hq3 t htr₂)
        · have hnot : d * t ∉ Ioo 0 R0 := fun h => by
            have : t < R := by simp only [R]; rw [lt_div_iff₀ hd0]; linarith [h.2]
            linarith
          dsimp only [fY]; rw [Set.indicator_of_notMem hnot, mul_zero]
          have ht0 : 0 < t := lt_of_lt_of_le hR_pos htR
          exact mul_nonneg (mul_nonneg (by positivity) ht0.le) (hfD_nn t ht0)
    rw [hY1_eq, hD1_eq] at hMA hq
    rw [hYq_eq, hDq_eq] at hq
    have hstep5 := refY_le_refD_of_sign_pattern hfY_nn hfD_nn hfY_int1 hfD_int1 (hfY_pow 4) (hfD_pow 4)
      hfY_intq hfD_intq hEY_pos hED_pos hEDq_pos hd0 hMA hq hsign hφ hI
    rw [← hD_eq φ] at hstep5
    exact hstep5.trans (mul_le_mul_of_nonneg_left hstep3 hM_nn)
  · -- Case (ii): d E[φ(Y/d)] ≤ M E[φ(I)] ≤ M E[φ(L)]
    have hstep2 := unifIntervalExp_le_marg_of_condII hρ hφ hII hint_φ
    have hY4_eq : bodyRefYExp (m + 1) (Nat.succ_pos m) 1 (fun t => t ^ 4) =
        ∫ s in Ioi (0 : ℝ), s ^ 4 * fY s := by
      rw [hY_eq 1 zero_lt_one (fun t => t ^ 4) (continuous_pow 4).continuousOn (fun t ht => pow_nonneg ht 4)]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp
    rw [hY4_eq] at hB4
    have hstep4 := refY_le_unifInterval_of_antitone hfY_nn hfY_int hfY_mass hfY_anti (hfY_pow 4)
      hd0 hdM hB4 hφ hII
    exact hstep4.trans (mul_le_mul_of_nonneg_left hstep2 hM_nn)

theorem lem_2_1_scalar_density_proof {n : ℕ} (hn : 1 ≤ n)
    {g : Vec n → ℝ} (hg : IsIsotropicLogConcave g)
    (u : UnitSphere n) {d M : ℝ}
    (hd0 : 0 < d) (hdM : d ≤ M)
    (hMA : densRefYExp 1 id / densRefDExp id ≤ M)
    (hB4 : densRefYExp 1 (fun t => t ^ 4) / unifIntervalExp (fun t => t ^ 4) ≤ M * d ^ 3)
    (hq : (densRefYExp 1 id / densRefDExp id) * d ^ ((1 / 4 : ℝ) - 1) ≤
      densRefYExp 1 (fun t => t ^ (1 / 4 : ℝ)) /
        densRefDExp (fun t => t ^ (1 / 4 : ℝ)))
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    d * densRefYExp d φ ≤ M * ∫ x, φ |innerVec u.1 x| * g x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- Step 0: Rotate g so u becomes e_0
  obtain ⟨O, _, _, hg', hrot⟩ := rotate_isotropic_logConcave (Nat.succ_pos m) hg u
  rw [hrot φ]
  have hρ := margReal_props (m := m) hg'
  obtain ⟨hint_φ, hmarg_eq⟩ := integral_phi_eq_marg (m := m) hg' hφ
  change d * densRefYExp d φ ≤ M * ∫ y : Vec (m + 1), φ |y 0| * Entropy.Affine.transform O 0 g y
  rw [hmarg_eq]
  -- Extract 1D density of densRefYExp
  obtain ⟨hfY_nn, hfY_int, hfY_mass, hfY_anti, hfY_pow, hY_eq⟩ := densRefY_density
  set fY : ℝ → ℝ := fun t => 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
  have hM_nn : 0 ≤ M := le_trans hd0.le hdM
  rw [hY_eq d hd0 φ]
  rcases hφ.2.2.2.2 with hI | hII
  · -- Case (i): d E[φ(Y/d)] ≤ M E[φ(D)] ≤ M E[φ(L)]
    have hstep3 := densRefDExp_le_marg_of_condI hρ hφ hI hint_φ
    obtain ⟨hfD_nn, hfD_int, _, _, _, hfD_pow⟩ := densRefD_props
    set fD : ℝ → ℝ := fun t => Real.sqrt 2 * Real.exp (-(Real.sqrt 2) * t)
    have hY1_eq : densRefYExp 1 id = ∫ s in Ioi (0 : ℝ), s * fY s := by
      rw [hY_eq 1 zero_lt_one id]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp
    have hYq_eq : densRefYExp 1 (fun t => t ^ (1 / 4 : ℝ)) =
        ∫ s in Ioi (0 : ℝ), s ^ (1 / 4 : ℝ) * fY s := by
      rw [hY_eq 1 zero_lt_one (fun t => t ^ (1 / 4 : ℝ))]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp
    have hfY_int1 : IntegrableOn (fun s => s * fY s) (Ioi 0) := by simpa using hfY_pow 1
    have hfD_int1 : IntegrableOn (fun t => t * fD t) (Ioi 0) := by simpa using hfD_pow 1
    have hfY_intq : IntegrableOn (fun s => s ^ (1 / 4 : ℝ) * fY s) (Ioi 0) := by
      refine (hfY_int.add hfY_int1).mono'
        ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable.mul
          hfY_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (hfY_nn s hs))]
      have h1 : s ^ (1 / 4 : ℝ) ≤ 1 + s := by
        rcases le_total s 1 with hle | hge
        · have hs0 : 0 < s := hs
          linarith [Real.rpow_le_one hs0.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        · have : s ^ (1 / 4 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
          rw [Real.rpow_one] at this; linarith
      simp only [Pi.add_apply]; nlinarith [hfY_nn s hs]
    have hfD_intq : IntegrableOn (fun t => t ^ (1 / 4 : ℝ) * fD t) (Ioi 0) := by
      refine (hfD_int.add hfD_int1).mono'
        ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable.mul
          hfD_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (hfD_nn t ht))]
      have h1 : t ^ (1 / 4 : ℝ) ≤ 1 + t := by
        rcases le_total t 1 with hle | hge
        · have ht0 : 0 < t := ht
          linarith [Real.rpow_le_one ht0.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        · have : t ^ (1 / 4 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
          rw [Real.rpow_one] at this; linarith
      simp only [Pi.add_apply]; nlinarith [hfD_nn t ht]
    have hEY_pos : 0 < ∫ s in Ioi (0 : ℝ), s * fY s := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => mul_nonneg hs.le (hfY_nn s hs)) hfY_int1]
      have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun s => s * fY s) ∩ Ioi 0 := fun s hs =>
        ⟨(mul_pos hs.1 (mul_pos (by positivity) (Real.exp_pos _))).ne', hs.1⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr zero_lt_one)
        (measure_mono hsub)
    have hED_pos : 0 < ∫ t in Ioi (0 : ℝ), t * fD t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg ht.le (hfD_nn t ht)) hfD_int1]
      have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun t => t * fD t) ∩ Ioi 0 := fun t ht =>
        ⟨(mul_pos ht.1 (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos _))).ne', ht.1⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr zero_lt_one)
        (measure_mono hsub)
    have hEDq_pos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * fD t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg (Real.rpow_nonneg ht.le _) (hfD_nn t ht)) hfD_intq]
      have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun t => t ^ (1 / 4 : ℝ) * fD t) ∩ Ioi 0 := fun t ht =>
        ⟨(mul_pos (Real.rpow_pos_of_pos ht.1 _)
          (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos _))).ne', ht.1⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr zero_lt_one)
        (measure_mono hsub)
    -- Sign pattern of p₁ - p₂ via quadratic_sign_pattern
    have hsign : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧
        (∀ t ∈ Ioo 0 t₁, (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t) ≤
          (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t) ∧
        (∀ t ∈ Ioo t₁ t₂, (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t ≤
          (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t)) ∧
        (∀ t ∈ Ioi t₂, (d ^ 2 / (∫ s in Ioi (0 : ℝ), s * fY s)) * t * fY (d * t) ≤
          (1 / (∫ s in Ioi (0 : ℝ), s * fD s)) * t * fD t) := by
      set EY := ∫ s in Ioi (0 : ℝ), s * fY s
      set ED := ∫ s in Ioi (0 : ℝ), s * fD s
      set c0 := (d ^ 2 / EY * (2 * (Real.sqrt (2 * Real.pi))⁻¹)) / (1 / ED * Real.sqrt 2)
      have hc0_pos : 0 < c0 := by positivity
      -- p₁ t ≤ p₂ t ↔ c0 * exp (-(d*t)^2/2) ≤ exp (-√2 * t)
      --   ↔ (d^2 / 2) * t^2 - √2 * t - log c0 ≥ 0
      obtain ⟨t₁, t₂, ht₁0, ht₁₂, hq1, hq2, hq3⟩ :=
        quadratic_sign_pattern (a := d ^ 2 / 2) (b := -(Real.sqrt 2)) (c := -Real.log c0) (by positivity)
      have hiff_le : ∀ t > (0 : ℝ),
          ((d ^ 2 / EY) * t * fY (d * t) ≤ (1 / ED) * t * fD t ↔
            0 ≤ (d ^ 2 / 2) * t ^ 2 + -(Real.sqrt 2) * t + -Real.log c0) := fun t ht => by
        have hK_pos : 0 < t * (1 / ED * Real.sqrt 2) := by positivity
        have hl : (d ^ 2 / EY) * t * fY (d * t) =
            t * (1 / ED * Real.sqrt 2) * (c0 * Real.exp (-((d * t) ^ 2) / 2)) := by
          simp only [fY, c0]; field_simp [hEY_pos.ne', hED_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        have hr : (1 / ED) * t * fD t =
            t * (1 / ED * Real.sqrt 2) * Real.exp (-(Real.sqrt 2) * t) := by
          simp only [fD]; ring
        have hlog : c0 * Real.exp (-((d * t) ^ 2) / 2) = Real.exp (Real.log c0 + -((d * t) ^ 2) / 2) := by
          rw [Real.exp_add, Real.exp_log hc0_pos]
        rw [hl, hr, mul_le_mul_iff_right₀ hK_pos, hlog, Real.exp_le_exp]
        constructor <;> intro h <;> linarith
      have hiff_ge : ∀ t > (0 : ℝ),
          ((1 / ED) * t * fD t ≤ (d ^ 2 / EY) * t * fY (d * t) ↔
            (d ^ 2 / 2) * t ^ 2 + -(Real.sqrt 2) * t + -Real.log c0 ≤ 0) := fun t ht => by
        have hK_pos : 0 < t * (1 / ED * Real.sqrt 2) := by positivity
        have hl : (d ^ 2 / EY) * t * fY (d * t) =
            t * (1 / ED * Real.sqrt 2) * (c0 * Real.exp (-((d * t) ^ 2) / 2)) := by
          simp only [fY, c0]; field_simp [hEY_pos.ne', hED_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        have hr : (1 / ED) * t * fD t =
            t * (1 / ED * Real.sqrt 2) * Real.exp (-(Real.sqrt 2) * t) := by
          simp only [fD]; ring
        have hlog : c0 * Real.exp (-((d * t) ^ 2) / 2) = Real.exp (Real.log c0 + -((d * t) ^ 2) / 2) := by
          rw [Real.exp_add, Real.exp_log hc0_pos]
        rw [hl, hr, mul_le_mul_iff_right₀ hK_pos, hlog, Real.exp_le_exp]
        constructor <;> intro h <;> linarith
      exact ⟨t₁, t₂, ht₁0, ht₁₂,
        fun t ht => (hiff_le t ht.1).mpr (hq1 t ht),
        fun t ht => (hiff_ge t (lt_of_le_of_lt ht₁0 ht.1)).mpr (hq2 t ht),
        fun t ht => (hiff_le t (lt_of_le_of_lt (le_trans ht₁0 ht₁₂) ht)).mpr (hq3 t ht)⟩
    rw [hY1_eq] at hMA hq
    rw [hYq_eq] at hq
    have hstep5 := refY_le_refD_of_sign_pattern hfY_nn hfD_nn hfY_int1 hfD_int1 (hfY_pow 4) (hfD_pow 4)
      hfY_intq hfD_intq hEY_pos hED_pos hEDq_pos hd0 hMA hq hsign hφ hI
    exact hstep5.trans (mul_le_mul_of_nonneg_left hstep3 hM_nn)
  · -- Case (ii): d E[φ(Y/d)] ≤ M E[φ(I)] ≤ M E[φ(L)]
    have hstep2 := unifIntervalExp_le_marg_of_condII hρ hφ hII hint_φ
    have hY4_eq : densRefYExp 1 (fun t => t ^ 4) = ∫ s in Ioi (0 : ℝ), s ^ 4 * fY s := by
      rw [hY_eq 1 zero_lt_one (fun t => t ^ 4)]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp
    rw [hY4_eq] at hB4
    have hstep4 := refY_le_unifInterval_of_antitone hfY_nn hfY_int hfY_mass hfY_anti (hfY_pow 4)
      hd0 hdM hB4 hφ hII
    exact hstep4.trans (mul_le_mul_of_nonneg_left hstep2 hM_nn)

end PowersSlicing.Proofs.Scalar
