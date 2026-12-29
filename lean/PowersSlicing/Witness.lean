-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PowersSlicing

/-! # Concrete Non-Vacuous Witnesses for `Defs.lean`

Verifies:
1. Every power function `t ↦ t^p` (`1 ≤ p ≤ 4`) satisfies `AdmissibleFn`.
2. For every `n`, the discrete standard-basis measure `ρ_std = ∑ i, δ_{(e_i, t ↦ t^2)}` on
   `PairSpace n` satisfies `AdmissibleMeasure n ρ_std`.
3. `potential ρ_std z = ∑ i, (z i)^2`, and `sublevelBody ρ_std = {z | ∑ i, (z i)^2 ≤ 1}`
   satisfies `SymConvexBody`.
4. For every `n`, the unit cube `[-1, 1]^n` satisfies `CenteredZonoid`.
5. For every `n` and `1 ≤ p`, the coordinate basis on `Fin n` with counting measure satisfies
   the `L_p`-subspace hypotheses of `cor_1_1_lp_subspace`.
-/

/-- The power function `t ↦ t^p` satisfies condition (i) for `1 ≤ p ≤ 2`. -/
theorem rpow_admissibleCondI {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    AdmissibleCondI (fun t => t ^ p) := by
  constructor
  · have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (p / 2)) :=
      Real.concaveOn_rpow (by linarith) (by linarith)
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := hconc.2 hx hy ha hb hab
    have hsm : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    simp only [smul_eq_mul] at h1 ⊢
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, Real.sqrt_eq_rpow, ← Real.rpow_mul hy,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hsm]
    have hmul : (1 / 2 : ℝ) * p = p / 2 := by ring
    simpa only [hmul] using h1
  · let α : ℝ := 4 * (p - 1) / 3
    have hα : 0 ≤ α := by dsimp [α]; linarith
    refine ⟨fun x => (-x) ^ (-α), ?_, ?_, ?_⟩
    · have hconv_pos : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun y : ℝ => y ^ (-α)) := by
        rcases hα.eq_or_lt with h0 | hpos
        · simp only [← h0, neg_zero, Real.rpow_zero]
          exact convexOn_const 1 (convex_Ioi 0)
        · refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
          · intro y hy
            exact (Real.continuousAt_rpow_const y (-α) (Or.inl (ne_of_gt hy))).continuousWithinAt
          · intro y hy
            rw [isOpen_Ioi.interior_eq] at hy
            exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [isOpen_Ioi.interior_eq] at hy
            have hd : ∀ z ∈ Set.Ioi (0 : ℝ), deriv (fun u : ℝ => u ^ (-α)) z = (-α) * z ^ (-α - 1) :=
              fun z hz => (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz))).deriv
            have hev : (fun z => deriv (fun u : ℝ => u ^ (-α)) z) =ᶠ[𝓝 y]
                (fun z => (-α) * z ^ (-α - 1)) :=
              Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) hd
            exact (((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).differentiableAt.const_mul (-α)).congr_of_eventuallyEq
              hev).differentiableWithinAt
          · intro y hy
            rw [isOpen_Ioi.interior_eq] at hy
            have hd : ∀ z ∈ Set.Ioi (0 : ℝ), deriv (fun u : ℝ => u ^ (-α)) z = (-α) * z ^ (-α - 1) :=
              fun z hz => (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz))).deriv
            have hd2 : deriv (deriv (fun u : ℝ => u ^ (-α))) y =
                (-α) * ((-α - 1) * y ^ (-α - 1 - 1)) := by
              rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) hd)]
              exact ((Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl (ne_of_gt hy))).const_mul (-α)).deriv
            simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
            rw [hd2]
            have h1 : 0 ≤ (-α) * (-α - 1) := by nlinarith
            have h2 : 0 ≤ y ^ (-α - 1 - 1) := Real.rpow_nonneg (le_of_lt hy) _
            nlinarith
      refine ⟨convex_Iio 0, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hx
      have hy' : -y ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hy
      have h := hconv_pos.2 hx' hy' ha hb hab
      simp only [smul_eq_mul] at h ⊢
      have heq : -(a * x + b * y) = a * (-x) + b * (-y) := by ring
      rw [heq]
      exact h
    · intro x hx y hy hxy
      dsimp only
      have hx' : 0 < -x := neg_pos.mpr hx
      have hy' : 0 < -y := neg_pos.mpr hy
      have hle : -y ≤ -x := neg_le_neg hxy
      rw [Real.rpow_neg hx'.le, Real.rpow_neg hy'.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy' α) (Real.rpow_le_rpow hy'.le hle hα)
    · intro t ht
      dsimp only
      rw [neg_neg, ← Real.rpow_mul ht.le]
      have hexp : (-(3 / 4 : ℝ)) * (-α) = p - 1 := by dsimp [α]; ring
      rw [hexp, Real.rpow_sub ht, Real.rpow_one]

/-- The power function `t ↦ t^p` satisfies condition (ii) for `2 ≤ p ≤ 4`. -/
theorem rpow_admissibleCondII {p : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) :
    AdmissibleCondII (fun t => t ^ p) := by
  constructor
  · have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (p / 2)) :=
      convexOn_rpow (by linarith)
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := hconv.2 hx hy ha hb hab
    have hsm : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    simp only [smul_eq_mul] at h1 ⊢
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hsm, ← Real.rpow_mul hx, ← Real.rpow_mul hy]
    have hmul : (1 / 2 : ℝ) * p = p / 2 := by ring
    simpa only [hmul] using h1
  · have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (p / 4)) :=
      Real.concaveOn_rpow (by linarith) (by linarith)
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := hconc.2 hx hy ha hb hab
    have hsm : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    simp only [smul_eq_mul] at h1 ⊢
    rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hsm]
    have hmul : (1 / 4 : ℝ) * p = p / 4 := by ring
    simpa only [hmul] using h1

/-- Every power `t ↦ t^p` with `1 ≤ p ≤ 4` is an admissible scalar function. -/
theorem rpow_admissible {p : ℝ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    AdmissibleFn (fun t => t ^ p) := by
  have hp0 : 0 < p := by linarith
  refine ⟨(Real.continuous_rpow_const hp0.le).continuousOn,
    fun t ht => Real.rpow_nonneg ht p, Real.zero_rpow hp0.ne', Real.one_rpow p, ?_⟩
  rcases le_total p 2 with h2 | h2
  · exact Or.inl (rpow_admissibleCondI hp1 h2)
  · exact Or.inr (rpow_admissibleCondII h2 hp4)

/-- Continuous map `t ↦ t^2` on `[0, ∞)`. -/
def sqContFn : NonnegContFn :=
  ⟨fun t => (t : ℝ) ^ (2 : ℝ),
    (Real.continuous_rpow_const (by norm_num)).comp continuous_subtypeVal⟩

theorem evalNonneg_sqContFn (t : ℝ) (ht : 0 ≤ t) : evalNonneg sqContFn t = t ^ (2 : ℕ) := by
  simp [evalNonneg, sqContFn, max_eq_left ht]

theorem evalNonneg_sqContFn_admissible : AdmissibleFn (evalNonneg sqContFn) := by
  have h2 := rpow_admissible (p := 2) (by norm_num) (by norm_num)
  have heq : ∀ t : ℝ, 0 ≤ t → evalNonneg sqContFn t = t ^ (2 : ℝ) := fun t ht => by
    simp [evalNonneg, sqContFn, max_eq_left ht]
  refine ⟨h2.1.congr heq, fun t ht => by rw [heq t ht]; positivity,
    by simp [evalNonneg, sqContFn], by simp [evalNonneg, sqContFn], ?_⟩
  rcases h2.2.2.2.2 with hI | hII
  · left
    refine ⟨hI.1.congr (fun t _ => (heq _ (Real.sqrt_nonneg t)).symm), ?_⟩
    rcases hI.2 with ⟨w, hw1, hw2, hw3⟩
    exact ⟨w, hw1, hw2, fun t ht => by rw [heq t ht.le]; exact hw3 t ht⟩
  · right
    refine ⟨hII.1.congr (fun t _ => (heq _ (Real.sqrt_nonneg t)).symm),
      hII.2.congr (fun t ht => (heq _ (Real.rpow_nonneg ht _)).symm)⟩

/-- Standard basis unit vector `e_i ∈ S^{n-1}`. -/
def stdBasisUnit {n : ℕ} (i : Fin n) : UnitSphere n :=
  ⟨Pi.single i (1 : ℝ), by
    simp [innerVec, Pi.single_apply]⟩

/-- Standard-basis quadratic measure `ρ_std = ∑_i δ_{(e_i, t ↦ t^2)}` on `PairSpace n`. -/
def stdQuadraticMeasure (n : ℕ) [MeasurableSpace (PairSpace n)] : Measure (PairSpace n) :=
  Measure.sum (fun i : Fin n => Measure.dirac (stdBasisUnit i, sqContFn))

/-- Concrete non-vacuous witness: `stdQuadraticMeasure n` satisfies `AdmissibleMeasure n`. -/
theorem stdQuadraticMeasure_admissible (n : ℕ)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)] :
    AdmissibleMeasure n (stdQuadraticMeasure n) where
  isFinite := by
    unfold stdQuadraticMeasure
    rw [Measure.sum_fintype]
    infer_instance
  ae_admissible := by
    unfold stdQuadraticMeasure
    rw [MeasureTheory.ae_iff]
    let S : Set (PairSpace n) := {p | ¬ AdmissibleFn (evalNonneg p.2)}
    have hS : S ⊆ (Set.range (fun i : Fin n => (stdBasisUnit i, sqContFn)))ᶜ := by
      intro p hp ⟨i, hi⟩
      rw [← hi] at hp
      exact hp evalNonneg_sqContFn_admissible
    refine measure_mono_null hS ?_
    have hmeas : MeasurableSet (Set.range (fun i : Fin n => (stdBasisUnit i, sqContFn)))ᶜ :=
      (Set.finite_range _).isClosed.measurableSet.compl
    rw [Measure.sum_apply _ hmeas, tsum_eq_zero_iff]
    intro i
    rw [Measure.dirac_apply' _ hmeas]
    simp
  support_spans := by
    rw [eq_top_iff]
    intro x _
    have hbasis : ∀ i : Fin n, (stdBasisUnit i).1 ∈
        {u : Vec n | ∃ h : innerVec u u = 1,
          (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst (stdQuadraticMeasure n)).support} := by
      intro i
      refine ⟨(stdBasisUnit i).2, ?_⟩
      rw [Measure.mem_support_iff]
      intro h0
      rw [Filter.eventually_smallSets] at h0
      rcases h0 with ⟨U, hU, hzero⟩
      obtain ⟨V, hVsub, hVopen, hVmem⟩ := _root_.mem_nhds_iff.mp hU
      have hV0 := hzero V hVsub
      dsimp only at hV0
      have hmeas : Measurable (Prod.fst : PairSpace n → UnitSphere n) := continuous_fst.measurable
      rw [Measure.map_apply hmeas hVopen.measurableSet] at hV0
      unfold stdQuadraticMeasure at hV0
      rw [Measure.sum_apply _ (hmeas hVopen.measurableSet)] at hV0
      have hpos : (0 : ℝ≥0∞) < Measure.dirac (stdBasisUnit i, sqContFn) (Prod.fst ⁻¹' V) := by
        rw [Measure.dirac_apply' _ (hmeas hVopen.measurableSet)]
        have hi : (stdBasisUnit i, sqContFn) ∈ Prod.fst ⁻¹' V := hVmem
        simp [hi]
      exact hV0 (hpos.trans_le (le_tsum (f := fun j : Fin n =>
        Measure.dirac (stdBasisUnit j, sqContFn) (Prod.fst ⁻¹' V)) i))
    have hx : x = ∑ i : Fin n, x i • (stdBasisUnit i).1 := by
      ext j
      simp [stdBasisUnit, Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hbasis i))

/-- The potential of `stdQuadraticMeasure n` is the squared Euclidean norm `∑ i, (z i)^2`. -/
theorem potential_stdQuadraticMeasure (n : ℕ)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)] (z : Vec n) :
    potential (stdQuadraticMeasure n) z = sqNormVec z := by
  unfold potential stdQuadraticMeasure
  have hc_dot : Continuous (fun u : Vec n => innerVec u z) := by
    unfold innerVec
    fun_prop
  have : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hc : Continuous (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 z|) := by
    unfold evalNonneg
    have h1 : Continuous (fun p : PairSpace n =>
        (⟨max |innerVec p.1.1 z| 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) :=
      Continuous.subtype_mk
        ((hc_dot.comp (continuous_subtypeVal.comp continuous_fst)).abs.max continuous_const) _
    exact continuous_eval.comp (continuous_snd.prodMk h1)
  have hsum : ∀ (s : Finset (Fin n)),
      (∫ p, evalNonneg p.2 |innerVec p.1.1 z| ∂(∑ i ∈ s, Measure.dirac (stdBasisUnit i, sqContFn))) =
        ∑ i ∈ s, (z i) ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hint1 : Integrable (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 z|)
          (Measure.dirac (stdBasisUnit a, sqContFn)) := integrable_dirac (by simp)
      have hint2 : Integrable (fun p : PairSpace n => evalNonneg p.2 |innerVec p.1.1 z|)
          (∑ i ∈ s, Measure.dirac (stdBasisUnit i, sqContFn)) := by
        clear ha ih
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          rw [Finset.sum_insert hb]
          exact (integrable_dirac (by simp)).add_measure iht
      rw [integral_add_measure hint1 hint2, ih,
        integral_dirac' _ _ hc.stronglyMeasurable,
        evalNonneg_sqContFn _ (abs_nonneg _), sq_abs]
      simp [stdBasisUnit, innerVec, Pi.single_apply, sq]
  rw [Measure.sum_fintype, hsum Finset.univ]
  simp [sqNormVec, innerVec, sq]

/-- The sublevel body of `stdQuadraticMeasure n` is the closed unit Euclidean ball,
which is a genuine `SymConvexBody` (non-vacuous witness). -/
theorem sublevelBody_stdQuadraticMeasure_isBody (n : ℕ)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)] :
    SymConvexBody (sublevelBody (stdQuadraticMeasure n)) := by
  have heq : sublevelBody (stdQuadraticMeasure n) = {z : Vec n | sqNormVec z ≤ 1} := by
    ext z
    simp [sublevelBody, potential_stdQuadraticMeasure]
  rw [heq]
  have hcont : Continuous (fun z : Vec n => sqNormVec z) := by
    unfold sqNormVec innerVec
    fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : {z : Vec n | sqNormVec z ≤ 1} ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
      intro z hz i _
      have hi : (z i) ^ 2 ≤ sqNormVec z := by
        simpa [sqNormVec, innerVec, sq] using
          Finset.single_le_sum (f := fun j : Fin n => z j * z j)
            (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
      have hsq : (z i) ^ 2 ≤ 1 := hi.trans hz
      exact abs_le.mp (by nlinarith [sq_abs (z i), abs_nonneg (z i)])
    have hclosed : IsClosed {z : Vec n | sqNormVec z ≤ 1} := isClosed_le hcont continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  · intro x hx y hy a b ha hb hab
    have hx' : sqNormVec x ≤ 1 := hx
    have hy' : sqNormVec y ≤ 1 := hy
    show sqNormVec (a • x + b • y) ≤ 1
    have h1 : sqNormVec (a • x + b • y) ≤ a * sqNormVec x + b * sqNormVec y := by
      simp only [sqNormVec, innerVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq : 0 ≤ a * b * (x i - y i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      nlinarith
    nlinarith
  · refine ⟨0, ?_⟩
    have hopen : IsOpen {z : Vec n | sqNormVec z < 1} := isOpen_lt hcont continuous_const
    have hsub : {z : Vec n | sqNormVec z < 1} ⊆ {z : Vec n | sqNormVec z ≤ 1} :=
      fun z (hz : sqNormVec z < 1) => le_of_lt hz
    have h0 : (0 : Vec n) ∈ {z : Vec n | sqNormVec z < 1} := by
      simp [sqNormVec, innerVec]
    exact mem_interior.mpr ⟨_, hsub, hopen, h0⟩
  · intro x hx
    show sqNormVec (-x) ≤ 1
    simpa [sqNormVec, innerVec] using hx

/-- Concrete non-vacuous witness for `CenteredZonoid`: the unit cube `[-1, 1]^n`. -/
theorem unitCube_centeredZonoid (n : ℕ) :
    CenteredZonoid {x : Vec n | ∀ i : Fin n, |x i| ≤ 1} where
  body := by
    have hset : {x : Vec n | ∀ i : Fin n, |x i| ≤ 1} = Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
      ext x
      simp [abs_le, Pi.le_def, forall_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hset]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    · intro x hx y hy a b ha hb hab i
      have htri : |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
      have hx' : |x i| ≤ 1 := hx i
      have hy' : |y i| ≤ 1 := hy i
      show |a * x i + b * y i| ≤ 1
      nlinarith
    · refine ⟨0, ?_⟩
      have hopen : IsOpen (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1 : ℝ) 1)) :=
        isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
      have hsub : Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1 : ℝ) 1) ⊆
          {x : Vec n | ∀ i : Fin n, |x i| ≤ 1} := fun x hx i => by
        have h := hx i (Set.mem_univ i)
        exact abs_le.mpr ⟨h.1.le, h.2.le⟩
      have h0 : (0 : Vec n) ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1 : ℝ) 1) :=
        fun _ _ => ⟨by norm_num, by norm_num⟩
      exact mem_interior.mpr ⟨_, hsub, hopen, h0⟩
    · intro x hx i
      simpa using hx i
  approx_segments := by
    intro ε hε
    refine ⟨n, fun k => Pi.single k (1 : ℝ), fun u => ?_⟩
    have hsum : (∑ k : Fin n, |innerVec (Pi.single k (1 : ℝ)) u.1|) = ∑ k : Fin n, |u.1 k| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [innerVec, Pi.single_apply]
    have hsupp : supportFn {x : Vec n | ∀ i : Fin n, |x i| ≤ 1} u.1 = ∑ k : Fin n, |u.1 k| := by
      unfold supportFn
      apply le_antisymm
      · refine csSup_le ?_ ?_
        · refine ⟨0, 0, fun _ => by simp, ?_⟩
          simp [innerVec]
        · rintro r ⟨x, hx, rfl⟩
          unfold innerVec
          refine Finset.sum_le_sum fun k _ => ?_
          calc u.1 k * x k ≤ |u.1 k * x k| := le_abs_self _
            _ = |u.1 k| * |x k| := abs_mul _ _
            _ ≤ |u.1 k| * 1 := mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
            _ = |u.1 k| := mul_one _
      · refine le_csSup ?_ ?_
        · refine ⟨∑ k : Fin n, |u.1 k|, ?_⟩
          rintro r ⟨x, hx, rfl⟩
          unfold innerVec
          refine Finset.sum_le_sum fun k _ => ?_
          calc u.1 k * x k ≤ |u.1 k * x k| := le_abs_self _
            _ = |u.1 k| * |x k| := abs_mul _ _
            _ ≤ |u.1 k| * 1 := mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
            _ = |u.1 k| := mul_one _
        · let x : Vec n := fun k => if 0 ≤ u.1 k then 1 else -1
          refine ⟨x, fun k => ?_, ?_⟩
          · dsimp [x]; split_ifs <;> norm_num
          · unfold innerVec
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [x]
            split_ifs with hk
            · rw [abs_of_nonneg hk, mul_one]
            · push Not at hk
              rw [abs_of_neg hk, mul_neg, mul_one]
    rw [hsupp, hsum, sub_self, abs_zero]
    exact hε

/-- Concrete non-vacuous witness for the `L_p`-subspace hypotheses of `cor_1_1_lp_subspace`:
the coordinate indicator basis on `Fin n` with counting measure. -/
theorem stdLpSubspace_witness (n : ℕ) {p : ℝ} (hp0 : 0 < p) :
    let f : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else 0
    (∀ i, AEStronglyMeasurable (f i) Measure.count) ∧
    (∀ i, Integrable (fun ω => |f i ω| ^ p) Measure.count) ∧
    (∀ c : Vec n, c ≠ 0 → 0 < ∫ ω, |∑ i : Fin n, c i * f i ω| ^ p ∂Measure.count) := by
  intro f
  refine ⟨fun i => (measurable_of_countable (f i)).aestronglyMeasurable, fun i => ?_, ?_⟩
  · exact Integrable.of_finite
  · intro c hc
    have hex : ∃ j : Fin n, c j ≠ 0 := Function.ne_iff.mp hc
    rcases hex with ⟨j, hj⟩
    have hfn : ∀ ω : Fin n, |∑ i : Fin n, c i * f i ω| ^ p = |c ω| ^ p := fun ω => by
      have : (∑ i : Fin n, c i * f i ω) = c ω := by
        simp [f]
      rw [this]
    simp_rw [hfn]
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real, Measure.count_singleton]
    have hpos : 0 < |c j| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hj) p
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun ω : Fin n => |c ω| ^ p)
      (fun ω _ => Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ j))

end PowersSlicing
