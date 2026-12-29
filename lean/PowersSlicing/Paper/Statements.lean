-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PowersSlicing.Defs
import PowersSlicing.Proofs.Potential
import PowersSlicing.Proofs.Scalar
import PowersSlicing.Proofs.EntropyThm
import PowersSlicing.Proofs.Spherical
import PowersSlicing.Proofs.SmallDim3_10

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PowersSlicing.Paper

/-! # Statements for Version 1 of the Paper

Exact Lean statements for every numbered result and two Section 1 applications of
*Real $L_p$-Subspace Unit Balls Through Exponent Four Uniformly Beat the Cube's Isotropic Constant from Dimension Three* (version 1):
- Theorem 1.1 (`th:body`): `thm_1_1_body`
- Abstract / §1 $L_p$ subspace corollary: `cor_1_1_lp_subspace`
- Abstract / §1 polar zonoid corollary: `cor_1_1_zonoid_polar`
- Theorem 1.2 (`th:law`): `thm_1_2_law`
- Lemma 2.1 (`lem:scalar`): `lem_2_1_scalar_body`, `lem_2_1_scalar_density`
- Proposition 3.1 (`prop:upper`): `prop_3_1_upper_small`, `prop_3_1_upper_large`
- Proposition 4.1 (`prop:lower`): `prop_4_1_lower`
-/

/-- **Lemma 2.1 (`lem:scalar`, body case):**
Scalar comparison for an origin-symmetric convex body `K ⊂ ℝ^n` (`n ≥ 3`) with isotropic
uniform law, unit vector `u ∈ S^{n-1}`, and admissible scalar function `φ` satisfying §1 (i) or (ii). -/
theorem lem_2_1_scalar_body {n : ℕ} (hn : 3 ≤ n)
    {K : Set (Vec n)} (hK : IsIsotropicBody K)
    (u : UnitSphere n) {d M : ℝ}
    (hd0 : 0 < d) (hdM : d ≤ M)
    (hMA : bodyRefYExp n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) 1 id / bodyRefDExp n id ≤ M)
    (hB4 : bodyRefYExp n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) 1 (fun t => t ^ 4) / unifIntervalExp (fun t => t ^ 4) ≤ M * d ^ 3)
    (hq : (bodyRefYExp n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) 1 id / bodyRefDExp n id) * d ^ ((1 / 4 : ℝ) - 1) ≤
      bodyRefYExp n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) 1 (fun t => t ^ (1 / 4 : ℝ)) /
        bodyRefDExp n (fun t => t ^ (1 / 4 : ℝ)))
    (hda : aConst n < d)
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    d * bodyRefYExp n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) d φ ≤
      M * ∫ x, φ |innerVec u.1 x| * unifDensity K x :=
  Proofs.Scalar.lem_2_1_scalar_body_proof hn hK u hd0 hdM hMA hB4 hq hda hφ

/-- **Lemma 2.1 (`lem:scalar`, density case):**
Scalar comparison for an even isotropic log-concave probability density `g` on `ℝ^n` (`n ≥ 1`),
unit vector `u ∈ S^{n-1}`, and admissible scalar function `φ` satisfying §1 (i) or (ii). -/
theorem lem_2_1_scalar_density {n : ℕ} (hn : 1 ≤ n)
    {g : Vec n → ℝ} (hg : IsIsotropicLogConcave g)
    (u : UnitSphere n) {d M : ℝ}
    (hd0 : 0 < d) (hdM : d ≤ M)
    (hMA : densRefYExp 1 id / densRefDExp id ≤ M)
    (hB4 : densRefYExp 1 (fun t => t ^ 4) / unifIntervalExp (fun t => t ^ 4) ≤ M * d ^ 3)
    (hq : (densRefYExp 1 id / densRefDExp id) * d ^ ((1 / 4 : ℝ) - 1) ≤
      densRefYExp 1 (fun t => t ^ (1 / 4 : ℝ)) /
        densRefDExp (fun t => t ^ (1 / 4 : ℝ)))
    {φ : ℝ → ℝ} (hφ : AdmissibleFn φ) :
    d * densRefYExp d φ ≤ M * ∫ x, φ |innerVec u.1 x| * g x :=
  Proofs.Scalar.lem_2_1_scalar_density_proof hn hg u hd0 hdM hMA hB4 hq hφ

/-- **Theorem 1.2 (`th:law`):**
For any admissible potential `V` in (1.1) in dimension `n ≥ 1`, letting `g` be the probability
density proportional to `e^{-V}`,
`(h(g) - (1/2) log det Cov(g)) / n ≥ (1/2) log(2πe) - (1/4) log(5/3) > 1.2912`. -/
theorem thm_1_2_law {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ) :
    let g := expDensity (potential ρ)
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) ≤
      (Entropy.entropy volume g - (1 / 2 : ℝ) * Real.log (Entropy.Affine.cov g).det) / (n : ℝ) ∧
    (12912 / 10000 : ℝ) <
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) :=
  Proofs.EntropyThm.thm_1_2_law_proof hn ρ hρ

/-- **Proposition 3.1 (`prop:upper`, small dimensions `3 ≤ n ≤ 12`):**
If `K` is as in (1.1) with isotropic uniform law and `Q ≤ T`, then `E_σ[X] ≤ A`. -/
theorem prop_3_1_upper_small {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n ≤ 12)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ)
    (hiso : IsIsotropicBody (sublevelBody ρ))
    (hQ : QVal (sublevelBody ρ) ≤ TConst n) :
    meanGauge (sublevelBody ρ) ≤ AConst n :=
  Proofs.Spherical.prop_3_1_upper_small_proof hn3 hn12 ρ hρ hiso hQ

/-- **Proposition 3.1 (`prop:upper`, large dimensions `n ≥ 13`):**
If `K` is as in (1.1) with isotropic uniform law in dimension `n ≥ 13`,
then `Q ≥ max(A, B)^{-n}` unconditionally. -/
theorem prop_3_1_upper_large {n : ℕ} (hn : 13 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ)
    (hiso : IsIsotropicBody (sublevelBody ρ)) :
    (max (AConst n) (BConst n)) ^ (-(n : ℝ)) ≤ QVal (sublevelBody ρ) :=
  Proofs.Spherical.prop_3_1_upper_large_proof hn ρ hρ hiso

/-- **Proposition 4.1 (`prop:lower`):**
For any origin-symmetric convex body `K ⊂ ℝ^n` with isotropic uniform law in dimensions
`3 ≤ n ≤ 12`, `Q ≤ T` implies `E_σ[X] > A`. -/
theorem prop_4_1_lower {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n ≤ 12)
    {K : Set (Vec n)} (hiso : IsIsotropicBody K)
    (hQ : QVal K ≤ TConst n) :
    AConst n < meanGauge K :=
  Proofs.SmallDim3_10.prop_4_1_lower_proof hn3 hn12 hiso hQ

/-- **Theorem 1.1 (`th:body`):**
For every admissible potential `V` in (1.1) in dimension `n ≥ 3`, the sublevel body
`K = {z | V(z) ≤ 1}` satisfies `L_K < exp(-10^{-6}) / √12`. -/
theorem thm_1_1_body {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ) :
    isotropicConstant (sublevelBody ρ) < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  by_cases h13 : 13 ≤ n
  · exact Proofs.Spherical.thm_1_1_body_large_proof h13 ρ hρ
  · have h12 : n ≤ 12 := by omega
    obtain ⟨ρ', hρ', hiso, hL⟩ := Proofs.Potential.whitening_body (by omega) hρ
    rw [← hL]
    by_cases hQ : QVal (sublevelBody ρ') ≤ TConst n
    · exfalso
      have hup := prop_3_1_upper_small hn h12 ρ' hρ' hiso hQ
      have hlo := prop_4_1_lower hn h12 hiso hQ
      linarith
    · push Not at hQ
      exact Proofs.Spherical.isotropicConstant_of_Q_gt_T hn h12 hiso hQ

/-- **Abstract / §1 Corollary (`L_p` subspaces):**
For every real `n`-dimensional subspace of `L_p(μ)` (`1 ≤ p ≤ 4`, `n ≥ 3`),
its unit ball `K` satisfies `L_K < exp(-10^{-6}) / √12`. -/
theorem cor_1_1_lp_subspace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4)
    (f : Fin n → Ω → ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hint : ∀ i, Integrable (fun ω => |f i ω| ^ p) μ)
    (hindep : ∀ c : Vec n, c ≠ 0 → 0 < ∫ ω, |∑ i : Fin n, c i * f i ω| ^ p ∂μ) :
    isotropicConstant (lpSubspaceBall μ p f) < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  let : MeasurableSpace (PairSpace n) := borel (PairSpace n)
  have : BorelSpace (PairSpace n) := ⟨rfl⟩
  obtain ⟨ρ, hρ, hK⟩ := Proofs.Potential.lpSubspace_repr μ (by omega) hp1 hp4 f hmeas hint hindep
  rw [← hK]
  exact thm_1_1_body hn ρ hρ

/-- **Abstract / §1 Corollary (Polars of centered zonoids):**
For every full-dimensional origin-symmetric zonoid `Z ⊂ ℝ^n` (`n ≥ 3`),
its polar body `Z°` satisfies `L_{Z°} < exp(-10^{-6}) / √12`. -/
theorem cor_1_1_zonoid_polar {n : ℕ} (hn : 3 ≤ n)
    {Z : Set (Vec n)} (hZ : CenteredZonoid Z) :
    isotropicConstant (polarBody Z) < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  let : MeasurableSpace (PairSpace n) := borel (PairSpace n)
  have : BorelSpace (PairSpace n) := ⟨rfl⟩
  obtain ⟨ρ, hρ, hK⟩ := Proofs.Potential.zonoidPolar_repr (by omega) hZ
  rw [← hK]
  exact thm_1_1_body hn ρ hρ

end PowersSlicing.Paper