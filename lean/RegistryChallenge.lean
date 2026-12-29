-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PowersSlicing.Entropy

/-- Differential entropy in nats. Use with integrable log-density weighted by the law. -/
def entropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  -(∫ x, f x * Real.log (f x) ∂μ)

namespace Affine

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- Mean vector computed one coordinate at a time. -/
def mean (f : Vec n → ℝ) : Vec n := fun i => ∫ x, x i * f x

/-- Covariance about the mean, with respect to the density `f`. -/
def cov (f : Vec n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, (x - mean f) i * (x - mean f) j * f x

end Affine
end PowersSlicing.Entropy

namespace PowersSlicing

/-- Standard coordinate space `ℝ^n`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Standard Euclidean inner product on `ℝ^n`. -/
def innerVec {n : ℕ} (x y : Vec n) : ℝ := ∑ i : Fin n, x i * y i

/-- Unit sphere `S^{n-1} ⊂ ℝ^n` in coordinate form. -/
abbrev UnitSphere (n : ℕ) := {u : Vec n // innerVec u u = 1}

/-- Continuous real-valued functions on `[0, ∞)` with the compact-open (local uniform) topology. -/
abbrev NonnegContFn := C(Set.Ici (0 : ℝ), ℝ)

/-- Evaluate a continuous function on `[0, ∞)` at any real `t` by clamping `t` to `max t 0`. -/
def evalNonneg (f : NonnegContFn) (t : ℝ) : ℝ := f ⟨max t 0, le_max_right t 0⟩

/-- Space of pairs `(u, φ)` equipped with the product topology (sphere × local uniform convergence). -/
abbrev PairSpace (n : ℕ) := UnitSphere n × NonnegContFn

/-- Condition (i) of §1: `φ(√t)` is concave on `[0, ∞)`, and `φ(t)/t = w(-t^{-3/4})` on `(0, ∞)`
with `w` convex and nondecreasing on `(-∞, 0)`. -/
def AdmissibleCondI (φ : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t => φ (Real.sqrt t)) ∧
  ∃ w : ℝ → ℝ, ConvexOn ℝ (Set.Iio (0 : ℝ)) w ∧ MonotoneOn w (Set.Iio (0 : ℝ)) ∧
    ∀ t : ℝ, 0 < t → φ t / t = w (-(t ^ (-(3 / 4 : ℝ))))

/-- Condition (ii) of §1: `φ(√t)` is convex and `φ(t^{1/4})` is concave on `[0, ∞)`. -/
def AdmissibleCondII (φ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => φ (Real.sqrt t)) ∧
  ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t => φ (t ^ (1 / 4 : ℝ)))

/-- Admissible scalar function `φ` on `[0, ∞)` as in §1: continuous, nonnegative, `φ(0) = 0`,
`φ(1) = 1`, satisfying condition (i) or (ii). -/
def AdmissibleFn (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Ici (0 : ℝ)) ∧
  (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧
  φ 0 = 0 ∧
  φ 1 = 1 ∧
  (AdmissibleCondI φ ∨ AdmissibleCondII φ)

/-- Admissible finite positive Borel measure `ρ` on `S^{n-1} × C([0, ∞), ℝ)` whose
direction marginal has support spanning `ℝ^n` and whose functions satisfy §1 (i) or (ii). -/
structure AdmissibleMeasure (n : ℕ) [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) : Prop where
  isFinite : IsFiniteMeasure ρ
  ae_admissible : ∀ᵐ p ∂ρ, AdmissibleFn (evalNonneg p.2)
  support_spans :
    Submodule.span ℝ {u : Vec n | ∃ h : innerVec u u = 1,
      (⟨u, h⟩ : UnitSphere n) ∈ (Measure.map Prod.fst ρ).support} = ⊤

/-- Potential `V(z) = ∫ φ(|u · z|) dρ(u, φ)` from (1.1). -/
def potential {n : ℕ} [MeasurableSpace (PairSpace n)] (ρ : Measure (PairSpace n))
    (z : Vec n) : ℝ :=
  ∫ p, evalNonneg p.2 |innerVec p.1.1 z| ∂ρ

/-- Sublevel body `K = {z ∈ ℝ^n : V(z) ≤ 1}` from (1.1). -/
def sublevelBody {n : ℕ} [MeasurableSpace (PairSpace n)] (ρ : Measure (PairSpace n)) :
    Set (Vec n) :=
  {z : Vec n | potential ρ z ≤ 1}

/-- Origin-symmetric compact convex body with nonempty interior in `ℝ^n`. -/
structure SymConvexBody {n : ℕ} (K : Set (Vec n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  interiorNonempty : (interior K).Nonempty
  symm : ∀ x ∈ K, -x ∈ K

/-- Normalized indicator `1_K / |K|` on `K ⊂ ℝ^n`; this is the uniform probability density on `K`
whenever `K` is measurable with positive finite volume (and `0` under Lean's totalization when
`volume.real K = 0`). -/
def unifDensity {n : ℕ} (K : Set (Vec n)) : Vec n → ℝ :=
  K.indicator (fun _ => (volume.real K)⁻¹)

/-- Isotropic constant `L_K = (det Cov U_K)^{1/(2n)} / |K|^{1/n}`. -/
def isotropicConstant {n : ℕ} (K : Set (Vec n)) : ℝ :=
  (Entropy.Affine.cov (unifDensity K)).det ^ (1 / (2 * (n : ℝ))) /
    (volume.real K) ^ (1 / (n : ℝ))

/-- Ratio `e^{-V(z)} / ∫ e^{-V}` on `ℝ^n`; this is a normalized exponential probability density
whenever `x ↦ Real.exp (-V x)` is integrable with strictly positive integral. -/
def expDensity {n : ℕ} (V : Vec n → ℝ) : Vec n → ℝ :=
  fun z => Real.exp (-V z) / (∫ x, Real.exp (-V x))

/-- Coordinate sublevel set `{c ∈ ℝ^n : ∫ |∑ c_i f_i|^p dμ ≤ 1}`; when `p ≥ 1`, each `f i` is
`AEStronglyMeasurable` with `|f i|^p` integrable, and every nonzero linear combination has
strictly positive `p`-th moment, this is the coordinate unit ball of the `n`-dimensional subspace
of `L_p(μ)` spanned by `f`. -/
def lpSubspaceBall {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (p : ℝ) (f : Fin n → Ω → ℝ) : Set (Vec n) :=
  {c : Vec n | ∫ ω, |∑ i : Fin n, c i * f i ω| ^ p ∂μ ≤ 1}

/-- Polar body `Z° = {z ∈ ℝ^n : ∀ x ∈ Z, z · x ≤ 1}`. -/
def polarBody {n : ℕ} (Z : Set (Vec n)) : Set (Vec n) :=
  {z : Vec n | ∀ x ∈ Z, innerVec z x ≤ 1}

/-- Support function `h_Z(z) = sup_{x ∈ Z} z · x`. -/
def supportFn {n : ℕ} (Z : Set (Vec n)) (z : Vec n) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Z, r = innerVec z x}

/-- A full-dimensional origin-symmetric zonoid in `ℝ^n`: a compact convex body with `0 ∈ int(Z)`
whose support function is a uniform limit on `S^{n-1}` of finite sums of centered segment
support functions `∑ |v_k · z|`. -/
structure CenteredZonoid {n : ℕ} (Z : Set (Vec n)) : Prop where
  body : SymConvexBody Z
  approx_segments : ∀ ε > 0, ∃ (m : ℕ) (v : Fin m → Vec n),
    ∀ u : UnitSphere n,
      |supportFn Z u.1 - (∑ k : Fin m, |innerVec (v k) u.1|)| < ε

namespace Paper

/-- **Theorem 1.2 (`th:law`):**
For every admissible potential `V` in (1.1) in dimension `n ≥ 1` (with finite positive Borel measure
`ρ` on `S^{n-1} × C([0, ∞), ℝ)` whose direction marginal has support spanning `ℝ^n` and for which
almost every `φ` is continuous, nonnegative, has `φ(0) = 0` and `φ(1) = 1`, and satisfies §1 (i) or (ii)),
letting `g = exp(-V) / ∫ exp(-V)` be the normalized exponential density,
`(h(g) - (1/2) log det Cov(g)) / n ≥ (1/2) log(2πe) - (1/4) log(5/3) > 1.2912`. -/
theorem thm_1_2_law {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ) :
    let g := expDensity (potential ρ)
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) ≤
      (Entropy.entropy volume g - (1 / 2 : ℝ) * Real.log (Entropy.Affine.cov g).det) / (n : ℝ) ∧
    (12912 / 10000 : ℝ) <
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - (1 / 4 : ℝ) * Real.log (5 / 3 : ℝ) := by
  sorry

/-- **Theorem 1.1 (`th:body`):**
For every admissible potential `V` in (1.1) in dimension `n ≥ 3` (with finite positive Borel measure
`ρ` on `S^{n-1} × C([0, ∞), ℝ)` whose direction marginal has support spanning `ℝ^n` and for which
almost every `φ` is continuous, nonnegative, has `φ(0) = 0` and `φ(1) = 1`, and satisfies §1 (i) or (ii)),
the sublevel body `K = {z | V(z) ≤ 1}` satisfies `L_K < exp(-10^{-6}) / √12`. -/
theorem thm_1_1_body {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (PairSpace n)] [BorelSpace (PairSpace n)]
    (ρ : Measure (PairSpace n)) (hρ : AdmissibleMeasure n ρ) :
    isotropicConstant (sublevelBody ρ) < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  sorry

/-- **Corollary of Theorem 1.1 (`L_p` subspaces):**
For every real `n`-dimensional subspace of `L_p(μ)` (`1 ≤ p ≤ 4`, `n ≥ 3`) spanned by
`AEStronglyMeasurable`, `p`-integrable, linearly independent functions `f : Fin n → Ω → ℝ`
(i.e. `∫ |∑ c_i f_i|^p dμ > 0` for `c ≠ 0`), its unit ball `K` satisfies
`L_K < exp(-10^{-6}) / √12`. -/
theorem cor_1_1_lp_subspace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4)
    (f : Fin n → Ω → ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hint : ∀ i, Integrable (fun ω => |f i ω| ^ p) μ)
    (hindep : ∀ c : Vec n, c ≠ 0 → 0 < ∫ ω, |∑ i : Fin n, c i * f i ω| ^ p ∂μ) :
    isotropicConstant (lpSubspaceBall μ p f) < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  sorry

/-- **Corollary of Theorem 1.1 (Polars of centered zonoids):**
For every full-dimensional origin-symmetric zonoid `Z ⊂ ℝ^n` (`n ≥ 3`),
its polar body `Z°` satisfies `L_{Z°} < exp(-10^{-6}) / √12`. -/
theorem cor_1_1_zonoid_polar {n : ℕ} (hn : 3 ≤ n)
    {Z : Set (Vec n)} (hZ : CenteredZonoid Z) :
    isotropicConstant (polarBody Z) < Real.exp (-(1 / 1000000 : ℝ)) / Real.sqrt 12 := by
  sorry

end Paper
end PowersSlicing
