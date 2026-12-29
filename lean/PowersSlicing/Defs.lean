-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import PowersSlicing.Entropy.Basic
public import PowersSlicing.Entropy.Affine

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PowersSlicing

/-! # Core Definitions

Paper-specific public definitions used by the paper's statements live in this file
(while differential entropy `PowersSlicing.Entropy.entropy`, `mean`, and `cov` originate in the
imported `PowersSlicing/Entropy/Basic.lean` and `PowersSlicing/Entropy/Affine.lean` modules):
- Admissible scalar functions satisfying condition (i) or (ii) of §1
- Admissible finite positive measures `ρ` on `S^{n-1} × C([0, ∞), ℝ)` with spanning directional support
- Potential `V(z) = ∫ φ(|u · z|) dρ(u, φ)` and sublevel body `K = {z | V(z) ≤ 1}`
- Isotropic constant `L_K` and exponential density `e^{-V} / ∫ e^{-V}` (using `entropy`, `mean`, and `cov` from `PowersSlicing.Entropy`)
- Unit balls of finite-dimensional subspaces of `L_p` and polars of full-dimensional centered zonoids
- Reference variables and spherical constants for Lemma 2.1, Proposition 3.1, and Proposition 4.1
-/

/-- Standard coordinate space `ℝ^n`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Standard Euclidean inner product on `ℝ^n`. -/
def innerVec {n : ℕ} (x y : Vec n) : ℝ := ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `ℝ^n`. -/
def sqNormVec {n : ℕ} (x : Vec n) : ℝ := innerVec x x

/-- Euclidean norm on `ℝ^n`. -/
def normVec {n : ℕ} (x : Vec n) : ℝ := Real.sqrt (sqNormVec x)

/-- Unit sphere `S^{n-1} ⊂ ℝ^n` in coordinate form. -/
abbrev UnitSphere (n : ℕ) := {u : Vec n // innerVec u u = 1}

/-- Continuous real-valued functions on `[0, ∞)` with the compact-open (local uniform) topology. -/
abbrev NonnegContFn := C(Set.Ici (0 : ℝ), ℝ)

/-- Evaluate a continuous function on `[0, ∞)` at any real `t` by clamping `t` to `max t 0`. -/
def evalNonneg (f : NonnegContFn) (t : ℝ) : ℝ := f ⟨max t 0, le_max_right t 0⟩

/-- Space of pairs `(u, φ)` equipped with the product topology (sphere × local uniform convergence). -/
abbrev PairSpace (n : ℕ) := UnitSphere n × NonnegContFn

/-! ## §1. Admissible scalar functions and potentials -/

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

/-! ## Bodies, uniform laws, isotropic constant, and exponential densities -/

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

/-- An origin-symmetric convex body whose uniform law is isotropic (mean 0, covariance `I_n`). -/
structure IsIsotropicBody {n : ℕ} (K : Set (Vec n)) : Prop where
  body : SymConvexBody K
  mean_zero : Entropy.Affine.mean (unifDensity K) = 0
  cov_one : Entropy.Affine.cov (unifDensity K) = 1

/-- Ratio `e^{-V(z)} / ∫ e^{-V}` on `ℝ^n`; this is a normalized exponential probability density
whenever `x ↦ Real.exp (-V x)` is integrable with strictly positive integral. -/
def expDensity {n : ℕ} (V : Vec n → ℝ) : Vec n → ℝ :=
  fun z => Real.exp (-V z) / (∫ x, Real.exp (-V x))

/-- Even log-concave probability density on `ℝ^n`. -/
structure EvenLogConcaveDensity {n : ℕ} (g : Vec n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ g x
  even : ∀ x, g (-x) = g x
  measurable : Measurable g
  integrable : Integrable g volume
  mass : (∫ x, g x) = 1
  logConcave : ∀ x y : Vec n, ∀ t : ℝ, 0 < t → t < 1 →
    g x ^ (1 - t) * g y ^ t ≤ g ((1 - t) • x + t • y)

/-- Even isotropic log-concave probability density on `ℝ^n`. -/
structure IsIsotropicLogConcave {n : ℕ} (g : Vec n → ℝ) : Prop where
  density : EvenLogConcaveDensity g
  finiteSecondMoments : Entropy.Affine.FiniteSecondMoments g
  mean_zero : Entropy.Affine.mean g = 0
  cov_one : Entropy.Affine.cov g = 1

/-! ## Subspaces of `L_p` and polars of centered zonoids (§1 applications) -/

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

/-! ## §2–§3 Constants, reference expectations, and spherical averages -/

/-- Volume `κ_n = π^{n/2} / Γ(1 + n/2)` of the Euclidean unit ball `B_2^n`. -/
def kappa (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) / 2)

/-- Mean absolute coordinate on `S^{n-1}`: `β_n = Γ(n/2) / (√π Γ((n+1)/2))`. -/
def betaConst (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))

/-- Scale factor `a_n = √(2/(n+1))`. -/
def aConst (n : ℕ) : ℝ := Real.sqrt (2 / ((n : ℝ) + 1))

/-- Upper endpoint `H_n = √((n+1)(n+2)/2)` of the body reference variable `D`. -/
def HConst (n : ℕ) : ℝ := Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2)

/-- Constant `A_n = a_n · n · β_n` (body case of Lemma 2.1 and Proposition 3.1). -/
def AConst (n : ℕ) : ℝ := aConst n * (n : ℝ) * betaConst n

/-- Constant `B_n = (5(n+2)/(3(n+4)))^{1/4}` (body case). -/
def BConst (n : ℕ) : ℝ :=
  (5 * ((n : ℝ) + 2) / (3 * ((n : ℝ) + 4))) ^ ((1 : ℝ) / 4)

/-- Threshold `T_n = (50001/50000) · (12/(n+2))^{n/2} / κ_n`. -/
def TConst (n : ℕ) : ℝ :=
  (50001 / 50000 : ℝ) * (12 / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) / kappa n

/-- Euclidean ball `√(n+2) B_2^n` in `Vec n`. -/
def scaledBall (n : ℕ) : Set (Vec n) :=
  {x : Vec n | sqNormVec x ≤ (n : ℝ) + 2}

/-- Expectation `E[φ(Y / d)]` for the body reference variable `Y = |x_0|` on `√(n+2) B_2^n`. -/
def bodyRefYExp (n : ℕ) (hn : 0 < n) (d : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x, φ (|x ⟨0, hn⟩| / d) * unifDensity (scaledBall n) x

/-- Expectation `E[φ(D)]` for the body reference variable `D` with tail `(1 - t / H_n)_+^n`. -/
def bodyRefDExp (n : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) (HConst n),
    φ t * ((n : ℝ) / HConst n * (1 - t / HConst n) ^ (n - 1))

/-- Expectation `E[φ(Y / d)]` for the density reference variable `Y = |G|`, `G ~ N(0, 1)`. -/
def densRefYExp (d : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, φ (|t| / d) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))

/-- Expectation `E[φ(D)]` for the density reference variable `D ~ Exp(√2)`. -/
def densRefDExp (φ : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), φ t * (Real.sqrt 2 * Real.exp (-(Real.sqrt 2) * t))

/-- Expectation `E[φ(I)]` for `I ~ Unif[0, √3]`. -/
def unifIntervalExp (φ : ℝ → ℝ) : ℝ :=
  (Real.sqrt 3)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) (Real.sqrt 3), φ t

/-- Normalized spherical measure `σ` on `S^{n-1} ⊂ EuclideanSpace ℝ (Fin n)`; for `0 < n`,
this is the uniform probability measure on `S^{n-1}`. -/
def sphereProb (n : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (volume.toSphere (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))⁻¹ •
    (volume.toSphere : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- Scaled gauge `X(θ) = √(n+2) N_K(θ)` for `θ ∈ S^{n-1}` (using Minkowski gauge of `K`). -/
def scaledGauge {n : ℕ} (K : Set (Vec n))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  Real.sqrt ((n : ℝ) + 2) * gauge K θ.1.ofLp

/-- Spherical negative moment `Q = E_σ[X^{-n}]`. -/
def QVal {n : ℕ} (K : Set (Vec n)) : ℝ :=
  ∫ θ, (scaledGauge K θ) ^ (-(n : ℝ)) ∂sphereProb n

/-- Spherical mean of the scaled gauge `E_σ[X]`. -/
def meanGauge {n : ℕ} (K : Set (Vec n)) : ℝ :=
  ∫ θ, scaledGauge K θ ∂sphereProb n

end PowersSlicing
