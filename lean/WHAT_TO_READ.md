# Reading Guide for the Lean 4 Formalization

This guide explains the file structure, definitions, proof architecture, and verification checks for the Lean 4 formalization of *Real $L_p$-Subspace Unit Balls Through Exponent Four Uniformly Beat the Cube's Isotropic Constant from Dimension Three* (version 1).

The comments above the compared theorems in `RegistryChallenge.lean` name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Where the Compared Statements Live

- [RegistryChallenge.lean](RegistryChallenge.lean) contains the standalone definitions and the four compared headline statements (`PowersSlicing.Paper.thm_1_1_body`, `PowersSlicing.Paper.cor_1_1_lp_subspace`, `PowersSlicing.Paper.cor_1_1_zonoid_polar`, and `PowersSlicing.Paper.thm_1_2_law`) with open proof bodies (`sorry`).
- [RegistrySolution.lean](RegistrySolution.lean) imports the complete proof library `PowersSlicing`.
- [PowersSlicing/Defs.lean](PowersSlicing/Defs.lean) contains the paper-specific public definitions (`AdmissibleFn`, `AdmissibleMeasure`, `potential`, `sublevelBody`, `SymConvexBody`, `unifDensity`, `isotropicConstant`, `expDensity`, `lpSubspaceBall`, `CenteredZonoid`, `polarBody`, spherical constants, and reference expectations), importing `entropy`, `mean`, and `cov` from `PowersSlicing/Entropy/{Basic,Affine}.lean`.
- [PowersSlicing/Witness.lean](PowersSlicing/Witness.lean) supplies concrete compiled non-vacuous witnesses: $t \mapsto t^p$ is admissible for every $1 \le p \le 4$, the standard quadratic potential yields the Euclidean unit ball as a compact origin-symmetric convex body, the unit cube $[-1, 1]^n$ satisfies `CenteredZonoid`, and the coordinate basis on `Fin n` with counting measure satisfies the $L_p$-subspace hypotheses.
- [PowersSlicing/Paper/Statements.lean](PowersSlicing/Paper/Statements.lean) states and proves all four compared headline theorems together with the five supporting results (`lem_2_1_scalar_body`, `lem_2_1_scalar_density`, `prop_3_1_upper_small`, `prop_3_1_upper_large`, `prop_4_1_lower`).

## 2. Proof Architecture by Section of the Paper

- **Included foundations (`PowersSlicing/Brunn/`, `PowersSlicing/Entropy/`):**
  - `PowersSlicing/Brunn/`: $d$-dimensional Prékopa–Leindler and Brunn–Minkowski inequalities adapted from EllipticRegularityLean (Apache-2.0; see [THIRD_PARTY.md](THIRD_PARTY.md)).
  - `PowersSlicing/Entropy/{Basic,Affine,Gibbs}.lean`: differential entropy, affine covariance and entropy transformation laws, and Gibbs' relative entropy inequality.
- **Section 1 (`PowersSlicing/Proofs/Potential.lean`):** convexity, monotonicity, growth bounds, compactness and symmetry of sublevel bodies, integrability and finite entropy of `expDensity (potential ρ)`, affine whitening to isotropic position, and representations of $L_p$-subspace unit balls (`1 <= p <= 4`) and polars of full-dimensional centered zonoids.
- **Sections 2–3 moments (`PowersSlicing/Proofs/Moments.lean`):** exact Beta/Gamma moment ratios for the body and density reference variables via Legendre duplication, and monotonicity of the quarter-power ratio via Mathlib's Gauss product formula (`Real.GammaSeq_tendsto_Gamma`).
- **Section 2 scalar comparison (`PowersSlicing/Proofs/Scalar.lean`):** proof of Lemma 2.1 in both body and density cases using Prékopa–Leindler / Brunn–Minkowski, interval mixtures, tail crossings, size-biasing, and increasing convex order.
- **Section 2 entropy bound (`PowersSlicing/Proofs/EntropyThm.lean`):** proof of Theorem 1.2 via whitening, Lemma 2.1 at $d = M = (5/3)^{1/4}$, rotation invariance of the scaled Gaussian, Tonelli's theorem, Gibbs' inequality, and explicit Taylor bounds for $\frac{1}{2}\log(2\pi e) - \frac{1}{4}\log(5/3) > 1.2912$.
- **Section 3 spherical comparison & high dimensions (`PowersSlicing/Proofs/Spherical.lean`):** polar integration identities (`eq:iso`), oriented radial integral comparison (`prop_3_1_upper_small`, `prop_3_1_upper_large`), and two-step parity induction for $n \ge 13$.
- **Section 4 small dimensions (`PowersSlicing/Proofs/SmallDim11_12.lean`, `ParallelSections.lean`, `EquatorialVar.lean`, `SmallDim3_10.lean`):**
  - `SmallDim11_12.lean`: scalar tangent inequality for $n = 11, 12$.
  - `ParallelSections.lean`: parallel section density bounds, spherical average formula, universal affine-root upper bound, and plateau upper bound.
  - `EquatorialVar.lean`: Funk–Radon equatorial average, spherical harmonic decomposition via Laplacian adjointness with eigenvalues from Gaussian integration (Stein's lemma), and central-section variance bound (4.6) for $3 \le n \le 6$ under $\mathbb{E}_\sigma[X] \le A$ and for an interval $[m - \eta, m + \eta]$ containing $[c/a, cA/a]$.
  - `SmallDim3_10.lean`: combines the verified Section 5 certificates with Sections 3–4 to prove Proposition 4.1 for all $3 \le n \le 12$.
- **Section 5 kernel-verified interval certificates (`PowersSlicing/Proofs/Cert/`):**
  - `Constants.lean`: 20-digit $\pi$ bounds from Mathlib (`Real.pi_gt_d20`, `Real.pi_lt_d20`), exact recurrences for $\beta_n$ and $\kappa_n$, spherical constant inequalities (`3 <= n <= 14`), and $n = 11, 12$ tangent arithmetic.
  - `IntervalSound.lean` and `CoverSound.lean`: fixed-scale ($S = 10^{12}$) directed integer interval arithmetic (`Int.ediv`), unimodality of the radial polynomial and $D_t(u)$, and soundness of universal, plateau, radial, and central interval covers.
  - `Cert7_10.lean`, `Cert3.lean`, `Cert4.lean`, `Cert5.lean`, `Cert6.lean`: explicit finite interval covers with stored square-root and section-density witnesses, checked inside Lean's kernel via `decide` (without `native_decide`).

## 3. Verification Checks

- **Lean 4 kernel:** `lake build RegistrySolution` type-checks the entire library and all four compared declarations in Lean v4.37.1 with Mathlib v4.37.1.
- **Axiom check:** `lake env lean PrintAxioms.lean` confirms all four compared theorems depend only on Lean's three standard axioms.
- **Lake Comparator:** `lake --no-cache comparator --config=comparator.json` selects the four compared theorems (`PowersSlicing.Paper.thm_1_1_body`, `PowersSlicing.Paper.cor_1_1_lp_subspace`, `PowersSlicing.Paper.cor_1_1_zonoid_polar`, and `PowersSlicing.Paper.thm_1_2_law`) with an empty `definition_names` array; the relevant definitions enter through those compared theorem statements, and Comparator checks that `RegistrySolution` matches `RegistryChallenge` exactly using only the permitted axioms.
- **nanoda:** an independent Lean 4 kernel implementation verifies the exported environment and proofs of the compared theorems.
