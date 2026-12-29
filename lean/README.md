<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the proofs of both main theorems, both Section 1 applications, Lemma 2.1, Proposition 3.1, and Proposition 4.1. | Passed |
| nanoda | A separate kernel checked the exported proofs of the four comparison declarations. | Passed |
| Comparator | The theorems that are proved match their Lean statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lp_subspaces_slicing_constant/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Real $L_p$-Subspace Unit Balls Through Exponent Four Uniformly Beat the Cube's Isotropic Constant from Dimension Three

Dave Goel

Paper: [Zenodo concept DOI 10.5281/zenodo.25686557](https://doi.org/10.5281/zenodo.25686557) (version 1: [10.5281/zenodo.25686558](https://doi.org/10.5281/zenodo.25686558)); repository: [david44hello/paper_lp_subspaces_slicing_constant](https://github.com/david44hello/paper_lp_subspaces_slicing_constant).

## Results

Let $V(z) = \int \varphi(|u \cdot z|)\, d\rho(u, \varphi)$ be a potential on $\mathbb{R}^n$, where $\rho$ is a finite positive Borel measure on $\mathbb{S}^{n-1} \times C([0, \infty), \mathbb{R})$ whose direction marginal has support spanning $\mathbb{R}^n$, and almost every $\varphi$ is continuous, nonnegative, satisfies $\varphi(0) = 0$ and $\varphi(1) = 1$, and obeys either shape condition (i) ($\varphi(\sqrt{t})$ concave on $[0,\infty)$ and $\varphi(t)/t = w(-t^{-3/4})$ with $w$ convex and nondecreasing on $(-\infty, 0)$) or shape condition (ii) ($\varphi(\sqrt{t})$ convex and $\varphi(t^{1/4})$ concave on $[0,\infty)$).

* **Theorem 1.1 (`PowersSlicing.Paper.thm_1_1_body`).** For every dimension $n \ge 3$ and every admissible potential $V$, the sublevel body $K = \{z \in \mathbb{R}^n : V(z) \le 1\}$ has isotropic constant $L_K < e^{-10^{-6}} / \sqrt{12}$.
* **Subspaces of $L_p$ (`PowersSlicing.Paper.cor_1_1_lp_subspace`).** For every real $n$-dimensional subspace of $L_p(\mu)$ with $1 \le p \le 4$ and $n \ge 3$ (spanned by $n$ $p$-integrable measurable functions such that every linear combination with a nonzero coefficient vector has positive $L_p$-norm), the unit ball $K$ satisfies $L_K < e^{-10^{-6}} / \sqrt{12}$.
* **Polars of centered zonoids (`PowersSlicing.Paper.cor_1_1_zonoid_polar`).** For every full-dimensional origin-symmetric zonoid $Z \subset \mathbb{R}^n$ with $n \ge 3$, its polar body $Z^\circ$ satisfies $L_{Z^\circ} < e^{-10^{-6}} / \sqrt{12}$.
* **Theorem 1.2 (`PowersSlicing.Paper.thm_1_2_law`).** For every dimension $n \ge 1$ and every admissible potential $V$, the normalized exponential density $g(z) = e^{-V(z)} / \int e^{-V}$ satisfies
  $$\frac{h(g) - \frac{1}{2}\log\det\operatorname{Cov}(g)}{n} \ge \frac{1}{2}\log(2\pi e) - \frac{1}{4}\log\frac{5}{3} > 1.2912.$$

The general symmetric slicing conjecture and entropy conjecture remain open and are not claimed here. Mixtures of exponents in $[1, 4]$ follow from `thm_1_1_body` together with `PowersSlicing.rpow_admissible` in `PowersSlicing/Witness.lean` (outside the registry comparison). Central sections of crosspolytopes (the $p = 1$ case of `cor_1_1_lp_subspace` with counting measure on a finite set), the comparison of $1.2912$ with $\frac{1}{2}\log 12$ in the abstract, the remarks on dimensions one and two, and the two explicit example functions of Section 1 have no separate Lean statements. The [claim map](CLAIM_MAP.tsv) distinguishes the four compared headline declarations (`thm_1_1_body`, `cor_1_1_lp_subspace`, `cor_1_1_zonoid_polar`, `thm_1_2_law`) from the supporting propositions and lemmas proved in the library (`lem_2_1_scalar_body`, `lem_2_1_scalar_density`, `prop_3_1_upper_small`, `prop_3_1_upper_large`, `prop_4_1_lower`). The [guide](WHAT_TO_READ.md) describes the definitions, proof structure, and kernel-checked interval certificates.

## Assumptions and sources

There are no cited axiom declarations, no external hypotheses beyond Mathlib, and no unchecked numerical inputs. In Section 5, the spherical constants for $3 \le n \le 14$ and the tangent bounds for $n = 11, 12$ are proved via rational bounds with `norm_num`; the single-threshold interval covers for $7 \le n \le 10$ (checking $0 < P$) and the multi-threshold radial and central interval covers for $3 \le n \le 6$ are verified inside Lean's kernel via fixed-scale directed integer interval arithmetic with `decide` (without `native_decide`).

The included Brunn–Minkowski and Prékopa–Leindler modules in `PowersSlicing/Brunn/` are adapted from EllipticRegularityLean under the Apache-2.0 license; see [THIRD_PARTY.md](THIRD_PARTY.md) and [licenses/LICENSE.elliptic](licenses/LICENSE.elliptic).

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, and Python 3. Use the pinned Lean and Mathlib versions in this directory (`v4.37.1`). In a fresh checkout, from `lean/`, run

```sh
lake exe cache get
./scripts/check.sh
```

The script builds `RegistrySolution`, verifies that all four compared theorems depend only on Lean's three standard axioms, and runs Lake Comparator. A successful comparison ends with `Your solution is okay!` and exit status zero. The four open bodies in [RegistryChallenge.lean](RegistryChallenge.lean) are the statements used for comparison; the proof library and [RegistrySolution.lean](RegistrySolution.lean) do not import them.

Copyright (C) Dave Goel 2026–now. Released under CC-BY-NC-SA-4.0 (see [LICENSE](../LICENSE)).

Third-party files in `PowersSlicing/Brunn/` retain upstream Apache-2.0 terms (see [THIRD_PARTY.md](THIRD_PARTY.md)).
