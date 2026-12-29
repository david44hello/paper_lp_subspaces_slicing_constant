# Real $`L_p`$-Subspace Unit Balls Through Exponent Four Uniformly Beat the Cube's Isotropic Constant from Dimension Three

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/KLMFX.BSDQZ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25686558  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25686557

## Abstract

For every real $n$-dimensional subspace of $`L_p`$ with $1\le p\le 4$ and $n\ge 3$, we show that the isotropic constant of its unit ball is strictly below $e^{-10^{-6}}/\sqrt{12}$. This gives a uniform strict improvement on the cube constant, in particular for the polars of all full-dimensional origin-symmetric zonoids and all central sections of crosspolytopes in these dimensions. The theorem also allows mixtures of different exponents in $[1,4]$ and two explicit classes of convex functions. The proof compares one-dimensional moments and uses spherical averages of the gauge; in dimensions three through six it further bounds the variance of central section volumes by using isotropy to control the degree-two spherical harmonics. The proof in low dimensions is computer-assisted: finitely many inequalities in exact rational arithmetic—including interval-subdivision checks in dimensions three through ten and direct rational verifications through dimension fourteen—are specified in full in Section 5. For the corresponding exponential densities in every dimension $n\ge 1$, we prove by comparison with a scaled Gaussian that the whitened differential entropy per coordinate is at least $\frac{1}{2}\log(2\pi e)-\frac{1}{4}\log(5/3)>1.2912$, strictly exceeding the cube constant $\frac{1}{2}\log 12$.

## Contents

- `paper/lp_subspaces_slicing_constant_v1.pdf`: the paper (v1, 11 pages).
- `paper/lp_subspaces_slicing_constant_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of all main theorems (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_lp_subspaces_slicing_constant/tree/main/lean

All main theorems of version 1 (`thm_1_1_body`, `cor_1_1_lp_subspace`, `cor_1_1_zonoid_polar`, `thm_1_2_law`, plus supporting Lemma 2.1, Proposition 3.1, and Proposition 4.1) are proved in Lean 4 using only Lean's three standard axioms, with no external results assumed. Lean 4 and nanoda checked the proofs. `lake comparator` matched all 4 compared headline declarations to their Lean statements. See [the proof guide](lean/README.md) for the exact statements and verification commands.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lp_subspaces_slicing_constant/

## License

- The paper (`paper/`) and our Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party files under `lean/PowersSlicing/Brunn/` retain their upstream terms; see [`NOTICE`](NOTICE), [`licenses/Apache-2.0.txt`](licenses/Apache-2.0.txt), and [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 12:51:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981837** (`2026-12-27 13:04:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](timestamps/lean_v1/SHA256SUMS.txt) (46 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 03:34:03 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
