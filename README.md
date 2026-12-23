# Rank-3 Automorphic Galois Representations Are Irreducible, Breaking the Rank-4 and Rank-5 Barrier

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/OVYZY.PUEYO  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25571702  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25184754  
**Hexagon:** https://hexagonmath.org/2612.02014  

## Summary

Following the Calegari-Gee erratum, irreducibility of Galois representations attached to regular algebraic cuspidal representations of GL_n over totally real and CM fields remained open in ranks four and five. Without polarization, we prove all-prime irreducibility in rank three, and in rank four outside the ordinary symplectic case, where any split consists of two equal-determinant planes matching an orthogonal 1+4 split in rank five. Without ordinary essential self-duality in rank five, splits propagate with the same partition to every prime. In ranks four and five, one irreducible member forces natural-density-one irreducibility via Pfaffian square classes. Type-E_6 nonvanishing forbids any GL_2 Satake sublist inside a GL_5 cusp over any number field, ruling out 2+3 over Q at all primes including 2. Oddness, binary modularity, the GSp_4 spin lift, and cyclic descent yield odd-prime irreducibility for cuspidal fours and ordinarily essentially self-dual fives over Q, and polarized fours and fives over imaginary quadratic fields.

## Repository Contents

- `paper/automorphic_galois_irreducibility_v3.pdf` — Frozen `v3` manuscript PDF (30 pages).
- `paper/automorphic_galois_irreducibility_v3.tex` — Public LaTeX source for `v3`.
- Lean 4 companion at tag [`v2.01`](https://github.com/david44hello/paper_automorphic-galois-irreducibility/tree/v2.01/lean) (Apache License 2.0).
- Earlier release: tag [`v2.01`](https://github.com/david44hello/paper_automorphic-galois-irreducibility/tree/v2.01).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_automorphic-galois-irreducibility/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 1 checked statements (one unified theorem combining five pure-Mathlib algebraic and combinatorial engines behind Sections 3–7: virtual-multiset exterior-power and cancellation identities for displays (3.1), (4.1), (4.2), (4.4), (5.3), (5.4), and (7.3) with abstract additive order-at-one contradictions for the rank-four line exclusion, Lemma 4.1, and (7.3), the type-E6 root datum and Levi grading 36 = 11 + 20 + 5 behind Lemma 7.1, the 4-by-4 Pfaffian, Cayley-transform, and Galois-descent identities behind (6.3), (6.7), and Lemma 6.1, the polynomial exclusion, SO(5) Cayley square-class identity, and five-variable diagonal quadratic-form obstruction behind (6.2), (6.4), and Lemma 6.2, and the Kummer split-prime union bound and exact sign-matrix counts behind Lemma 6.3 and (6.6)) are proved unconditionally using only Lean's three standard axioms (with the analytic pole-order conditions entering the abstract order-at-one conjuncts as hypotheses). Full Theorems A–D, Lemmas 4.1, 6.1, 6.2, 6.3, and 7.1 in their automorphic settings, and all analytic, automorphic, Galois-theoretic, Langlands–Shahidi, and modularity inputs of Sections 2–8 are not formalized as stated.

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:01:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981326** (`2026-12-23 16:18:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
