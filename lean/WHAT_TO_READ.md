<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `AutomorphicGaloisIrredTarget.automorphic_galois_irreducibility_core_engines`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `AutomorphicGaloisIrredTarget.automorphic_galois_irreducibility_core_engines`, assembling all five parts directly from the unconditional `AutomorphicGaloisIrred` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 12-row index mapping the unified target theorem and its 11 supporting unconditional declarations to Sections 3–7 of *Rank-3 Automorphic Galois Representations Are Irreducible, Breaking the Rank-4 and Rank-5 Barrier*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`AutomorphicGaloisIrred/`):**
   - `Core.lean` — Shared definitions for virtual multisets in `MonoidAlgebra ℤ G`, type-`E₆` simple coroots and quadratic form, explicit `4 × 4` Pfaffian and Cayley transform, `Sym⁴(SL₂)` closed polynomial, 5-variable diagonal quadratic forms, and Kummer sign-matrix spaces.
   - `VirtualMultisets.lean` — Proofs of Eqs. (3.1), (4.1), (4.2), (4.4), (5.3), (5.4), (7.3) and Lemma 4.1 order-at-1 contradictions.
   - `TypeE6Levi.lean` — Proof of Lemma 7.1 root-datum core (`36 = 11 + 20 + 5` positive-coroot Levi grading in `L_H`).
   - `PfaffianObstruction.lean` — Proofs of `4 × 4` Pfaffian determinant/congruence covariance, orthogonal Cayley skew-symmetry, Eq. (6.3), Lemma 6.1 Galois descent, and Eq. (6.7) two-plane adjoint-trace square root.
   - `SO5QuadraticEngine.lean` — Proofs of Eq. (6.2) `Sym⁴(SL₂)` exclusion + rational `SO₄` witness, Eq. (6.4) `SO₅` Cayley square-class identity, and Lemma 6.2 five-variable diagonal quadratic-form obstruction.
   - `KummerDensity.lean` — Proofs of Lemma 6.3 split-prime union bound, exact Eq. (6.6) sign-matrix count `2^((|Ω| - 1) N)`, and uniform permutation union bound.
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating external automorphic/Galois/Langlands–Shahidi/modularity inputs outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
