-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Virtual-Multiset Order-at-1 Obstructions, Type-E6 Levi Grading, 4x4 Pfaffian-Cayley Galois Descent, SO5 Five-Square Obstruction, and Kummer Cycle-Product Density-Zero Engines for Automorphic Galois Irreducibility

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for all five
unconditional mathematical engines backing Theorems A--D (Sections 3--7,
Lemmas 4.1, 6.1, 6.2, 6.3, 7.1, and Eqs. (3.1), (4.1), (4.2), (4.4), (5.3),
(5.4), (6.2), (6.3), (6.4), (6.6), (6.7), (7.3)) of *Rank-3 Automorphic
Galois Representations Are Irreducible, Breaking the Rank-4 and Rank-5 Barrier*.

With zero custom definitions, zero custom interface structures, and zero custom
axioms, it establishes five coupled pure-Mathlib theorems:

1. **Virtual-multiset representation-ring identities and order-at-`1`
   obstructions in ranks `3`--`5` (Sections 3.1, 4.1--4.2, 5.2--5.3, 7.2;
   Lemma 4.1, Eqs. (3.1), (4.1), (4.2), (4.4), (5.3), (5.4), (7.3)):**
   - Complementary exterior identities in ranks `3`, `4`, `5` and the rank-`4`
     order-at-`1` line exclusion (`Eq. (3.1)`).
   - Equal-twist two-plane cancellation (`Eq. (4.1)`), all-case `Lemma 4.1`
     order-at-`1` contradiction, and the rank-`4` equal-determinant identity
     (`Eq. (4.2)`).
   - Kim's normalized exterior-square/cube identities (`Eq. (4.4)`), rank-`5`
     `1 + 2 + 2` identity (`Eq. (5.3)`), and rank-`5` self-dual `2 + 3`
     cancellation identity (`Eq. (5.4)`).
   - Type-`E₆` complementary triple cancellation `ν A^\vee ∧² R - a ∧²(R^\vee) =
     -1 + ν (Ad A) R - b⁻¹ Sym³ A` and its order-at-`1` contradiction (`Eq. (7.3)`).

2. **Type-`E₆` root datum and deleted-node-`3` Levi grading `36 = 11 + 20 + 5`
   (Section 7.1, Lemma 7.1):**
   - All six Bourbaki simple coroots lie in and `ℤ`-span the cocharacter
     sublattice `L_H = {(x, y) ∈ ℤ⁵ × ℤ² : ∑ x_i = 2 ∑ y_j}` of
     `H = {(g, h) ∈ GL₅ × GL₂ : det g = (det h)²}`, with deleted coroot
     `α₃^\vee` pairing as `(-1, 0, -1, 0, 0)` against `(α₁, α₂, α₄, α₅, α₆)`.
   - Every nonnegative integer root vector with half-Cartan norm `1` lies in the
     `36`-element positive coroot set, which partitions by the deleted-node
     grade `c 2` into `11` Levi coroots (`A₄ + A₁`), `20` Grade-`1` weights
     matching `∧²(g^\vee) ⊗ h^\vee`, `5` Grade-`2` weights matching
     `∧⁴(g^\vee) ⊗ (det h)⁻¹` (disjoint from Grade `1`, highest coroot
     `(1, 2, 2, 3, 2, 1) ↦ (0, -1, -1, -1, -1 | -1, -1)`), and `0` in grade `≥ 3`.

3. **Explicit `4 × 4` Pfaffian, Cayley transform, Lemma 6.1 Galois descent, and
   Eq. (6.7) two-plane adjoint-trace square root (Sections 6.2 and 6.5):**
   - Over every commutative ring `R`, `C.det = Pf(C)²` and
     `Pf(U C Uᵀ) = U.det * Pf(C)` for skew-symmetric `4 × 4` matrices `C`.
   - Over every field `K` (`2 ≠ 0`), the Cayley transform `(1 - W)(1 + W)⁻¹` of
     an orthogonal `W` (`det(1 + W) ≠ 0`) is skew-symmetric, and
     `-2 P'(1)/P(-1) = det(1 - W)/det(1 + W) = det(cayleyMat W)` for
     `P = charpoly(1 ⊕ W)` (`Eq. (6.3)`).
   - `Lemma 6.1`: under any field automorphism `γ : L ≃+* L` and common
     orthogonal intertwiner `U` conjugating `W_v, W_w`, the Pfaffian ratio
     `Pf(C_v)/Pf(C_w)` is `γ`-invariant and squares to `det(C_v)/det(C_w)`.
   - `Eq. (6.7)`: two-plane tensor determinants `det(I ∓ W) = (t₁ ∓ t₂)²/d` and
     the explicit adjoint-trace square root `((t₁²/d - t₂²/d)/(e₁²/d))² =
     (e₁² - 4 e₂ + 8 d)/e₁²`.

4. **`Sym⁴(SL₂)` closed exclusion, `SO₅` Cayley square-class identity, and
   five-square diagonal quadratic-form obstruction (Sections 6.1--6.2;
   Eqs. (6.2), (6.4), Lemma 6.2):**
   - `Eq. (6.2)` polynomial `(u² - 2 - z)(z² - 2 - u)` vanishes on
     `(x + x⁻¹, x² + x⁻²)`, matches its elementary symmetric expansion, and
     does not vanish on the rational `SO₄` witness `(5/2, 10/3)`.
   - `Eq. (6.4)` `SO₅` Cayley construction `g = cayleyMat (0 ⊕ Q_H⁻¹ B)` is
     `Q`-orthogonal of determinant `1` with `charPolyRatioD g.charpoly =
     B.det / Q_H.det` in the same square class as `Q.det / q₀`.
   - `Lemma 6.2`: over any characteristic-`0` field `K`, a nondegenerate
     `5`-variable diagonal quadratic form representing a single square class
     forces every positive integer to be a square in `K`, and if `-1` is a
     square in `K` then every nonzero element of `K` is a square.

5. **Kummer completely-split union bound and exact Eq. (6.6) cycle-product
   counting (Sections 6.3--6.4; Lemma 6.3, Eq. (6.6)):**
   - Surjective homomorphisms `φ τ : G →* Multiplicative (Fin s → ZMod 2)` with
     `|Ω| < 2^s` possess a simultaneous non-kernel element `g : G`.
   - Exact count `2^((|Ω| - 1) N)` of sign matrices `ε : Ω × Fin N → ZMod 2`
     whose sum over a nonempty `C ⊆ Ω` vanishes in every column, and uniform
     permutation union bound `≤ |Ω| * 2^((|Ω| - 1) N)`.

External automorphic, Galois-theoretic, Langlands--Shahidi, and modularity
results from the literature (Sections 2 and 8, used to assemble Theorems A--D
from these engines) remain outside this pure-Mathlib comparison.
-/

@[expose] public section

namespace AutomorphicGaloisIrredTarget

universe u

open scoped BigOperators Matrix

/-- Unified zero-custom-definition theorem establishing all five unconditional
pure-Mathlib mathematical engines of Sections 3--7 (Lemmas 4.1, 6.1, 6.2, 6.3,
7.1, and Eqs. (3.1), (4.1), (4.2), (4.4), (5.3), (5.4), (6.2), (6.3), (6.4),
(6.6), (6.7), (7.3)) of *Rank-3 Automorphic Galois Representations Are
Irreducible, Breaking the Rank-4 and Rank-5 Barrier*. -/
theorem automorphic_galois_irreducibility_core_engines :
    -- Pure-Mathlib local shorthands (zero custom declarations in environment)
    let vSingle : {G : Type u} → [CommGroup G] → G → MonoidAlgebra ℤ G :=
      fun g => MonoidAlgebra.single g (1 : ℤ)
    let vStd : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → MonoidAlgebra ℤ G :=
      fun r => ∑ i, vSingle (r i)
    let vDualTuple : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → (Fin n → G) :=
      fun r i => (r i)⁻¹
    let vDual : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → MonoidAlgebra ℤ G :=
      fun r => vStd (vDualTuple r)
    let vDet : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → G :=
      fun r => ∏ i, r i
    let vWedge2 : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → MonoidAlgebra ℤ G :=
      fun {_} [_] {n} r =>
        ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, vSingle (∏ i ∈ p, r i)
    let vWedge3 : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → MonoidAlgebra ℤ G :=
      fun {_} [_] {n} r =>
        ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, vSingle (∏ i ∈ p, r i)
    let vSym2 : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → MonoidAlgebra ℤ G :=
      fun {_} [_] {n} r =>
        ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then vSingle (r i * r j) else 0
    let vSym3 : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → MonoidAlgebra ℤ G :=
      fun {_} [_] {n} r =>
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i ≤ j ∧ j ≤ k then vSingle (r i * r j * r k) else 0
    let vEnd : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → MonoidAlgebra ℤ G :=
      fun r => vStd r * vDual r
    let vAd : {G : Type u} → [CommGroup G] → {n : ℕ} → (Fin n → G) → MonoidAlgebra ℤ G :=
      fun r => vEnd r - 1
    let vTwist : {G : Type u} → [CommGroup G] → G → MonoidAlgebra ℤ G → MonoidAlgebra ℤ G :=
      fun c x => vSingle c * x
    let kimExtSqTuple : {G : Type u} → [CommGroup G] → (Fin 4 → G) → G → Fin 6 → G :=
      fun r a =>
        ![r 0 * r 1 * a⁻¹, r 0 * r 2 * a⁻¹, r 0 * r 3 * a⁻¹,
          r 1 * r 2 * a⁻¹, r 1 * r 3 * a⁻¹, r 2 * r 3 * a⁻¹]
    let inHLattice : (Fin 5 → ℤ) × (Fin 2 → ℤ) → Prop :=
      fun v => (∑ i : Fin 5, v.1 i) = 2 * (∑ j : Fin 2, v.2 j)
    let e6SimpleCoroot : Fin 6 → (Fin 5 → ℤ) × (Fin 2 → ℤ) := fun
      | 0 => (![0, 0, 0, 0, 0], ![1, -1])
      | 1 => (![1, -1, 0, 0, 0], ![0, 0])
      | 2 => (![-1, -1, 0, 0, 0], ![-1, 0])
      | 3 => (![0, 1, -1, 0, 0], ![0, 0])
      | 4 => (![0, 0, 1, -1, 0], ![0, 0])
      | 5 => (![0, 0, 0, 1, -1], ![0, 0])
    let corootEval : (Fin 6 → ℤ) → (Fin 5 → ℤ) × (Fin 2 → ℤ) := fun c =>
      (fun i => ∑ k : Fin 6, c k * (e6SimpleCoroot k).1 i,
       fun j => ∑ k : Fin 6, c k * (e6SimpleCoroot k).2 j)
    let e6QuadForm : (Fin 6 → ℤ) → ℤ := fun c =>
      (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2 + (c 4) ^ 2 + (c 5) ^ 2
      - (c 0 * c 2 + c 2 * c 3 + c 3 * c 4 + c 4 * c 5 + c 1 * c 3)
    let e6PosCoroots : Finset (Fin 6 → ℤ) :=
      (Fintype.piFinset fun _ : Fin 6 => ({0, 1, 2, 3} : Finset ℤ)).filter fun c =>
        e6QuadForm c = 1
    let grade1Weights : Finset ((Fin 5 → ℤ) × (Fin 2 → ℤ)) :=
      ((Finset.univ : Finset (Fin 5)).powersetCard 2 ×ˢ (Finset.univ : Finset (Fin 2))).image
        fun p => (fun i => if i ∈ p.1 then (-1 : ℤ) else 0,
                  fun j => if j = p.2 then (-1 : ℤ) else 0)
    let grade2Weights : Finset ((Fin 5 → ℤ) × (Fin 2 → ℤ)) :=
      (Finset.univ : Finset (Fin 5)).image
        fun i0 => (fun i => if i = i0 then (0 : ℤ) else -1, fun _ => (-1 : ℤ))
    let pfaffian4 : {R : Type u} → [CommRing R] → Matrix (Fin 4) (Fin 4) R → R :=
      fun C => C 0 1 * C 2 3 - C 0 2 * C 1 3 + C 0 3 * C 1 2
    let isSkewSymm : {n : Type} → {R : Type u} → [Zero R] → [Neg R] → Matrix n n R → Prop :=
      fun C => Cᵀ = -C ∧ ∀ i, C i i = 0
    let cayleyMat : {n : Type} → [Fintype n] → [DecidableEq n] → {K : Type u} → [Field K] →
        Matrix n n K → Matrix n n K :=
      fun W => (1 - W) * (1 + W)⁻¹
    let charPolyRatioD : {K : Type u} → [Field K] → Polynomial K → K :=
      fun P => -(2 * (Polynomial.derivative P).eval 1) / P.eval (-1)
    let block14 : {R : Type u} → [Zero R] → R → Matrix (Fin 4) (Fin 4) R →
        Matrix (Fin 5) (Fin 5) R :=
      fun a W =>
        Matrix.of fun i j =>
          Fin.cases (Fin.cases a (fun _ => 0) j)
            (fun i' => Fin.cases 0 (fun j' => W i' j') j) i
    let sym4Poly : {R : Type u} → [CommRing R] → R → R → R :=
      fun u z => (u ^ 2 - 2 - z) * (z ^ 2 - 2 - u)
    let diagForm5 : {K : Type u} → [Field K] → (Fin 5 → K) → (Fin 5 → K) → K :=
      fun c x => ∑ i : Fin 5, c i * x i ^ 2
    let sameSquareClass : {K : Type u} → [Field K] → K → K → Prop :=
      fun {K} [_] a b => ∃ r : K, r ≠ 0 ∧ a = b * r ^ 2
    -- Part 1: Virtual-Multiset Identities & Order-at-1 Obstructions (Secs 3.1, 4.1--4.2, 5.2--5.3, 7.2)
    ((∀ {G : Type u} [CommGroup G] (B : Fin 2 → G),
        vStd (Fin.cons 1 B) - vTwist (vDet B) (vDual (Fin.cons 1 B)) = 1 - vSingle (vDet B)) ∧
      (∀ {G : Type u} [CommGroup G] (B : Fin 3 → G),
        vStd (Fin.cons 1 B) + vTwist (vDet B) (vDual (Fin.cons 1 B)) - vWedge2 (Fin.cons 1 B) =
          1 + vSingle (vDet B)) ∧
      (∀ {G : Type u} [CommGroup G] (B : Fin 4 → G),
        vWedge2 (Fin.cons 1 B) - vStd (Fin.cons 1 B) -
          vTwist (vDet B) (vWedge2 (vDualTuple (Fin.cons 1 B))) +
          vTwist (vDet B) (vDual (Fin.cons 1 B)) = vSingle (vDet B) - 1) ∧
      (∀ {G : Type u} [CommGroup G] (B : Fin 3 → G) (ord : MonoidAlgebra ℤ G →+ ℤ),
        ord (vStd (Fin.cons 1 B)) = 0 →
        ord (vTwist (vDet B) (vDual (Fin.cons 1 B))) = 0 →
        ord (vWedge2 (Fin.cons 1 B)) ≤ 0 →
        ord 1 = -1 →
        ord (vSingle (vDet B)) ≤ 0 →
        False) ∧
      (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (ψ : G),
        let R := Fin.append A (fun i => ψ * A i)
        let a := vDet A
        (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * vTwist (a * ψ)⁻¹ (vWedge2 R) - vEnd R =
          (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * (vSingle ψ + vSingle ψ⁻¹)) ∧
      (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (ψ : G) (ord : MonoidAlgebra ℤ G →+ ℤ),
        let R := Fin.append A (fun i => ψ * A i)
        let a := vDet A
        ord 1 = -1 →
        ord (vEnd R) = -1 →
        (∀ g : G, g ≠ 1 → ord (vSingle g) = 0) →
        (ψ ^ 2 ≠ 1 → ord (vTwist a⁻¹ (vWedge2 R)) = 0 ∧ ord (vTwist (a * ψ ^ 2)⁻¹ (vWedge2 R)) = 0) →
        -1 ≤ ord (vTwist (a * ψ)⁻¹ (vWedge2 R)) →
        -1 ≤ ord (vTwist a⁻¹ (vWedge2 R)) →
        -1 ≤ ord (vTwist (a * ψ ^ 2)⁻¹ (vWedge2 R)) →
        False) ∧
      (∀ {G : Type u} [CommGroup G] (A B : Fin 2 → G),
        let R := Fin.append A B
        let a := vDet A
        let b := vDet B
        let x := b * a⁻¹
        vTwist (b * (a ^ 2)⁻¹) (vSym2 R) +
          vTwist (b ^ 2 * a⁻¹) (vSym2 (vDualTuple R)) +
          (1 + vSingle (x ^ 2)) * vTwist a⁻¹ (vWedge2 R) -
          (vSingle x + vSingle (x ^ 2)) * vEnd R =
          (1 - vSingle x) * (1 - vSingle (x ^ 2))) ∧
      (∀ {G : Type u} [CommGroup G] (A B : Fin 2 → G) (a : G),
        vDet A = a → vDet B = a →
        let R := Fin.append A B
        let V := kimExtSqTuple R a
        vStd V = 2 • (1 : MonoidAlgebra ℤ G) + vTwist a⁻¹ (vStd A * vStd B) ∧
        1 + vWedge2 V = vEnd R ∧
        vWedge3 V = 2 • vTwist a⁻¹ (vSym2 R)) ∧
      (∀ {G : Type u} [CommGroup G] (A B : Fin 2 → G) (q : G),
        vDet A = q⁻¹ → vDet B = q →
        let R := Fin.cons 1 (Fin.append A B)
        vTwist (q ^ 3) (vSym2 R - vStd R + vSym2 (vDualTuple R) - vDual R) +
          (vSingle q + vSingle (q ^ 5)) * (vWedge2 R - vStd R) -
          (vSingle (q ^ 2) + vSingle (q ^ 4)) * (vEnd R - vStd R - vDual R) =
          (1 - vSingle q) * (1 - vSingle (q ^ 5))) ∧
      (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (c u : G),
        let B : Fin 3 → G := ![c, u, c ^ 2 * u⁻¹]
        let R := Fin.append A B
        let a := vDet A
        vWedge2 R - vTwist (a * c ^ 2) (vWedge2 (vDualTuple R)) -
          vTwist c (vStd R - vTwist a (vDual R)) = vSingle a - vSingle (c ^ 2)) ∧
      (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G),
        vStd A * vAd A = vStd A + vTwist (vDet A)⁻¹ (vSym3 A)) ∧
      (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (B : Fin 3 → G),
        let R := Fin.append A B
        let a := vDet A
        let b := vDet B
        let ν := a * b⁻¹
        vTwist ν (vDual A * vWedge2 R) - vTwist a (vWedge2 (vDualTuple R)) =
          -1 + vTwist ν (vAd A * vStd R) - vTwist b⁻¹ (vSym3 A)) ∧
      (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (B : Fin 3 → G) (ord : MonoidAlgebra ℤ G →+ ℤ),
        let R := Fin.append A B
        let a := vDet A
        let b := vDet B
        let ν := a * b⁻¹
        ord (vTwist ν (vDual A * vWedge2 R)) ≤ 0 →
        ord (vTwist a (vWedge2 (vDualTuple R))) = 0 →
        ord 1 = -1 →
        ord (vTwist ν (vAd A * vStd R)) = 0 →
        ord (vTwist b⁻¹ (vSym3 A)) ≤ 0 →
        False)) ∧
    -- Part 2: Type-E₆ Root Datum & Deleted-Node-3 Levi Grading 36 = 11 + 20 + 5 (Sec 7.1, Lemma 7.1)
    ((∀ k : Fin 6, inHLattice (e6SimpleCoroot k)) ∧
      (∀ v : (Fin 5 → ℤ) × (Fin 2 → ℤ), inHLattice v → ∃ c : Fin 6 → ℤ, corootEval c = v) ∧
      ((e6SimpleCoroot 2).2 0 - (e6SimpleCoroot 2).2 1 = -1 ∧
       (e6SimpleCoroot 2).1 0 - (e6SimpleCoroot 2).1 1 = 0 ∧
       (e6SimpleCoroot 2).1 1 - (e6SimpleCoroot 2).1 2 = -1 ∧
       (e6SimpleCoroot 2).1 2 - (e6SimpleCoroot 2).1 3 = 0 ∧
       (e6SimpleCoroot 2).1 3 - (e6SimpleCoroot 2).1 4 = 0) ∧
      (∀ c : Fin 6 → ℕ, e6QuadForm (fun i => (c i : ℤ)) = 1 → (fun i => (c i : ℤ)) ∈ e6PosCoroots) ∧
      e6PosCoroots.card = 36 ∧
      (e6PosCoroots.filter fun c => c 2 = 0).card = 11 ∧
      (e6PosCoroots.filter fun c => c 2 = 1).card = 20 ∧
      (e6PosCoroots.filter fun c => c 2 = 2).card = 5 ∧
      (e6PosCoroots.filter fun c => 3 ≤ c 2).card = 0 ∧
      (e6PosCoroots.filter fun c => c 2 = 1).image corootEval = grade1Weights ∧
      grade1Weights.card = 20 ∧
      (e6PosCoroots.filter fun c => c 2 = 2).image corootEval = grade2Weights ∧
      grade2Weights.card = 5 ∧
      (![1, 2, 2, 3, 2, 1] : Fin 6 → ℤ) ∈ e6PosCoroots ∧
      corootEval (![1, 2, 2, 3, 2, 1] : Fin 6 → ℤ) = (![0, -1, -1, -1, -1], ![-1, -1]) ∧
      Disjoint grade1Weights grade2Weights) ∧
    -- Part 3: 4×4 Pfaffian, Cayley Transform, Lemma 6.1 Galois Descent & Eq. (6.7) (Secs 6.2, 6.5)
    ((∀ {R : Type u} [CommRing R] (C : Matrix (Fin 4) (Fin 4) R),
        isSkewSymm C → C.det = pfaffian4 C ^ 2) ∧
      (∀ {R : Type u} [CommRing R] (U C : Matrix (Fin 4) (Fin 4) R),
        isSkewSymm C → pfaffian4 (U * C * Uᵀ) = U.det * pfaffian4 C) ∧
      (∀ {K : Type u} [Field K] (W : Matrix (Fin 4) (Fin 4) K),
        (2 : K) ≠ 0 → Wᵀ * W = 1 → (1 + W).det ≠ 0 → isSkewSymm (cayleyMat W)) ∧
      (∀ {K : Type u} [Field K] (W : Matrix (Fin 4) (Fin 4) K),
        (2 : K) ≠ 0 → (1 + W).det ≠ 0 →
        charPolyRatioD ((block14 (1 : K) W).charpoly) = (1 - W).det / (1 + W).det ∧
        (1 - W).det / (1 + W).det = (cayleyMat W).det) ∧
      (∀ {L : Type u} [Field L] (γ : L ≃+* L) (W_v W_w U : Matrix (Fin 4) (Fin 4) L),
        (2 : L) ≠ 0 →
        W_vᵀ * W_v = 1 → W_wᵀ * W_w = 1 → Uᵀ * U = 1 →
        (1 + W_v).det ≠ 0 → (1 + W_w).det ≠ 0 → (1 - W_w).det ≠ 0 →
        W_v.map γ = U * W_v * Uᵀ →
        W_w.map γ = U * W_w * Uᵀ →
        pfaffian4 (cayleyMat W_w) ≠ 0 ∧
        γ (pfaffian4 (cayleyMat W_v) / pfaffian4 (cayleyMat W_w)) =
          pfaffian4 (cayleyMat W_v) / pfaffian4 (cayleyMat W_w) ∧
        (pfaffian4 (cayleyMat W_v) / pfaffian4 (cayleyMat W_w)) ^ 2 =
          (cayleyMat W_v).det / (cayleyMat W_w).det) ∧
      (∀ {K : Type u} [Field K] (x1 x2 y1 y2 d t1 t2 e1 e2 : K),
        d ≠ 0 →
        x1 + x2 = t1 → x1 * x2 = d →
        y1 + y2 = t2 → y1 * y2 = d →
        e1 = t1 + t2 → e2 = 2 * d + t1 * t2 →
        (1 - x1⁻¹ * y1) * (1 - x1⁻¹ * y2) * (1 - x2⁻¹ * y1) * (1 - x2⁻¹ * y2) =
          (t1 - t2) ^ 2 / d ∧
        (1 + x1⁻¹ * y1) * (1 + x1⁻¹ * y2) * (1 + x2⁻¹ * y1) * (1 + x2⁻¹ * y2) =
          (t1 + t2) ^ 2 / d ∧
        (e1 ≠ 0 → (t1 - t2) ^ 2 / (t1 + t2) ^ 2 = (e1 ^ 2 - 4 * e2 + 8 * d) / e1 ^ 2) ∧
        (t1 ^ 2 + t2 ^ 2) / d = (e1 ^ 2 - 2 * e2 + 4 * d) / d ∧
        (e1 ≠ 0 → ((t1 ^ 2 / d - t2 ^ 2 / d) / (e1 ^ 2 / d)) ^ 2 =
          (e1 ^ 2 - 4 * e2 + 8 * d) / e1 ^ 2))) ∧
    -- Part 4: Sym⁴(SL₂) Exclusion, SO₅ Cayley Square Class & Five-Square Obstruction (Secs 6.1--6.2)
    ((∀ {K : Type u} [Field K] (x : K), x ≠ 0 → sym4Poly (x + x⁻¹) (x ^ 2 + (x ^ 2)⁻¹) = 0) ∧
      (∀ {R : Type u} [CommRing R] (u z : R),
        let s1 := u + z
        let s2 := u * z
        sym4Poly u z = s2 ^ 2 - s1 ^ 3 + 3 * s1 * s2 - 2 * s1 ^ 2 + 5 * s2 + 2 * s1 + 4) ∧
      ((((5 : ℚ) / 2) ^ 2 - 2 - (10 : ℚ) / 3) * (((10 : ℚ) / 3) ^ 2 - 2 - (5 : ℚ) / 2) ≠ 0) ∧
      (∀ {K : Type u} [Field K] (q0 : K) (Q_H B : Matrix (Fin 4) (Fin 4) K),
        (2 : K) ≠ 0 → q0 ≠ 0 → Q_Hᵀ = Q_H → Q_H.det ≠ 0 →
        isSkewSymm B → B.det ≠ 0 → (1 + Q_H⁻¹ * B).det ≠ 0 →
        let Q := block14 q0 Q_H
        let X := block14 (0 : K) (Q_H⁻¹ * B)
        let g := cayleyMat X
        gᵀ * Q * g = Q ∧
        g.det = 1 ∧
        g = block14 (1 : K) (cayleyMat (Q_H⁻¹ * B)) ∧
        (1 + cayleyMat (Q_H⁻¹ * B)).det ≠ 0 ∧
        charPolyRatioD g.charpoly = B.det / Q_H.det ∧
        sameSquareClass (charPolyRatioD g.charpoly) (Q.det / q0)) ∧
      (∀ {K : Type u} [Field K] [CharZero K] (c : Fin 5 → K),
        (∀ i, c i ≠ 0) →
        (∀ x : Fin 5 → K, diagForm5 c x ≠ 0 → sameSquareClass (diagForm5 c x) (c 0)) →
        ∀ n : ℕ, 0 < n → ∃ r : K, (n : K) = r ^ 2) ∧
      (∀ {K : Type u} [Field K] [CharZero K] (c : Fin 5 → K),
        (∀ i, c i ≠ 0) →
        (∀ x : Fin 5 → K, diagForm5 c x ≠ 0 → sameSquareClass (diagForm5 c x) (c 0)) →
        (∃ i : K, i ^ 2 = -1) →
        ∀ a : K, a ≠ 0 → ∃ r : K, a = r ^ 2)) ∧
    -- Part 5: Kummer Split-Prime Union Bound & Exact Eq. (6.6) Cycle-Product Counting (Secs 6.3--6.4)
    ((∀ {G Ω : Type u} [Group G] [Fintype G] [Fintype Ω] (s : ℕ)
        (φ : Ω → (G →* Multiplicative (Fin s → ZMod 2))),
        Fintype.card Ω < 2 ^ s →
        (∀ τ : Ω, Function.Surjective (φ τ)) →
        ∃ g : G, ∀ τ : Ω, φ τ g ≠ 1) ∧
      (∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (C : Finset Ω) (N : ℕ),
        C.Nonempty →
        (Finset.univ.filter fun ε : Ω × Fin N → ZMod 2 =>
          ∀ i : Fin N, ∑ ρ ∈ C, ε (ρ, i) = 0).card =
          2 ^ ((Fintype.card Ω - 1) * N)) ∧
      (∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω) (N : ℕ),
        (Finset.univ.filter fun ε : Ω × Fin N → ZMod 2 =>
          ∃ τ : Ω, ∀ i : Fin N,
            ∑ ρ ∈ (Finset.univ.image fun k : Fin (Fintype.card Ω) => (σ ^ (k : ℕ)) τ),
              ε (ρ, i) = 0).card ≤
          Fintype.card Ω * 2 ^ ((Fintype.card Ω - 1) * N))) := by
  sorry

end AutomorphicGaloisIrredTarget
