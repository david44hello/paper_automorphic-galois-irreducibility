/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Core Pure-Mathlib Definitions for Automorphic Galois Irreducibility (Ranks 3--5)

Pure Mathlib `v4.35.0` definitions backing the formalization of:
*Rank-3 Automorphic Galois Representations Are Irreducible, Breaking the Rank-4 and Rank-5 Barrier*
(v1.02).

Contents:
1. Virtual-multiset ring `VList G := MonoidAlgebra ℤ G`, Frobenius root constructions
   (`vStd`, `vDual`, `vDet`, `vWedge2`, `vWedge3`, `vSym2`, `vSym3`, `vEnd`, `vAd`, `vTwist`),
   and meromorphic order-at-1 homomorphisms `OrdHom G`.
2. Type-`E₆` root datum and Levi cocharacter lattice `HVec`, Cartan matrix, quadratic form
   `e6QuadForm`, and explicit Grade 1 / Grade 2 weight sets (`§7.1`).
3. Explicit `4 × 4` Pfaffian `pfaffian4`, Cayley transform `cayleyMat`, rational invariant
   `charPolyRatioD`, `1 ⊕ 4` block matrix `block14`, `Sym⁴(SL₂)` closed polynomial `sym4Poly`,
   and `5`-variable diagonal quadratic forms `diagForm5` (`§6.1`--`§6.5`).
4. Kummer sign-matrix spaces and cycle-product passing predicates (`§6.3`--`§6.4`).
5. Partition classifications for ranks `3`, `4`, and `5` (`§3`--`§5`).
-/

@[expose] public section

namespace AutomorphicGaloisIrred

open scoped BigOperators Matrix

/-! ### Section 1: Virtual-Multiset Ring and Order-at-1 Homomorphisms (§2.3, §3--§5, §7) -/

/-- Virtual multiset ring `ℤ[G]` of Frobenius roots in a commutative group `G`. -/
abbrev VList (G : Type*) [CommGroup G] := MonoidAlgebra ℤ G

/-- Singleton virtual multiset corresponding to a single root `g : G`. -/
noncomputable def vSingle {G : Type*} [CommGroup G] (g : G) : VList G :=
  MonoidAlgebra.single g (1 : ℤ)

/-- Standard virtual multiset `∑ i, [r i]` of an `n`-tuple of roots. -/
noncomputable def vStd {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : VList G :=
  ∑ i : Fin n, vSingle (r i)

/-- Reciprocal (dual) tuple `i ↦ (r i)⁻¹`. -/
def vDualTuple {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : Fin n → G :=
  fun i => (r i)⁻¹

/-- Dual virtual multiset `R^\vee = ∑ i, [(r i)⁻¹]`. -/
noncomputable def vDual {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : VList G :=
  vStd (vDualTuple r)

/-- Determinant `∏ i, r i` of a tuple of roots. -/
def vDet {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : G :=
  ∏ i : Fin n, r i

/-- Exterior square `∧² R = ∑_{S ⊆ Fin n, |S|=2} [∏_{i ∈ S} r i]`. -/
noncomputable def vWedge2 {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : VList G :=
  ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, vSingle (∏ i ∈ p, r i)

/-- Exterior cube `∧³ R = ∑_{S ⊆ Fin n, |S|=3} [∏_{i ∈ S} r i]`. -/
noncomputable def vWedge3 {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : VList G :=
  ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, vSingle (∏ i ∈ p, r i)

/-- Symmetric square `Sym² R = ∑_{i ≤ j} [r i * r j]`. -/
noncomputable def vSym2 {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : VList G :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then vSingle (r i * r j) else 0

/-- Symmetric cube `Sym³ R = ∑_{i ≤ j ≤ k} [r i * r j * r k]`. -/
noncomputable def vSym3 {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : VList G :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i ≤ j ∧ j ≤ k then vSingle (r i * r j * r k) else 0

/-- Endomorphism virtual multiset `End R = R * R^\vee`. -/
noncomputable def vEnd {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : VList G :=
  vStd r * vDual r

/-- Traceless adjoint virtual multiset `Ad R = End R - 1`. -/
noncomputable def vAd {G : Type*} [CommGroup G] {n : ℕ} (r : Fin n → G) : VList G :=
  vEnd r - 1

/-- Twist of a virtual multiset by a scalar root `c : G`. -/
noncomputable def vTwist {G : Type*} [CommGroup G] (c : G) (x : VList G) : VList G :=
  vSingle c * x

/-- Twist of a root tuple by a scalar `c : G`. -/
def twistTuple {G : Type*} [CommGroup G] {n : ℕ} (c : G) (r : Fin n → G) : Fin n → G :=
  fun i => c * r i

/-- Prepend a single root `c` to an `n`-tuple (`1 + B` decompositions). -/
def concat1 {G : Type*} {n : ℕ} (c : G) (r : Fin n → G) : Fin (n + 1) → G :=
  Fin.cons c r

/-- Direct sum of two rank-`2` root tuples (`A + B` in rank `4`). -/
def concat22 {G : Type*} (a b : Fin 2 → G) : Fin 4 → G :=
  Fin.append a b

/-- Direct sum of a rank-`2` and a rank-`3` root tuple (`A + B` in rank `5`). -/
def concat23 {G : Type*} (a : Fin 2 → G) (b : Fin 3 → G) : Fin 5 → G :=
  Fin.append a b

/-- Direct sum of a line and two planes (`1 + A + B` in rank `5`). -/
def concat122 {G : Type*} (c : G) (a b : Fin 2 → G) : Fin 5 → G :=
  Fin.cons c (Fin.append a b)

/-- Explicit `6`-tuple of roots for Kim's normalized exterior square `V = ∧² R / a`
attached to a rank-`4` tuple `r : Fin 4 → G` and multiplier `a : G`. -/
def kimExtSqTuple {G : Type*} [CommGroup G] (r : Fin 4 → G) (a : G) : Fin 6 → G :=
  ![r 0 * r 1 * a⁻¹, r 0 * r 2 * a⁻¹, r 0 * r 3 * a⁻¹,
    r 1 * r 2 * a⁻¹, r 1 * r 3 * a⁻¹, r 2 * r 3 * a⁻¹]

/-- Meromorphic order-at-`s = 1` homomorphism `VList G →+ ℤ`.
In this additive convention, a simple pole of an Euler product has order `-1`,
a unit at `1` has order `0`, and nonvanishing at `1` means order `≤ 0`. -/
abbrev OrdHom (G : Type*) [CommGroup G] := VList G →+ ℤ

/-! ### Section 2: Type-`E₆` Root System and Levi Cocharacter Lattice (§7.1) -/

/-- Ambient cocharacter lattice `ℤ⁵ × ℤ²` of `GL₅ × GL₂`. -/
abbrev HVec := (Fin 5 → ℤ) × (Fin 2 → ℤ)

/-- Cocharacter sublattice `L_H = {(x, y) ∈ ℤ⁵ × ℤ² : ∑ x_i = 2 ∑ y_j}`
of the Levi `H = {(g, h) ∈ GL₅ × GL₂ : det g = (det h)²}`. -/
def inHLattice (v : HVec) : Prop :=
  (∑ i : Fin 5, v.1 i) = 2 * (∑ j : Fin 2, v.2 j)

/-- Bourbaki-numbered simple coroots of `E₆` (indices `0..5` correspond to nodes `1..6`,
with chain `1-3-4-5-6` and node `2` attached to `4`; node `3` is index `2`) embedded into `L_H`. -/
def e6SimpleCoroot : Fin 6 → HVec
  | 0 => (![0, 0, 0, 0, 0], ![1, -1])       -- α₁∨ (A₁)
  | 1 => (![1, -1, 0, 0, 0], ![0, 0])       -- α₂∨ (A₄)
  | 2 => (![-1, -1, 0, 0, 0], ![-1, 0])     -- α₃∨ (deleted node)
  | 3 => (![0, 1, -1, 0, 0], ![0, 0])       -- α₄∨ (A₄)
  | 4 => (![0, 0, 1, -1, 0], ![0, 0])       -- α₅∨ (A₄)
  | 5 => (![0, 0, 0, 1, -1], ![0, 0])       -- α₆∨ (A₄)

/-- Bourbaki Cartan matrix of type `E₆` (`0..5` = nodes `1..6`). -/
def e6Cartan (i j : Fin 6) : ℤ :=
  if i = j then 2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
          (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
          (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1
  else 0

/-- Retained simple roots `α₁, α₂, α₄, α₅, α₆` as linear functionals on `HVec`. -/
def retainedRootPairing : Fin 5 → HVec → ℤ
  | 0, v => v.2 0 - v.2 1  -- α₁
  | 1, v => v.1 0 - v.1 1  -- α₂
  | 2, v => v.1 1 - v.1 2  -- α₄
  | 3, v => v.1 2 - v.1 3  -- α₅
  | 4, v => v.1 3 - v.1 4  -- α₆

/-- Integer linear combination of the six `E₆` simple coroots in `HVec`. -/
def corootEval (c : Fin 6 → ℤ) : HVec :=
  (fun i => ∑ k : Fin 6, c k * (e6SimpleCoroot k).1 i,
   fun j => ∑ k : Fin 6, c k * (e6SimpleCoroot k).2 j)

/-- Half-Cartan quadratic form `q_{E₆}(c) = ½ cᵀ C_{E₆} c` on `ℤ⁶`.
Since `E₆` is simply laced, a nonnegative vector `c : Fin 6 → ℕ` is a positive coroot
iff `e6QuadForm (fun i => (c i : ℤ)) = 1`. -/
def e6QuadForm (c : Fin 6 → ℤ) : ℤ :=
  (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 + (c 3) ^ 2 + (c 4) ^ 2 + (c 5) ^ 2
  - (c 0 * c 2 + c 2 * c 3 + c 3 * c 4 + c 4 * c 5 + c 1 * c 3)

/-- Bounding box `{0..3}⁶` for positive `E₆` coroot coefficient tuples. -/
def e6Box : Finset (Fin 6 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 6 => ({0, 1, 2, 3} : Finset ℤ))

/-- Finite set of positive `E₆` coroots (coefficient tuples in `e6Box` with `e6QuadForm c = 1`). -/
def e6PosCoroots : Finset (Fin 6 → ℤ) :=
  e6Box.filter fun c => e6QuadForm c = 1

/-- Grade-`1` weights of `∧²(g^\vee) ⊗ h^\vee` in `HVec` (`20` weights). -/
def grade1Weights : Finset HVec :=
  ((Finset.univ : Finset (Fin 5)).powersetCard 2 ×ˢ (Finset.univ : Finset (Fin 2))).image
    fun p => (fun i => if i ∈ p.1 then (-1 : ℤ) else 0,
              fun j => if j = p.2 then (-1 : ℤ) else 0)

/-- Grade-`2` weights of `∧⁴(g^\vee) ⊗ (det h)⁻¹` in `HVec` (`5` weights). -/
def grade2Weights : Finset HVec :=
  (Finset.univ : Finset (Fin 5)).image
    fun i0 => (fun i => if i = i0 then (0 : ℤ) else -1, fun _ => (-1 : ℤ))

/-- Highest coroot coefficient tuple `(1, 2, 2, 3, 2, 1)` of type `E₆`. -/
def e6HighestCoroot : Fin 6 → ℤ := ![1, 2, 2, 3, 2, 1]

/-! ### Section 3: Pfaffian, Cayley Transform, `D(g)`, and `SO₅` (§6.1--§6.5) -/

/-- Explicit `4 × 4` Pfaffian `Pf(C) = C₀₁ C₂₃ - C₀₂ C₁₃ + C₀₃ C₁₂`. -/
def pfaffian4 {R : Type*} [CommRing R] (C : Matrix (Fin 4) (Fin 4) R) : R :=
  C 0 1 * C 2 3 - C 0 2 * C 1 3 + C 0 3 * C 1 2

/-- Alternating skew-symmetry predicate `Cᵀ = -C ∧ ∀ i, C i i = 0` (exact in all characteristics). -/
def isSkewSymm {n : Type*} {R : Type*} [Zero R] [Neg R] (C : Matrix n n R) : Prop :=
  Cᵀ = -C ∧ ∀ i, C i i = 0

/-- Orthogonality predicate `Wᵀ * W = 1` for the standard bilinear form. -/
def isOrthogonal {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (W : Matrix n n R) : Prop :=
  Wᵀ * W = 1

/-- Orthogonality with respect to a symmetric matrix `Q`: `gᵀ * Q * g = Q`. -/
def isQOrthogonal {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (Q g : Matrix n n R) : Prop :=
  gᵀ * Q * g = Q

/-- Cayley transform `(I - W)(I + W)⁻¹`. -/
noncomputable def cayleyMat {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
    (W : Matrix n n K) : Matrix n n K :=
  (1 - W) * (1 + W)⁻¹

/-- Rational invariant `D(P) = -2 P'(1) / P(-1)` of Eq. (6.3). -/
noncomputable def charPolyRatioD {K : Type*} [Field K] (P : Polynomial K) : K :=
  -(2 * (Polynomial.derivative P).eval 1) / P.eval (-1)

/-- Block-diagonal `1 ⊕ 4` matrix `diag(a, W)` on `Fin 5`. -/
def block14 {R : Type*} [Zero R] (a : R) (W : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases a (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => W i' j') j) i

/-- Closed polynomial `(u² - 2 - z)(z² - 2 - u)` of Eq. (6.2) cutting out `Sym⁴(SL₂)`. -/
def sym4Poly {R : Type*} [CommRing R] (u z : R) : R :=
  (u ^ 2 - 2 - z) * (z ^ 2 - 2 - u)

/-- Symmetric expression of `sym4Poly u z` in `s₁ = u + z` and `s₂ = u * z`. -/
def sym4SymmetricPoly {R : Type*} [CommRing R] (s1 s2 : R) : R :=
  s2 ^ 2 - s1 ^ 3 + 3 * s1 * s2 - 2 * s1 ^ 2 + 5 * s2 + 2 * s1 + 4

/-- `5`-variable diagonal quadratic form `∑ i, c i * (x i)²`. -/
def diagForm5 {K : Type*} [Field K] (c x : Fin 5 → K) : K :=
  ∑ i : Fin 5, c i * x i ^ 2

/-- Square-class equivalence `∃ r ≠ 0, a = b * r²` in a field `K`. -/
def sameSquareClass {K : Type*} [Field K] (a b : K) : Prop :=
  ∃ r : K, r ≠ 0 ∧ a = b * r ^ 2

/-! ### Section 4: Kummer Sign Spaces and Cycle-Product Passing (§6.3--§6.4) -/

/-- Sign matrix `ε : Ω × Fin N → ZMod 2` encoding `±1` signs in Eq. (6.6). -/
abbrev SignMatrix (Ω : Type*) (N : ℕ) := Ω × Fin N → ZMod 2

/-- Predicate that a subset `C ⊆ Ω` passes all `N` Kummer tests of Eq. (6.6). -/
def subsetPasses {Ω : Type*} (C : Finset Ω) {N : ℕ} (ε : SignMatrix Ω N) : Prop :=
  ∀ i : Fin N, ∑ ρ ∈ C, ε (ρ, i) = 0

instance instDecidableSubsetPasses {Ω : Type*} (C : Finset Ω) {N : ℕ} (ε : SignMatrix Ω N) :
    Decidable (subsetPasses C ε) :=
  inferInstanceAs (Decidable (∀ i : Fin N, ∑ ρ ∈ C, ε (ρ, i) = 0))

/-- Cycle (orbit) of `τ` under a permutation `σ : Equiv.Perm Ω`. -/
def permCycle {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω) (τ : Ω) : Finset Ω :=
  Finset.univ.image fun k : Fin (Fintype.card Ω) => (σ ^ (k : ℕ)) τ

/-- Predicate that some cycle of `σ` passes all `N` Kummer tests of Eq. (6.6). -/
def someCyclePasses {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω) {N : ℕ}
    (ε : SignMatrix Ω N) : Prop :=
  ∃ τ : Ω, subsetPasses (permCycle σ τ) ε

instance instDecidableSomeCyclePasses {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (σ : Equiv.Perm Ω) {N : ℕ} (ε : SignMatrix Ω N) :
    Decidable (someCyclePasses σ ε) :=
  inferInstanceAs (Decidable (∃ τ : Ω, subsetPasses (permCycle σ τ) ε))

/-! ### Section 5: Partition Classifications for Ranks 3, 4, and 5 (§3--§5) -/

/-- Integer partitions of rank `3`. -/
inductive Partition3
  | irred3
  | linePlane12
  | threeLines111
  deriving DecidableEq, Repr

/-- Integer partitions of rank `4`. -/
inductive Partition4
  | irred4
  | twoPlanes22
  | lineTriple13
  | twoLinesPlane112
  | fourLines1111
  deriving DecidableEq, Repr

/-- Integer partitions of rank `5`. -/
inductive Partition5
  | irred5
  | lineFour14
  | planeTriple23
  | lineTwoPlanes122
  | twoLinesTriple113
  | threeLinesPlane1112
  | fiveLines11111
  deriving DecidableEq, Repr

/-- Ordinary essential self-duality type in rank `4`. -/
inductive MultType4
  | symplectic
  | orthogonal
  | noOESD
  deriving DecidableEq, Repr

/-- Does a rank-`3` partition contain a `1`-dimensional summand? -/
def Partition3.hasLine : Partition3 → Bool
  | .irred3 => false
  | .linePlane12 => true
  | .threeLines111 => true

/-- Does a rank-`4` partition contain a `1`-dimensional summand? -/
def Partition4.hasLine : Partition4 → Bool
  | .irred4 => false
  | .twoPlanes22 => false
  | .lineTriple13 => true
  | .twoLinesPlane112 => true
  | .fourLines1111 => true

/-- Does a rank-`5` partition contain at least two `1`-dimensional summands? -/
def Partition5.hasTwoLines : Partition5 → Bool
  | .irred5 => false
  | .lineFour14 => false
  | .planeTriple23 => false
  | .lineTwoPlanes122 => false
  | .twoLinesTriple113 => true
  | .threeLinesPlane1112 => true
  | .fiveLines11111 => true

end AutomorphicGaloisIrred
