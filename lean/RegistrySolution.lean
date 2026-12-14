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
import AutomorphicGaloisIrred

/-! # Solution Module for Automorphic Galois Irreducibility Core Engines

Proves `AutomorphicGaloisIrredTarget.automorphic_galois_irreducibility_core_engines`
from the unconditional pure-Mathlib `AutomorphicGaloisIrred` library (`Core`,
`VirtualMultisets`, `TypeE6Levi`, `PfaffianObstruction`, `SO5QuadraticEngine`,
and `KummerDensity`) using only Lean's three standard axioms.
-/

@[expose] public section

namespace AutomorphicGaloisIrredTarget

universe u

open scoped BigOperators Matrix

/-- Proof of the unified zero-custom-definition theorem for all five unconditional
pure-Mathlib engines of Sections 3--7. -/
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h31 := @AutomorphicGaloisIrred.eq_3_1_complementary_exterior_and_rank4_no_line.{u}
    have h41 := @AutomorphicGaloisIrred.lem_4_1_and_eq_4_2_rank4_determinant_identities.{u}
    have h44 := @AutomorphicGaloisIrred.eq_4_4_kim_exterior_and_rank5_identities.{u}
    have h73 := @AutomorphicGaloisIrred.eq_7_3_e6_triple_cancellation_and_order_contradiction.{u}
    exact ⟨h31.1, h31.2.1, h31.2.2.1, h31.2.2.2,
      h41.1, h41.2.1, h41.2.2,
      h44.1, h44.2.1, h44.2.2,
      h73.1, h73.2.1, h73.2.2⟩
  · exact AutomorphicGaloisIrred.type_e6_levi_root_grading
  · have hpf := @AutomorphicGaloisIrred.pfaffian4_det_congruence_and_cayley_formula.{u}
    exact ⟨hpf.1, hpf.2.1, hpf.2.2.1, hpf.2.2.2,
      @AutomorphicGaloisIrred.lem_6_1_pfaffian_ratio_galois_descent.{u},
      @AutomorphicGaloisIrred.eq_6_7_two_plane_pfaffian_and_adjoint_square_root.{u}⟩
  · have h62 := @AutomorphicGaloisIrred.eq_6_2_sym4_closed_and_so5_cayley_square_class.{u}
    have h5s := @AutomorphicGaloisIrred.five_square_form_two_square_classes.{u}
    refine ⟨h62.1, h62.2.1, h62.2.2.1, h62.2.2.2, h5s.1, ?_⟩
    intro K _ _ c hc hconst hi
    exact (h5s.2 c hc hconst hi).2
  · have hkd := @AutomorphicGaloisIrred.kummer_split_prime_and_eq_6_6_density_zero.{u}
    exact ⟨hkd.1, hkd.2.1, hkd.2.2.1⟩

end AutomorphicGaloisIrredTarget
