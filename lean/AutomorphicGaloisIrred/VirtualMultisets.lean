/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import AutomorphicGaloisIrred.Core
import Mathlib.Tactic

/-!
# Virtual-Multiset Identities and Order-at-1 Obstructions (§3.1, §4.1--§4.2, §5.2--§5.3, §7.2)

Unconditional pure-Mathlib proofs of all seven virtual-multiset cancellation identities in
`VList G := MonoidAlgebra ℤ G` and their meromorphic order-at-`s = 1` contradictions:
- Eq. (3.1): complementary exterior powers in ranks `3`, `4`, `5` and rank-`4` line exclusion;
- Eq. (4.1) & Lemma 4.1: equal-twist plane cancellation and all-case order obstruction;
- Eq. (4.2): rank-`4` equal-determinant identity;
- Eq. (4.4): Kim exterior-square and exterior-cube identities;
- Eq. (5.3): rank-`5` `1 + 2 + 2` cancellation identity;
- Eq. (5.4): rank-`5` `2 + 3` self-dual triple identity;
- Eq. (7.3): type-`E₆` complementary triple cancellation and order-at-`1` contradiction.
-/

@[expose] public section

namespace AutomorphicGaloisIrred

universe u

open scoped BigOperators

/-- Decision procedure for identities in a multiplicative `CommGroup` via `Additive` + `abel`. -/
local macro "cgroup" : tactic =>
  `(tactic| (apply Additive.ofMul.injective;
             simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one];
             abel))

section Helpers

variable {G : Type u} [CommGroup G]

private lemma vSingle_one : vSingle (1 : G) = 1 := rfl

private lemma vSingle_mul (x y : G) : vSingle (x * y) = vSingle x * vSingle y := by
  simp [vSingle, MonoidAlgebra.single_mul_single]

private lemma vSingle_pow (x : G) (n : ℕ) : vSingle (x ^ n) = (vSingle x) ^ n := by
  induction n with
  | zero => simp [vSingle_one]
  | succ n ih => rw [pow_succ, pow_succ, vSingle_mul, ih]

private lemma vSingle_mul_inv (x : G) : vSingle x * vSingle x⁻¹ = 1 := by
  rw [← vSingle_mul, mul_inv_cancel, vSingle_one]

private lemma vSingle_inv_mul (x : G) : vSingle x⁻¹ * vSingle x = 1 := by
  rw [← vSingle_mul, inv_mul_cancel, vSingle_one]

private lemma eq_of_vSingle_mul_eq (u : G) {x y : VList G}
    (h : vSingle u * x = vSingle u * y) : x = y := by
  have h' := congrArg (vSingle u⁻¹ * ·) h
  simpa only [← mul_assoc, vSingle_inv_mul, one_mul] using h'

private lemma vStd_fin2 (r : Fin 2 → G) :
    vStd r = vSingle (r 0) + vSingle (r 1) := by
  simp [vStd, Fin.sum_univ_two]

private lemma vStd_fin3 (r : Fin 3 → G) :
    vStd r = vSingle (r 0) + vSingle (r 1) + vSingle (r 2) := by
  simp [vStd, Fin.sum_univ_three]

private lemma vStd_fin4 (r : Fin 4 → G) :
    vStd r = vSingle (r 0) + vSingle (r 1) + vSingle (r 2) + vSingle (r 3) := by
  simp [vStd, Fin.sum_univ_four]

private lemma vStd_fin5 (r : Fin 5 → G) :
    vStd r = vSingle (r 0) + vSingle (r 1) + vSingle (r 2) + vSingle (r 3) + vSingle (r 4) := by
  simp [vStd, Fin.sum_univ_five]

private lemma vStd_fin6 (r : Fin 6 → G) :
    vStd r = vSingle (r 0) + vSingle (r 1) + vSingle (r 2) + vSingle (r 3) +
      vSingle (r 4) + vSingle (r 5) := by
  simp [vStd, Fin.sum_univ_six]

private lemma vDet_fin2 (r : Fin 2 → G) : vDet r = r 0 * r 1 := by
  simp [vDet, Fin.prod_univ_two]

private lemma vDet_fin3 (r : Fin 3 → G) : vDet r = r 0 * r 1 * r 2 := by
  simp [vDet, Fin.prod_univ_three]

private lemma vDet_fin4 (r : Fin 4 → G) : vDet r = r 0 * r 1 * r 2 * r 3 := by
  simp [vDet, Fin.prod_univ_four]

private lemma powersetCard2_fin4 :
    ((Finset.univ : Finset (Fin 4)).powersetCard 2) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide

private lemma powersetCard2_fin5 :
    ((Finset.univ : Finset (Fin 5)).powersetCard 2) =
      {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} := by
  decide

private lemma powersetCard2_fin6 :
    ((Finset.univ : Finset (Fin 6)).powersetCard 2) =
      {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5},
       {1, 2}, {1, 3}, {1, 4}, {1, 5},
       {2, 3}, {2, 4}, {2, 5},
       {3, 4}, {3, 5},
       {4, 5}} := by decide

private lemma powersetCard3_fin6 :
    ((Finset.univ : Finset (Fin 6)).powersetCard 3) =
      {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3},
       {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5},
       {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5},
       {1, 4, 5}, {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}} := by decide

private lemma vWedge2_fin4 (r : Fin 4 → G) :
    vWedge2 r =
      vSingle (r 0 * r 1) + vSingle (r 0 * r 2) + vSingle (r 0 * r 3) +
      vSingle (r 1 * r 2) + vSingle (r 1 * r 3) + vSingle (r 2 * r 3) := by
  unfold vWedge2
  rw [powersetCard2_fin4]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  ring

private lemma vWedge2_fin5 (r : Fin 5 → G) :
    vWedge2 r =
      vSingle (r 0 * r 1) + vSingle (r 0 * r 2) + vSingle (r 0 * r 3) + vSingle (r 0 * r 4) +
      vSingle (r 1 * r 2) + vSingle (r 1 * r 3) + vSingle (r 1 * r 4) +
      vSingle (r 2 * r 3) + vSingle (r 2 * r 4) + vSingle (r 3 * r 4) := by
  unfold vWedge2
  rw [powersetCard2_fin5]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  ring

private lemma vWedge2_fin6 (r : Fin 6 → G) :
    vWedge2 r =
      vSingle (r 0 * r 1) + vSingle (r 0 * r 2) + vSingle (r 0 * r 3) + vSingle (r 0 * r 4) + vSingle (r 0 * r 5) +
      vSingle (r 1 * r 2) + vSingle (r 1 * r 3) + vSingle (r 1 * r 4) + vSingle (r 1 * r 5) +
      vSingle (r 2 * r 3) + vSingle (r 2 * r 4) + vSingle (r 2 * r 5) +
      vSingle (r 3 * r 4) + vSingle (r 3 * r 5) +
      vSingle (r 4 * r 5) := by
  unfold vWedge2
  rw [powersetCard2_fin6]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  ring

private lemma vWedge3_fin6 (r : Fin 6 → G) :
    vWedge3 r =
      vSingle (r 0 * (r 1 * r 2)) + vSingle (r 0 * (r 1 * r 3)) + vSingle (r 0 * (r 1 * r 4)) +
      vSingle (r 0 * (r 1 * r 5)) + vSingle (r 0 * (r 2 * r 3)) + vSingle (r 0 * (r 2 * r 4)) +
      vSingle (r 0 * (r 2 * r 5)) + vSingle (r 0 * (r 3 * r 4)) + vSingle (r 0 * (r 3 * r 5)) +
      vSingle (r 0 * (r 4 * r 5)) + vSingle (r 1 * (r 2 * r 3)) + vSingle (r 1 * (r 2 * r 4)) +
      vSingle (r 1 * (r 2 * r 5)) + vSingle (r 1 * (r 3 * r 4)) + vSingle (r 1 * (r 3 * r 5)) +
      vSingle (r 1 * (r 4 * r 5)) + vSingle (r 2 * (r 3 * r 4)) + vSingle (r 2 * (r 3 * r 5)) +
      vSingle (r 2 * (r 4 * r 5)) + vSingle (r 3 * (r 4 * r 5)) := by
  unfold vWedge3
  rw [powersetCard3_fin6]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  ring

private lemma vSym2_fin4 (r : Fin 4 → G) :
    vSym2 r =
      vSingle (r 0 * r 0) + vSingle (r 0 * r 1) + vSingle (r 0 * r 2) + vSingle (r 0 * r 3) +
      vSingle (r 1 * r 1) + vSingle (r 1 * r 2) + vSingle (r 1 * r 3) +
      vSingle (r 2 * r 2) + vSingle (r 2 * r 3) + vSingle (r 3 * r 3) := by
  simp [vSym2, Fin.sum_univ_four]
  ring

private lemma vSym2_fin5 (r : Fin 5 → G) :
    vSym2 r =
      vSingle (r 0 * r 0) + vSingle (r 0 * r 1) + vSingle (r 0 * r 2) + vSingle (r 0 * r 3) + vSingle (r 0 * r 4) +
      vSingle (r 1 * r 1) + vSingle (r 1 * r 2) + vSingle (r 1 * r 3) + vSingle (r 1 * r 4) +
      vSingle (r 2 * r 2) + vSingle (r 2 * r 3) + vSingle (r 2 * r 4) +
      vSingle (r 3 * r 3) + vSingle (r 3 * r 4) + vSingle (r 4 * r 4) := by
  simp [vSym2, Fin.sum_univ_five]
  ring

private lemma vSym3_fin2 (r : Fin 2 → G) :
    vSym3 r =
      vSingle (r 0 * r 0 * r 0) + vSingle (r 0 * r 0 * r 1) +
      vSingle (r 0 * r 1 * r 1) + vSingle (r 1 * r 1 * r 1) := by
  simp [vSym3, Fin.sum_univ_two]

omit [CommGroup G] in
private lemma concat1_fin2 (c : G) (B : Fin 2 → G) :
    concat1 c B 0 = c ∧ concat1 c B 1 = B 0 ∧ concat1 c B 2 = B 1 :=
  ⟨rfl, rfl, rfl⟩

omit [CommGroup G] in
private lemma concat1_fin3 (c : G) (B : Fin 3 → G) :
    concat1 c B 0 = c ∧ concat1 c B 1 = B 0 ∧ concat1 c B 2 = B 1 ∧ concat1 c B 3 = B 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [CommGroup G] in
private lemma concat1_fin4 (c : G) (B : Fin 4 → G) :
    concat1 c B 0 = c ∧ concat1 c B 1 = B 0 ∧ concat1 c B 2 = B 1 ∧
      concat1 c B 3 = B 2 ∧ concat1 c B 4 = B 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [CommGroup G] in
private lemma concat22_eval (A B : Fin 2 → G) :
    concat22 A B 0 = A 0 ∧ concat22 A B 1 = A 1 ∧
      concat22 A B 2 = B 0 ∧ concat22 A B 3 = B 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [CommGroup G] in
private lemma concat23_eval (A : Fin 2 → G) (B : Fin 3 → G) :
    concat23 A B 0 = A 0 ∧ concat23 A B 1 = A 1 ∧
      concat23 A B 2 = B 0 ∧ concat23 A B 3 = B 1 ∧ concat23 A B 4 = B 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [CommGroup G] in
private lemma concat122_eval (c : G) (A B : Fin 2 → G) :
    concat122 c A B 0 = c ∧ concat122 c A B 1 = A 0 ∧ concat122 c A B 2 = A 1 ∧
      concat122 c A B 3 = B 0 ∧ concat122 c A B 4 = B 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Helpers

/-! ### Theorem 1: Eq. (3.1) Complementary Exterior Powers & Rank-4 Line Exclusion -/

private lemma eq_3_1_rank3 {G : Type u} [CommGroup G] (B : Fin 2 → G) :
    vStd (concat1 1 B) - vTwist (vDet B) (vDual (concat1 1 B)) = 1 - vSingle (vDet B) := by
  have h := concat1_fin2 (1 : G) B
  simp only [vStd_fin3, vDual, vDualTuple, vTwist, vDet_fin2, h.1, h.2.1, h.2.2, inv_one, vSingle_one]
  have e1 : vSingle (B 0 * B 1) * vSingle (B 0)⁻¹ = vSingle (B 1) := by
    rw [← vSingle_mul]; congr 1; cgroup
  have e2 : vSingle (B 0 * B 1) * vSingle (B 1)⁻¹ = vSingle (B 0) := by
    rw [← vSingle_mul]; congr 1; cgroup
  rw [mul_add, mul_add, mul_one, e1, e2]
  ring

private lemma eq_3_1_rank4 {G : Type u} [CommGroup G] (B : Fin 3 → G) :
    vStd (concat1 1 B) + vTwist (vDet B) (vDual (concat1 1 B)) - vWedge2 (concat1 1 B) =
      1 + vSingle (vDet B) := by
  have h := concat1_fin3 (1 : G) B
  simp only [vStd_fin4, vDual, vDualTuple, vWedge2_fin4, vTwist, vDet_fin3,
    h.1, h.2.1, h.2.2.1, h.2.2.2, inv_one, one_mul, vSingle_one]
  have e1 : vSingle (B 0 * B 1 * B 2) * vSingle (B 0)⁻¹ = vSingle (B 1 * B 2) := by
    rw [← vSingle_mul]; congr 1; cgroup
  have e2 : vSingle (B 0 * B 1 * B 2) * vSingle (B 1)⁻¹ = vSingle (B 0 * B 2) := by
    rw [← vSingle_mul]; congr 1; cgroup
  have e3 : vSingle (B 0 * B 1 * B 2) * vSingle (B 2)⁻¹ = vSingle (B 0 * B 1) := by
    rw [← vSingle_mul]; congr 1; cgroup
  rw [mul_add, mul_add, mul_add, mul_one, e1, e2, e3]
  ring

private lemma eq_3_1_rank5 {G : Type u} [CommGroup G] (B : Fin 4 → G) :
    vWedge2 (concat1 1 B) - vStd (concat1 1 B) -
      vTwist (vDet B) (vWedge2 (vDualTuple (concat1 1 B))) +
      vTwist (vDet B) (vDual (concat1 1 B)) = vSingle (vDet B) - 1 := by
  have h := concat1_fin4 (1 : G) B
  set b := vDet B
  have hb : b = B 0 * B 1 * B 2 * B 3 := vDet_fin4 B
  have hStd : vStd (concat1 1 B) = 1 + vStd B := by
    simp only [vStd_fin5, vStd_fin4, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, vSingle_one]
    ring
  have hDual : vDual (concat1 1 B) = 1 + vDual B := by
    simp only [vDual, vDualTuple, vStd_fin5, vStd_fin4,
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, inv_one, vSingle_one]
    ring
  have hW : vWedge2 (concat1 1 B) = vStd B + vWedge2 B := by
    simp only [vWedge2_fin5, vWedge2_fin4, vStd_fin4,
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, one_mul]
    ring
  have hWd : vWedge2 (vDualTuple (concat1 1 B)) = vDual B + vWedge2 (vDualTuple B) := by
    simp only [vWedge2_fin5, vWedge2_fin4, vDual, vDualTuple, vStd_fin4,
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, inv_one, one_mul]
    ring
  have hComp : vSingle b * vWedge2 (vDualTuple B) = vWedge2 B := by
    simp only [vWedge2_fin4, vDualTuple, hb]
    have e01 : vSingle (B 0 * B 1 * B 2 * B 3) * vSingle ((B 0)⁻¹ * (B 1)⁻¹) = vSingle (B 2 * B 3) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e02 : vSingle (B 0 * B 1 * B 2 * B 3) * vSingle ((B 0)⁻¹ * (B 2)⁻¹) = vSingle (B 1 * B 3) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e03 : vSingle (B 0 * B 1 * B 2 * B 3) * vSingle ((B 0)⁻¹ * (B 3)⁻¹) = vSingle (B 1 * B 2) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e12 : vSingle (B 0 * B 1 * B 2 * B 3) * vSingle ((B 1)⁻¹ * (B 2)⁻¹) = vSingle (B 0 * B 3) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e13 : vSingle (B 0 * B 1 * B 2 * B 3) * vSingle ((B 1)⁻¹ * (B 3)⁻¹) = vSingle (B 0 * B 2) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e23 : vSingle (B 0 * B 1 * B 2 * B 3) * vSingle ((B 2)⁻¹ * (B 3)⁻¹) = vSingle (B 0 * B 1) := by
      rw [← vSingle_mul]; congr 1; cgroup
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, e01, e02, e03, e12, e13, e23]
    ring
  simp only [vTwist]
  rw [hW, hStd, hWd, hDual]
  calc vStd B + vWedge2 B - (1 + vStd B) - vSingle b * (vDual B + vWedge2 (vDualTuple B)) +
        vSingle b * (1 + vDual B)
      = vSingle b - 1 + (vWedge2 B - vSingle b * vWedge2 (vDualTuple B)) := by ring
    _ = vSingle b - 1 := by rw [hComp]; ring

private lemma eq_3_1_rank4_no_line_ord {G : Type u} [CommGroup G] (B : Fin 3 → G) (ord : OrdHom G)
    (hR : ord (vStd (concat1 1 B)) = 0)
    (hbR : ord (vTwist (vDet B) (vDual (concat1 1 B))) = 0)
    (hW : ord (vWedge2 (concat1 1 B)) ≤ 0)
    (h1 : ord 1 = -1)
    (hb : ord (vSingle (vDet B)) ≤ 0) : False := by
  have heq := congrArg ord (eq_3_1_rank4 B)
  simp only [map_sub, map_add] at heq
  omega

theorem eq_3_1_complementary_exterior_and_rank4_no_line :
    (∀ {G : Type u} [CommGroup G] (B : Fin 2 → G),
      vStd (concat1 1 B) - vTwist (vDet B) (vDual (concat1 1 B)) = 1 - vSingle (vDet B)) ∧
    (∀ {G : Type u} [CommGroup G] (B : Fin 3 → G),
      vStd (concat1 1 B) + vTwist (vDet B) (vDual (concat1 1 B)) - vWedge2 (concat1 1 B) =
        1 + vSingle (vDet B)) ∧
    (∀ {G : Type u} [CommGroup G] (B : Fin 4 → G),
      vWedge2 (concat1 1 B) - vStd (concat1 1 B) -
        vTwist (vDet B) (vWedge2 (vDualTuple (concat1 1 B))) +
        vTwist (vDet B) (vDual (concat1 1 B)) = vSingle (vDet B) - 1) ∧
    (∀ {G : Type u} [CommGroup G] (B : Fin 3 → G) (ord : OrdHom G),
      ord (vStd (concat1 1 B)) = 0 →
      ord (vTwist (vDet B) (vDual (concat1 1 B))) = 0 →
      ord (vWedge2 (concat1 1 B)) ≤ 0 →
      ord 1 = -1 →
      ord (vSingle (vDet B)) ≤ 0 →
      False) :=
  ⟨fun B => eq_3_1_rank3 B,
   fun B => eq_3_1_rank4 B,
   fun B => eq_3_1_rank5 B,
   fun B ord h1 h2 h3 h4 h5 => eq_3_1_rank4_no_line_ord B ord h1 h2 h3 h4 h5⟩

/-! ### Theorem 2: Lemma 4.1, Eq. (4.1), and Eq. (4.2) -/

private lemma eq_4_1_twist_cancel {G : Type u} [CommGroup G] (A : Fin 2 → G) (ψ : G) :
    let R := concat22 A (twistTuple ψ A)
    let a := vDet A
    (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * vTwist (a * ψ)⁻¹ (vWedge2 R) - vEnd R =
      (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * (vSingle ψ + vSingle ψ⁻¹) := by
  intro R a
  have h := concat22_eval A (twistTuple ψ A)
  have ht0 : twistTuple ψ A 0 = ψ * A 0 := rfl
  have ht1 : twistTuple ψ A 1 = ψ * A 1 := rfl
  simp only [R, a, vEnd, vStd_fin4, vDual, vWedge2_fin4, vDualTuple, vTwist, vDet_fin2,
    h.1, h.2.1, h.2.2.1, h.2.2.2, ht0, ht1, mul_inv_rev, vSingle_mul]
  have h0 := vSingle_mul_inv (A 0)
  have h1 := vSingle_mul_inv (A 1)
  have hp := vSingle_mul_inv ψ
  have hend : (vSingle (A 0) + vSingle (A 1) + vSingle ψ * vSingle (A 0) + vSingle ψ * vSingle (A 1)) *
      (vSingle (A 0)⁻¹ + vSingle (A 1)⁻¹ + vSingle (A 0)⁻¹ * vSingle ψ⁻¹ + vSingle (A 1)⁻¹ * vSingle ψ⁻¹) =
      (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) *
        ((vSingle (A 0) + vSingle (A 1)) * (vSingle (A 0)⁻¹ + vSingle (A 1)⁻¹)) := by
    ring
  have hwedge' : vSingle ψ⁻¹ * (vSingle (A 1)⁻¹ * vSingle (A 0)⁻¹) *
      (vSingle (A 0) * vSingle (A 1) + vSingle (A 0) * (vSingle ψ * vSingle (A 0)) +
       vSingle (A 0) * (vSingle ψ * vSingle (A 1)) + vSingle (A 1) * (vSingle ψ * vSingle (A 0)) +
       vSingle (A 1) * (vSingle ψ * vSingle (A 1)) +
       vSingle ψ * vSingle (A 0) * (vSingle ψ * vSingle (A 1))) =
      vSingle ψ + vSingle ψ⁻¹ +
        (vSingle (A 0) + vSingle (A 1)) * (vSingle (A 0)⁻¹ + vSingle (A 1)⁻¹) := by
    have t1 : vSingle ψ⁻¹ * (vSingle (A 1)⁻¹ * vSingle (A 0)⁻¹) * (vSingle (A 0) * vSingle (A 1)) = vSingle ψ⁻¹ := by
      calc _ = vSingle ψ⁻¹ * (vSingle (A 0) * vSingle (A 0)⁻¹) * (vSingle (A 1) * vSingle (A 1)⁻¹) := by ring
        _ = vSingle ψ⁻¹ := by rw [h0, h1]; ring
    have t2 : vSingle ψ⁻¹ * (vSingle (A 1)⁻¹ * vSingle (A 0)⁻¹) * (vSingle (A 0) * (vSingle ψ * vSingle (A 0))) = vSingle (A 0) * vSingle (A 1)⁻¹ := by
      calc _ = (vSingle ψ * vSingle ψ⁻¹) * (vSingle (A 0) * vSingle (A 0)⁻¹) * (vSingle (A 0) * vSingle (A 1)⁻¹) := by ring
        _ = vSingle (A 0) * vSingle (A 1)⁻¹ := by rw [hp, h0]; ring
    have t3 : vSingle ψ⁻¹ * (vSingle (A 1)⁻¹ * vSingle (A 0)⁻¹) * (vSingle (A 0) * (vSingle ψ * vSingle (A 1))) = 1 := by
      calc _ = (vSingle ψ * vSingle ψ⁻¹) * (vSingle (A 0) * vSingle (A 0)⁻¹) * (vSingle (A 1) * vSingle (A 1)⁻¹) := by ring
        _ = 1 := by rw [hp, h0, h1]; ring
    have t4 : vSingle ψ⁻¹ * (vSingle (A 1)⁻¹ * vSingle (A 0)⁻¹) * (vSingle (A 1) * (vSingle ψ * vSingle (A 0))) = 1 := by
      calc _ = (vSingle ψ * vSingle ψ⁻¹) * (vSingle (A 0) * vSingle (A 0)⁻¹) * (vSingle (A 1) * vSingle (A 1)⁻¹) := by ring
        _ = 1 := by rw [hp, h0, h1]; ring
    have t5 : vSingle ψ⁻¹ * (vSingle (A 1)⁻¹ * vSingle (A 0)⁻¹) * (vSingle (A 1) * (vSingle ψ * vSingle (A 1))) = vSingle (A 1) * vSingle (A 0)⁻¹ := by
      calc _ = (vSingle ψ * vSingle ψ⁻¹) * (vSingle (A 1) * vSingle (A 1)⁻¹) * (vSingle (A 1) * vSingle (A 0)⁻¹) := by ring
        _ = vSingle (A 1) * vSingle (A 0)⁻¹ := by rw [hp, h1]; ring
    have t6 : vSingle ψ⁻¹ * (vSingle (A 1)⁻¹ * vSingle (A 0)⁻¹) * (vSingle ψ * vSingle (A 0) * (vSingle ψ * vSingle (A 1))) = vSingle ψ := by
      calc _ = vSingle ψ * (vSingle ψ * vSingle ψ⁻¹) * (vSingle (A 0) * vSingle (A 0)⁻¹) * (vSingle (A 1) * vSingle (A 1)⁻¹) := by ring
        _ = vSingle ψ := by rw [hp, h0, h1]; ring
    have rhs_eq : (vSingle (A 0) + vSingle (A 1)) * (vSingle (A 0)⁻¹ + vSingle (A 1)⁻¹) =
        1 + vSingle (A 0) * vSingle (A 1)⁻¹ + vSingle (A 1) * vSingle (A 0)⁻¹ + 1 := by
      calc _ = vSingle (A 0) * vSingle (A 0)⁻¹ + vSingle (A 0) * vSingle (A 1)⁻¹ +
               vSingle (A 1) * vSingle (A 0)⁻¹ + vSingle (A 1) * vSingle (A 1)⁻¹ := by ring
        _ = _ := by rw [h0, h1]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, t1, t2, t3, t4, t5, t6, rhs_eq]
    ring
  rw [hwedge', hend]
  ring

private lemma lem_4_1_order_obstruction {G : Type u} [CommGroup G] (A : Fin 2 → G) (ψ : G)
    (ord : OrdHom G)
    (h1 : ord 1 = -1)
    (hD : ord (vEnd (concat22 A (twistTuple ψ A))) = -1)
    (hscalar : ∀ g : G, g ≠ 1 → ord (vSingle g) = 0)
    (houter : ψ ^ 2 ≠ 1 →
      ord (vTwist (vDet A)⁻¹ (vWedge2 (concat22 A (twistTuple ψ A)))) = 0 ∧
      ord (vTwist (vDet A * ψ ^ 2)⁻¹ (vWedge2 (concat22 A (twistTuple ψ A)))) = 0)
    (hmid : -1 ≤ ord (vTwist (vDet A * ψ)⁻¹ (vWedge2 (concat22 A (twistTuple ψ A)))))
    (h0 : -1 ≤ ord (vTwist (vDet A)⁻¹ (vWedge2 (concat22 A (twistTuple ψ A)))))
    (h2 : -1 ≤ ord (vTwist (vDet A * ψ ^ 2)⁻¹ (vWedge2 (concat22 A (twistTuple ψ A))))) : False := by
  set R := concat22 A (twistTuple ψ A)
  set a := vDet A
  have heq := eq_4_1_twist_cancel A ψ
  have hlhs : (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * vTwist (a * ψ)⁻¹ (vWedge2 R) =
      vTwist (a * ψ)⁻¹ (vWedge2 R) + vTwist (a * ψ)⁻¹ (vWedge2 R) +
      vTwist a⁻¹ (vWedge2 R) + vTwist (a * ψ ^ 2)⁻¹ (vWedge2 R) := by
    have e1 : vSingle ψ * vSingle (a * ψ)⁻¹ = vSingle a⁻¹ := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e2 : vSingle ψ⁻¹ * vSingle (a * ψ)⁻¹ = vSingle (a * ψ ^ 2)⁻¹ := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e3 : vSingle ψ * vSingle ψ⁻¹ = 1 := vSingle_mul_inv ψ
    simp only [vTwist]
    calc (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * (vSingle (a * ψ)⁻¹ * vWedge2 R)
        = (1 + vSingle ψ * vSingle ψ⁻¹ + vSingle ψ + vSingle ψ⁻¹) *
            (vSingle (a * ψ)⁻¹ * vWedge2 R) := by ring
      _ = (1 + 1 + vSingle ψ + vSingle ψ⁻¹) * (vSingle (a * ψ)⁻¹ * vWedge2 R) := by rw [e3]
      _ = vSingle (a * ψ)⁻¹ * vWedge2 R + vSingle (a * ψ)⁻¹ * vWedge2 R +
          (vSingle ψ * vSingle (a * ψ)⁻¹) * vWedge2 R +
          (vSingle ψ⁻¹ * vSingle (a * ψ)⁻¹) * vWedge2 R := by ring
      _ = _ := by rw [e1, e2]
  have hrhs : (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * (vSingle ψ + vSingle ψ⁻¹) =
      1 + 1 + vSingle ψ + vSingle ψ + vSingle ψ⁻¹ + vSingle ψ⁻¹ +
      vSingle (ψ ^ 2) + vSingle (ψ ^ 2)⁻¹ := by
    have e3 : vSingle ψ * vSingle ψ⁻¹ = 1 := vSingle_mul_inv ψ
    have ep2 : vSingle (ψ ^ 2) = vSingle ψ * vSingle ψ := by rw [sq, vSingle_mul]
    have ep2i : vSingle (ψ ^ 2)⁻¹ = vSingle ψ⁻¹ * vSingle ψ⁻¹ := by
      rw [sq, mul_inv_rev, vSingle_mul]
    rw [ep2, ep2i]
    calc (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * (vSingle ψ + vSingle ψ⁻¹)
        = (1 + vSingle ψ * vSingle ψ⁻¹ + vSingle ψ + vSingle ψ⁻¹) *
            (vSingle ψ + vSingle ψ⁻¹) := by ring
      _ = (1 + 1 + vSingle ψ + vSingle ψ⁻¹) * (vSingle ψ + vSingle ψ⁻¹) := by rw [e3]
      _ = (vSingle ψ * vSingle ψ⁻¹) + (vSingle ψ * vSingle ψ⁻¹) +
          vSingle ψ + vSingle ψ + vSingle ψ⁻¹ + vSingle ψ⁻¹ +
          vSingle ψ * vSingle ψ + vSingle ψ⁻¹ * vSingle ψ⁻¹ := by ring
      _ = _ := by rw [e3]
  have hord := congrArg ord heq
  rw [hlhs, hrhs] at hord
  simp only [map_sub, map_add] at hord
  change ord (vTwist (a * ψ)⁻¹ (vWedge2 R)) + ord (vTwist (a * ψ)⁻¹ (vWedge2 R)) +
      ord (vTwist a⁻¹ (vWedge2 R)) + ord (vTwist (a * ψ ^ 2)⁻¹ (vWedge2 R)) - ord (vEnd R) =
      ord 1 + ord 1 + ord (vSingle ψ) + ord (vSingle ψ) + ord (vSingle ψ⁻¹) + ord (vSingle ψ⁻¹) +
      ord (vSingle (ψ ^ 2)) + ord (vSingle (ψ ^ 2)⁻¹) at hord
  by_cases hsq : ψ ^ 2 = 1
  · by_cases hψ : ψ = 1
    · have hm' : -1 ≤ ord (vTwist (a * ψ)⁻¹ (vWedge2 R)) := hmid
      have h0' : -1 ≤ ord (vTwist a⁻¹ (vWedge2 R)) := h0
      have h2' : -1 ≤ ord (vTwist (a * ψ ^ 2)⁻¹ (vWedge2 R)) := h2
      have hD' : ord (vEnd R) = -1 := hD
      rw [hψ, mul_one, one_pow, mul_one, inv_one, vSingle_one, h1] at hord
      rw [hψ, mul_one] at hm'
      rw [hψ, one_pow, mul_one] at h2'
      omega
    · have hψi : ψ⁻¹ ≠ 1 := fun h => hψ (inv_eq_one.mp h)
      have hsqi : (ψ ^ 2)⁻¹ = 1 := by rw [hsq, inv_one]
      have hm' : -1 ≤ ord (vTwist (a * ψ)⁻¹ (vWedge2 R)) := hmid
      have h0' : -1 ≤ ord (vTwist a⁻¹ (vWedge2 R)) := h0
      have h2' : -1 ≤ ord (vTwist (a * ψ ^ 2)⁻¹ (vWedge2 R)) := h2
      have hD' : ord (vEnd R) = -1 := hD
      rw [hsqi, hsq, vSingle_one, h1, hscalar ψ hψ, hscalar ψ⁻¹ hψi] at hord
      rw [hsq] at h2'
      omega
  · have hψ : ψ ≠ 1 := fun h => hsq (by simp [h])
    have hψi : ψ⁻¹ ≠ 1 := fun h => hψ (inv_eq_one.mp h)
    have hsqi : (ψ ^ 2)⁻¹ ≠ 1 := fun h => hsq (inv_eq_one.mp h)
    have ⟨ho0, ho2⟩ := houter hsq
    have hm' : -1 ≤ ord (vTwist (a * ψ)⁻¹ (vWedge2 R)) := hmid
    have hD' : ord (vEnd R) = -1 := hD
    rw [ho0, ho2, h1, hscalar ψ hψ, hscalar ψ⁻¹ hψi, hscalar (ψ ^ 2) hsq,
        hscalar (ψ ^ 2)⁻¹ hsqi] at hord
    omega

private lemma eq_4_2_det_equality {G : Type u} [CommGroup G] (A B : Fin 2 → G) :
    let R := concat22 A B
    let a := vDet A
    let b := vDet B
    let x := b * a⁻¹
    vTwist (b * (a ^ 2)⁻¹) (vSym2 R) +
      vTwist (b ^ 2 * a⁻¹) (vSym2 (vDualTuple R)) +
      (1 + vSingle (x ^ 2)) * vTwist a⁻¹ (vWedge2 R) -
      (vSingle x + vSingle (x ^ 2)) * vEnd R =
      (1 - vSingle x) * (1 - vSingle (x ^ 2)) := by
  intro R a b x
  have h := concat22_eval A B
  set sA0 := vSingle (A 0); set sA1 := vSingle (A 1)
  set sB0 := vSingle (B 0); set sB1 := vSingle (B 1)
  set iA0 := vSingle (A 0)⁻¹; set iA1 := vSingle (A 1)⁻¹
  set iB0 := vSingle (B 0)⁻¹; set iB1 := vSingle (B 1)⁻¹
  have hA0 : sA0 * iA0 = 1 := vSingle_mul_inv (A 0)
  have hA1 : sA1 * iA1 = 1 := vSingle_mul_inv (A 1)
  have hB0 : sB0 * iB0 = 1 := vSingle_mul_inv (B 0)
  have hB1 : sB1 * iB1 = 1 := vSingle_mul_inv (B 1)
  set sa := sA0 * sA1
  set sb := sB0 * sB1
  set ia := iA0 * iA1
  set ib := iB0 * iB1
  have hsb : vSingle b = sb := by simp [b, vDet_fin2, vSingle_mul, sb, sB0, sB1]
  have hia : vSingle a⁻¹ = ia := by
    simp [a, vDet_fin2, mul_inv_rev, vSingle_mul, ia, iA0, iA1]; ring
  have hsx : vSingle x = sb * ia := by simp [x, vSingle_mul, hsb, hia]
  have hsx2 : vSingle (x ^ 2) = sb ^ 2 * ia ^ 2 := by rw [vSingle_pow, hsx]; ring
  have hsym2 : vSym2 R =
      sA0 ^ 2 + sA0 * sA1 + sA0 * sB0 + sA0 * sB1 +
      sA1 ^ 2 + sA1 * sB0 + sA1 * sB1 + sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2 := by
    simp only [R, vSym2_fin4, h.1, h.2.1, h.2.2.1, h.2.2.2, vSingle_mul, sA0, sA1, sB0, sB1]
    ring
  have hsym2d : vSym2 (vDualTuple R) =
      iA0 ^ 2 + iA0 * iA1 + iA0 * iB0 + iA0 * iB1 +
      iA1 ^ 2 + iA1 * iB0 + iA1 * iB1 + iB0 ^ 2 + iB0 * iB1 + iB1 ^ 2 := by
    simp only [R, vSym2_fin4, vDualTuple, h.1, h.2.1, h.2.2.1, h.2.2.2, vSingle_mul, iA0, iA1, iB0, iB1]
    ring
  have hwedge : vWedge2 R =
      sA0 * sA1 + sA0 * sB0 + sA0 * sB1 + sA1 * sB0 + sA1 * sB1 + sB0 * sB1 := by
    simp only [R, vWedge2_fin4, h.1, h.2.1, h.2.2.1, h.2.2.2, vSingle_mul, sA0, sA1, sB0, sB1]
  have hend : vEnd R = (sA0 + sA1 + sB0 + sB1) * (iA0 + iA1 + iB0 + iB1) := by
    simp only [R, vEnd, vStd_fin4, vDual, vDualTuple, h.1, h.2.1, h.2.2.1, h.2.2.2,
      sA0, sA1, sB0, sB1, iA0, iA1, iB0, iB1]
  set T := (sA0 * iA1 + sA1 * iA0 + 1) + (sB0 * iB1 + sB1 * iB0 + 1)
  set W := ia * ((sA0 + sA1) * (sB0 + sB1))
  have ha_ia : sa * ia = 1 := by
    calc sa * ia = (sA0 * iA0) * (sA1 * iA1) := by ring
      _ = 1 := by rw [hA0, hA1]; ring
  have hb_ib : sb * ib = 1 := by
    calc sb * ib = (sB0 * iB0) * (sB1 * iB1) := by ring
      _ = 1 := by rw [hB0, hB1]; ring
  have hU : ia * vWedge2 R = 1 + sb * ia + W := by
    rw [hwedge]
    calc ia * (sA0 * sA1 + sA0 * sB0 + sA0 * sB1 + sA1 * sB0 + sA1 * sB1 + sB0 * sB1)
        = (sa * ia) + sb * ia + W := by simp [sa, sb, W]; ring
      _ = 1 + sb * ia + W := by rw [ha_ia]
  have hD : vEnd R = 2 + T + (1 + sa * ib) * W := by
    rw [hend]
    have hAB : (sA0 + sA1) * (iB0 + iB1) = sa * ib * W := by
      have e1 : iB0 + iB1 = ib * (sB0 + sB1) := by
        symm
        calc ib * (sB0 + sB1) = iB1 * (sB0 * iB0) + iB0 * (sB1 * iB1) := by simp [ib]; ring
          _ = iB0 + iB1 := by rw [hB0, hB1]; ring
      rw [e1]
      calc (sA0 + sA1) * (ib * (sB0 + sB1))
          = (sa * ia) * ((sA0 + sA1) * (ib * (sB0 + sB1))) := by rw [ha_ia, one_mul]
        _ = sa * ib * W := by simp [W]; ring
    have hBA : (sB0 + sB1) * (iA0 + iA1) = W := by
      have e2 : iA0 + iA1 = ia * (sA0 + sA1) := by
        symm
        calc ia * (sA0 + sA1) = iA1 * (sA0 * iA0) + iA0 * (sA1 * iA1) := by simp [ia]; ring
          _ = iA0 + iA1 := by rw [hA0, hA1]; ring
      rw [e2]; simp [W]; ring
    have hAA : (sA0 + sA1) * (iA0 + iA1) = 1 + (sA0 * iA1 + sA1 * iA0 + 1) := by
      calc (sA0 + sA1) * (iA0 + iA1)
          = (sA0 * iA0) + (sA1 * iA1) + sA0 * iA1 + sA1 * iA0 := by ring
        _ = 1 + (sA0 * iA1 + sA1 * iA0 + 1) := by rw [hA0, hA1]; ring
    have hBB : (sB0 + sB1) * (iB0 + iB1) = 1 + (sB0 * iB1 + sB1 * iB0 + 1) := by
      calc (sB0 + sB1) * (iB0 + iB1)
          = (sB0 * iB0) + (sB1 * iB1) + sB0 * iB1 + sB1 * iB0 := by ring
        _ = 1 + (sB0 * iB1 + sB1 * iB0 + 1) := by rw [hB0, hB1]; ring
    calc (sA0 + sA1 + sB0 + sB1) * (iA0 + iA1 + iB0 + iB1)
        = (sA0 + sA1) * (iA0 + iA1) + (sB0 + sB1) * (iB0 + iB1) +
          (sB0 + sB1) * (iA0 + iA1) + (sA0 + sA1) * (iB0 + iB1) := by ring
      _ = 2 + T + (1 + sa * ib) * W := by rw [hAA, hBB, hBA, hAB]; simp [T]; ring
  have hSym : sb * ia ^ 2 * vSym2 R + sb ^ 2 * ia * vSym2 (vDualTuple R) =
      (sb * ia + sb ^ 2 * ia ^ 2) * T + 2 * (sb * ia) * W := by
    rw [hsym2, hsym2d]
    have hSymA : ia * (sA0 ^ 2 + sA0 * sA1 + sA1 ^ 2) = sA0 * iA1 + sA1 * iA0 + 1 := by
      calc ia * (sA0 ^ 2 + sA0 * sA1 + sA1 ^ 2)
          = (sA0 * iA0) * (sA0 * iA1) + (sA0 * iA0) * (sA1 * iA1) + (sA1 * iA1) * (sA1 * iA0) := by
            simp [ia]; ring
        _ = sA0 * iA1 + sA1 * iA0 + 1 := by rw [hA0, hA1]; ring
    have hSymB : ib * (sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2) = sB0 * iB1 + sB1 * iB0 + 1 := by
      calc ib * (sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2)
          = (sB0 * iB0) * (sB0 * iB1) + (sB0 * iB0) * (sB1 * iB1) + (sB1 * iB1) * (sB1 * iB0) := by
            simp [ib]; ring
        _ = sB0 * iB1 + sB1 * iB0 + 1 := by rw [hB0, hB1]; ring
    have hSymAd : sa * (iA0 ^ 2 + iA0 * iA1 + iA1 ^ 2) = sA0 * iA1 + sA1 * iA0 + 1 := by
      calc sa * (iA0 ^ 2 + iA0 * iA1 + iA1 ^ 2)
          = (sA0 * iA0) * (sA1 * iA0) + (sA0 * iA0) * (sA1 * iA1) + (sA1 * iA1) * (sA0 * iA1) := by
            simp [sa]; ring
        _ = sA0 * iA1 + sA1 * iA0 + 1 := by rw [hA0, hA1]; ring
    have hSymBd : sb * (iB0 ^ 2 + iB0 * iB1 + iB1 ^ 2) = sB0 * iB1 + sB1 * iB0 + 1 := by
      calc sb * (iB0 ^ 2 + iB0 * iB1 + iB1 ^ 2)
          = (sB0 * iB0) * (sB1 * iB0) + (sB0 * iB0) * (sB1 * iB1) + (sB1 * iB1) * (sB0 * iB1) := by
            simp [sb]; ring
        _ = sB0 * iB1 + sB1 * iB0 + 1 := by rw [hB0, hB1]; ring
    have hCrossD : sb * (iA0 * iB0 + iA0 * iB1 + iA1 * iB0 + iA1 * iB1) = W := by
      have e1 : iA0 + iA1 = ia * (sA0 + sA1) := by
        symm
        calc ia * (sA0 + sA1) = iA1 * (sA0 * iA0) + iA0 * (sA1 * iA1) := by simp [ia]; ring
          _ = iA0 + iA1 := by rw [hA0, hA1]; ring
      have e2 : sb * (iB0 + iB1) = sB0 + sB1 := by
        calc sb * (iB0 + iB1) = sB1 * (sB0 * iB0) + sB0 * (sB1 * iB1) := by simp [sb]; ring
          _ = sB0 + sB1 := by rw [hB0, hB1]; ring
      calc sb * (iA0 * iB0 + iA0 * iB1 + iA1 * iB0 + iA1 * iB1)
          = (iA0 + iA1) * (sb * (iB0 + iB1)) := by ring
        _ = W := by rw [e1, e2]; simp [W]; ring
    have hB_tr : sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2 = sb * (sB0 * iB1 + sB1 * iB0 + 1) := by
      calc sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2
          = (sb * ib) * (sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2) := by rw [hb_ib, one_mul]
        _ = sb * (ib * (sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2)) := by ring
        _ = sb * (sB0 * iB1 + sB1 * iB0 + 1) := by rw [hSymB]
    have hAd_tr : iA0 ^ 2 + iA0 * iA1 + iA1 ^ 2 = ia * (sA0 * iA1 + sA1 * iA0 + 1) := by
      calc iA0 ^ 2 + iA0 * iA1 + iA1 ^ 2
          = (sa * ia) * (iA0 ^ 2 + iA0 * iA1 + iA1 ^ 2) := by rw [ha_ia, one_mul]
        _ = ia * (sa * (iA0 ^ 2 + iA0 * iA1 + iA1 ^ 2)) := by ring
        _ = ia * (sA0 * iA1 + sA1 * iA0 + 1) := by rw [hSymAd]
    calc sb * ia ^ 2 * (sA0 ^ 2 + sA0 * sA1 + sA0 * sB0 + sA0 * sB1 +
          sA1 ^ 2 + sA1 * sB0 + sA1 * sB1 + sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2) +
          sb ^ 2 * ia * (iA0 ^ 2 + iA0 * iA1 + iA0 * iB0 + iA0 * iB1 +
          iA1 ^ 2 + iA1 * iB0 + iA1 * iB1 + iB0 ^ 2 + iB0 * iB1 + iB1 ^ 2)
        = sb * ia * (ia * (sA0 ^ 2 + sA0 * sA1 + sA1 ^ 2)) +
          sb * ia ^ 2 * (sB0 ^ 2 + sB0 * sB1 + sB1 ^ 2) +
          sb * ia * W +
          sb ^ 2 * ia * (iA0 ^ 2 + iA0 * iA1 + iA1 ^ 2) +
          sb * ia * (sb * (iB0 ^ 2 + iB0 * iB1 + iB1 ^ 2)) +
          sb * ia * (sb * (iA0 * iB0 + iA0 * iB1 + iA1 * iB0 + iA1 * iB1)) := by
            simp [W]; ring
      _ = (sb * ia + sb ^ 2 * ia ^ 2) * T + 2 * (sb * ia) * W := by
            rw [hSymA, hB_tr, hAd_tr, hSymBd, hCrossD]; simp [T]; ring
  have hba2 : vSingle (b * (a ^ 2)⁻¹) = sb * ia ^ 2 := by
    rw [vSingle_mul, hsb, ← inv_pow, vSingle_pow, hia]
  have hb2a : vSingle (b ^ 2 * a⁻¹) = sb ^ 2 * ia := by
    rw [vSingle_mul, vSingle_pow, hsb, hia]
  simp only [vTwist, hba2, hb2a, hia, hsx, hsx2]
  rw [hSym, hU, hD]
  have hxy : (sb * ia) * (sa * ib) = 1 := by
    calc (sb * ia) * (sa * ib) = (sa * ia) * (sb * ib) := by ring
      _ = 1 := by rw [ha_ia, hb_ib]; ring
  linear_combination -(1 + sb * ia) * W * hxy

theorem lem_4_1_and_eq_4_2_rank4_determinant_identities :
    (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (ψ : G),
      let R := concat22 A (twistTuple ψ A)
      let a := vDet A
      (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * vTwist (a * ψ)⁻¹ (vWedge2 R) - vEnd R =
        (1 + vSingle ψ) * (1 + vSingle ψ⁻¹) * (vSingle ψ + vSingle ψ⁻¹)) ∧
    (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (ψ : G) (ord : OrdHom G),
      let R := concat22 A (twistTuple ψ A)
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
      let R := concat22 A B
      let a := vDet A
      let b := vDet B
      let x := b * a⁻¹
      vTwist (b * (a ^ 2)⁻¹) (vSym2 R) +
        vTwist (b ^ 2 * a⁻¹) (vSym2 (vDualTuple R)) +
        (1 + vSingle (x ^ 2)) * vTwist a⁻¹ (vWedge2 R) -
        (vSingle x + vSingle (x ^ 2)) * vEnd R =
        (1 - vSingle x) * (1 - vSingle (x ^ 2))) :=
  ⟨fun A ψ => eq_4_1_twist_cancel A ψ,
   fun A ψ ord h1 hD hs ho hm h0 h2 => lem_4_1_order_obstruction A ψ ord h1 hD hs ho hm h0 h2,
   fun A B => eq_4_2_det_equality A B⟩

/-! ### Theorem 3: Eqs. (4.4), (5.3), and (5.4) -/

private lemma eq_4_4_kim_exterior {G : Type u} [CommGroup G] (A B : Fin 2 → G) (a : G)
    (hA : vDet A = a) (hB : vDet B = a) :
    let R := concat22 A B
    let V := kimExtSqTuple R a
    vStd V = 2 • (1 : VList G) + vTwist a⁻¹ (vStd A * vStd B) ∧
    1 + vWedge2 V = vEnd R ∧
    vWedge3 V = 2 • vTwist a⁻¹ (vSym2 R) := by
  intro R V
  have hc := concat22_eval A B
  have haA : A 0 * A 1 = a := by simpa [vDet_fin2] using hA
  have haB : B 0 * B 1 = a := by simpa [vDet_fin2] using hB
  have hV0 : V 0 = 1 := by simp [V, kimExtSqTuple, R, hc.1, hc.2.1, haA]
  have hV1 : V 1 = A 0 * B 0 * a⁻¹ := by simp [V, kimExtSqTuple, R, hc.1, hc.2.2.1]
  have hV2 : V 2 = A 0 * B 1 * a⁻¹ := by simp [V, kimExtSqTuple, R, hc.1, hc.2.2.2]
  have hV3 : V 3 = A 1 * B 0 * a⁻¹ := by simp [V, kimExtSqTuple, R, hc.2.1, hc.2.2.1]
  have hV4 : V 4 = A 1 * B 1 * a⁻¹ := by simp [V, kimExtSqTuple, R, hc.2.1, hc.2.2.2]
  have hV5 : V 5 = 1 := by simp [V, kimExtSqTuple, R, hc.2.2.1, hc.2.2.2, haB]
  set sA0 := vSingle (A 0); set sA1 := vSingle (A 1)
  set sB0 := vSingle (B 0); set sB1 := vSingle (B 1)
  set iA0 := vSingle (A 0)⁻¹; set iA1 := vSingle (A 1)⁻¹
  set iB0 := vSingle (B 0)⁻¹; set iB1 := vSingle (B 1)⁻¹
  set ia := vSingle a⁻¹
  have hA0 : sA0 * iA0 = 1 := vSingle_mul_inv (A 0)
  have hA1 : sA1 * iA1 = 1 := vSingle_mul_inv (A 1)
  have hB0 : sB0 * iB0 = 1 := vSingle_mul_inv (B 0)
  have hB1 : sB1 * iB1 = 1 := vSingle_mul_inv (B 1)
  have hiaA : sA0 * sA1 * ia = 1 := by
    rw [← vSingle_mul, ← vSingle_mul, haA, mul_inv_cancel, vSingle_one]
  have hiaB : sB0 * sB1 * ia = 1 := by
    rw [← vSingle_mul, ← vSingle_mul, haB, mul_inv_cancel, vSingle_one]
  have rA0 : sA0 * ia = iA1 := by
    calc sA0 * ia = (sA0 * sA1 * ia) * iA1 := by
          calc sA0 * ia = sA0 * ia * (sA1 * iA1) := by rw [hA1, mul_one]
            _ = (sA0 * sA1 * ia) * iA1 := by ring
      _ = iA1 := by rw [hiaA, one_mul]
  have rA1 : sA1 * ia = iA0 := by
    calc sA1 * ia = (sA0 * sA1 * ia) * iA0 := by
          calc sA1 * ia = sA1 * ia * (sA0 * iA0) := by rw [hA0, mul_one]
            _ = (sA0 * sA1 * ia) * iA0 := by ring
      _ = iA0 := by rw [hiaA, one_mul]
  have rB0 : sB0 * ia = iB1 := by
    calc sB0 * ia = (sB0 * sB1 * ia) * iB1 := by
          calc sB0 * ia = sB0 * ia * (sB1 * iB1) := by rw [hB1, mul_one]
            _ = (sB0 * sB1 * ia) * iB1 := by ring
      _ = iB1 := by rw [hiaB, one_mul]
  have rB1 : sB1 * ia = iB0 := by
    calc sB1 * ia = (sB0 * sB1 * ia) * iB0 := by
          calc sB1 * ia = sB1 * ia * (sB0 * iB0) := by rw [hB0, mul_one]
            _ = (sB0 * sB1 * ia) * iB0 := by ring
      _ = iB0 := by rw [hiaB, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [vStd_fin6, hV0, hV1, hV2, hV3, hV4, hV5, vSingle_one, vTwist, vStd_fin2,
      vSingle_mul, two_smul]
    ring
  · rw [vWedge2_fin6, hV0, hV1, hV2, hV3, hV4, hV5]
    simp only [vEnd, vStd_fin4, vDual, vDualTuple, R, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
      one_mul, mul_one, vSingle_one, vSingle_mul]
    have p12 : sA0 * sB0 * ia * (sA0 * sB1 * ia) = sA0 * iA1 := by
      calc _ = sA0 * (sA0 * ia) * (sB0 * sB1 * ia) := by ring
        _ = sA0 * iA1 := by rw [rA0, hiaB]; ring
    have p13 : sA0 * sB0 * ia * (sA1 * sB0 * ia) = sB0 * iB1 := by
      calc _ = sB0 * (sB0 * ia) * (sA0 * sA1 * ia) := by ring
        _ = sB0 * iB1 := by rw [rB0, hiaA]; ring
    have p14 : sA0 * sB0 * ia * (sA1 * sB1 * ia) = 1 := by
      calc _ = (sA0 * sA1 * ia) * (sB0 * sB1 * ia) := by ring
        _ = 1 := by rw [hiaA, hiaB]; ring
    have p23 : sA0 * sB1 * ia * (sA1 * sB0 * ia) = 1 := by
      calc _ = (sA0 * sA1 * ia) * (sB0 * sB1 * ia) := by ring
        _ = 1 := by rw [hiaA, hiaB]; ring
    have p24 : sA0 * sB1 * ia * (sA1 * sB1 * ia) = sB1 * iB0 := by
      calc _ = sB1 * (sB1 * ia) * (sA0 * sA1 * ia) := by ring
        _ = sB1 * iB0 := by rw [rB1, hiaA]; ring
    have p34 : sA1 * sB0 * ia * (sA1 * sB1 * ia) = sA1 * iA0 := by
      calc _ = sA1 * (sA1 * ia) * (sB0 * sB1 * ia) := by ring
        _ = sA1 * iA0 := by rw [rA1, hiaB]; ring
    have q1 : sA0 * sB0 * ia = sA0 * iB1 := by rw [mul_assoc, rB0]
    have q2 : sA0 * sB1 * ia = sA0 * iB0 := by rw [mul_assoc, rB1]
    have q3 : sA1 * sB0 * ia = sA1 * iB1 := by rw [mul_assoc, rB0]
    have q4 : sA1 * sB1 * ia = sA1 * iB0 := by rw [mul_assoc, rB1]
    have q1' : sA0 * sB0 * ia = sB0 * iA1 := by
      calc sA0 * sB0 * ia = sB0 * (sA0 * ia) := by ring
        _ = sB0 * iA1 := by rw [rA0]
    have q2' : sA0 * sB1 * ia = sB1 * iA1 := by
      calc sA0 * sB1 * ia = sB1 * (sA0 * ia) := by ring
        _ = sB1 * iA1 := by rw [rA0]
    have q3' : sA1 * sB0 * ia = sB0 * iA0 := by
      calc sA1 * sB0 * ia = sB0 * (sA1 * ia) := by ring
        _ = sB0 * iA0 := by rw [rA1]
    have q4' : sA1 * sB1 * ia = sB1 * iA0 := by
      calc sA1 * sB1 * ia = sB1 * (sA1 * ia) := by ring
        _ = sB1 * iA0 := by rw [rA1]
    rw [p12, p13, p14, p23, p24, p34]
    calc 1 + (sA0 * sB0 * ia + sA0 * sB1 * ia + sA1 * sB0 * ia + sA1 * sB1 * ia + 1 +
            sA0 * iA1 + sB0 * iB1 + 1 + sA0 * sB0 * ia +
            1 + sB1 * iB0 + sA0 * sB1 * ia +
            sA1 * iA0 + sA1 * sB0 * ia + sA1 * sB1 * ia)
        = (sA0 * iA0) + (sA1 * iA1) + (sB0 * iB0) + (sB1 * iB1) +
          sA0 * iA1 + sA1 * iA0 + sB0 * iB1 + sB1 * iB0 +
          (sA0 * sB0 * ia) + (sA0 * sB1 * ia) + (sA1 * sB0 * ia) + (sA1 * sB1 * ia) +
          (sA0 * sB0 * ia) + (sA0 * sB1 * ia) + (sA1 * sB0 * ia) + (sA1 * sB1 * ia) := by
            rw [hA0, hA1, hB0, hB1]; ring
      _ = (sA0 * iA0) + (sA1 * iA1) + (sB0 * iB0) + (sB1 * iB1) +
          sA0 * iA1 + sA1 * iA0 + sB0 * iB1 + sB1 * iB0 +
          sA0 * iB1 + sA0 * iB0 + sA1 * iB1 + sA1 * iB0 +
          sB0 * iA1 + sB1 * iA1 + sB0 * iA0 + sB1 * iA0 := by
            nth_rw 1 [q1, q2, q3, q4]; rw [q1', q2', q3', q4']
      _ = (sA0 + sA1 + sB0 + sB1) * (iA0 + iA1 + iB0 + iB1) := by ring
  · rw [vWedge3_fin6, hV0, hV1, hV2, hV3, hV4, hV5]
    simp only [vTwist, vSym2_fin4, R, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
      one_mul, mul_one, vSingle_mul, two_smul]
    have p12 : sA0 * sB0 * ia * (sA0 * sB1 * ia) = sA0 * sA0 * ia := by
      calc _ = sA0 * sA0 * ia * (sB0 * sB1 * ia) := by ring
        _ = sA0 * sA0 * ia := by rw [hiaB, mul_one]
    have p13 : sA0 * sB0 * ia * (sA1 * sB0 * ia) = sB0 * sB0 * ia := by
      calc _ = sB0 * sB0 * ia * (sA0 * sA1 * ia) := by ring
        _ = sB0 * sB0 * ia := by rw [hiaA, mul_one]
    have p14 : sA0 * sB0 * ia * (sA1 * sB1 * ia) = 1 := by
      calc _ = (sA0 * sA1 * ia) * (sB0 * sB1 * ia) := by ring
        _ = 1 := by rw [hiaA, hiaB, mul_one]
    have p23 : sA0 * sB1 * ia * (sA1 * sB0 * ia) = 1 := by
      calc _ = (sA0 * sA1 * ia) * (sB0 * sB1 * ia) := by ring
        _ = 1 := by rw [hiaA, hiaB, mul_one]
    have p24 : sA0 * sB1 * ia * (sA1 * sB1 * ia) = sB1 * sB1 * ia := by
      calc _ = sB1 * sB1 * ia * (sA0 * sA1 * ia) := by ring
        _ = sB1 * sB1 * ia := by rw [hiaA, mul_one]
    have p34 : sA1 * sB0 * ia * (sA1 * sB1 * ia) = sA1 * sA1 * ia := by
      calc _ = sA1 * sA1 * ia * (sB0 * sB1 * ia) := by ring
        _ = sA1 * sA1 * ia := by rw [hiaB, mul_one]
    have t123 : sA0 * sB0 * ia * (sA0 * sB1 * ia * (sA1 * sB0 * ia)) = sA0 * sB0 * ia := by
      rw [p23, mul_one]
    have t124 : sA0 * sB0 * ia * (sA0 * sB1 * ia * (sA1 * sB1 * ia)) = sA0 * sB1 * ia := by
      calc _ = (sA0 * sB0 * ia * (sA1 * sB1 * ia)) * (sA0 * sB1 * ia) := by ring
        _ = sA0 * sB1 * ia := by rw [p14, one_mul]
    have t134 : sA0 * sB0 * ia * (sA1 * sB0 * ia * (sA1 * sB1 * ia)) = sA1 * sB0 * ia := by
      calc _ = (sA0 * sB0 * ia * (sA1 * sB1 * ia)) * (sA1 * sB0 * ia) := by ring
        _ = sA1 * sB0 * ia := by rw [p14, one_mul]
    have t234 : sA0 * sB1 * ia * (sA1 * sB0 * ia * (sA1 * sB1 * ia)) = sA1 * sB1 * ia := by
      calc _ = (sA0 * sB1 * ia * (sA1 * sB0 * ia)) * (sA1 * sB1 * ia) := by ring
        _ = sA1 * sB1 * ia := by rw [p23, one_mul]
    rw [t123, t124, t134, t234, p12, p13, p14, p23, p24, p34]
    have eA : ia * (sA0 * sA1) = 1 := by rw [mul_comm, hiaA]
    have eB : ia * (sB0 * sB1) = 1 := by rw [mul_comm, hiaB]
    linear_combination -2 * eA - 2 * eB

private lemma eq_5_3_line_two_planes {G : Type u} [CommGroup G] (A B : Fin 2 → G) (q : G)
    (hA : vDet A = q⁻¹) (hB : vDet B = q) :
    let R := concat122 1 A B
    vTwist (q ^ 3) (vSym2 R - vStd R + vSym2 (vDualTuple R) - vDual R) +
      (vSingle q + vSingle (q ^ 5)) * (vWedge2 R - vStd R) -
      (vSingle (q ^ 2) + vSingle (q ^ 4)) * (vEnd R - vStd R - vDual R) =
      (1 - vSingle q) * (1 - vSingle (q ^ 5)) := by
  intro R
  set AB := concat22 A B
  have hR := concat122_eval (1 : G) A B
  have hAB := concat22_eval A B
  have hStd : vStd R = 1 + vStd AB := by
    simp only [R, AB, vStd_fin5, vStd_fin4, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2,
      hAB.1, hAB.2.1, hAB.2.2.1, hAB.2.2.2, vSingle_one]
    ring
  have hDual : vDual R = 1 + vDual AB := by
    simp only [R, AB, vDual, vDualTuple, vStd_fin5, vStd_fin4, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1,
      hR.2.2.2.2, hAB.1, hAB.2.1, hAB.2.2.1, hAB.2.2.2, inv_one, vSingle_one]
    ring
  have hSym2 : vSym2 AB = vSym2 R - vStd R := by
    simp only [R, AB, vSym2_fin5, vSym2_fin4, vStd_fin5, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1,
      hR.2.2.2.2, hAB.1, hAB.2.1, hAB.2.2.1, hAB.2.2.2, one_mul, vSingle_one]
    ring
  have hSym2d : vSym2 (vDualTuple AB) = vSym2 (vDualTuple R) - vDual R := by
    simp only [R, AB, vSym2_fin5, vSym2_fin4, vDual, vDualTuple, vStd_fin5, hR.1, hR.2.1,
      hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2, hAB.1, hAB.2.1, hAB.2.2.1, hAB.2.2.2, inv_one, one_mul,
      vSingle_one]
    ring
  have hWedge : vWedge2 AB = vWedge2 R - vStd R + 1 := by
    simp only [R, AB, vWedge2_fin5, vWedge2_fin4, vStd_fin5, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1,
      hR.2.2.2.2, hAB.1, hAB.2.1, hAB.2.2.1, hAB.2.2.2, one_mul, vSingle_one]
    ring
  have hEnd : vEnd AB = vEnd R - vStd R - vDual R + 1 := by
    simp only [vEnd, hStd, hDual]
    ring
  have h42 := eq_4_2_det_equality A B
  simp only [hA, hB] at h42
  have e1 : q * ((q⁻¹) ^ 2)⁻¹ = q ^ 3 := by cgroup
  have e2 : q ^ 2 * (q⁻¹)⁻¹ = q ^ 3 := by cgroup
  have e3 : q * (q⁻¹)⁻¹ = q ^ 2 := by cgroup
  have e4 : (q ^ 2) ^ 2 = q ^ 4 := by cgroup
  rw [e1, e2, e3, e4] at h42
  have h42' : vTwist (q ^ 3) (vSym2 AB + vSym2 (vDualTuple AB)) +
      (vSingle q + vSingle (q ^ 5)) * vWedge2 AB -
      (vSingle (q ^ 2) + vSingle (q ^ 4)) * vEnd AB =
      (1 - vSingle (q ^ 2)) * (1 - vSingle (q ^ 4)) := by
    have hq1 : (1 + vSingle (q ^ 4)) * vSingle (q⁻¹)⁻¹ = vSingle q + vSingle (q ^ 5) := by
      rw [inv_inv, add_mul, one_mul, ← vSingle_mul]
      congr 2; cgroup
    simp only [vTwist] at h42 ⊢
    calc vSingle (q ^ 3) * (vSym2 AB + vSym2 (vDualTuple AB)) +
          (vSingle q + vSingle (q ^ 5)) * vWedge2 AB -
          (vSingle (q ^ 2) + vSingle (q ^ 4)) * vEnd AB
        = vSingle (q ^ 3) * vSym2 AB + vSingle (q ^ 3) * vSym2 (vDualTuple AB) +
          (1 + vSingle (q ^ 4)) * (vSingle (q⁻¹)⁻¹ * vWedge2 AB) -
          (vSingle (q ^ 2) + vSingle (q ^ 4)) * vEnd AB := by
            rw [← mul_assoc, hq1]; ring
      _ = (1 - vSingle (q ^ 2)) * (1 - vSingle (q ^ 4)) := h42
  rw [hSym2, hSym2d, hWedge, hEnd] at h42'
  have hq2 : vSingle (q ^ 2) = vSingle q ^ 2 := vSingle_pow q 2
  have hq4 : vSingle (q ^ 4) = vSingle q ^ 4 := vSingle_pow q 4
  have hq5 : vSingle (q ^ 5) = vSingle q ^ 5 := vSingle_pow q 5
  simp only [vTwist] at h42' ⊢
  rw [hq2, hq4, hq5] at h42' ⊢
  linear_combination h42'

private lemma eq_5_4_two_plus_three_selfdual {G : Type u} [CommGroup G] (A : Fin 2 → G) (c u : G) :
    let B : Fin 3 → G := ![c, u, c ^ 2 * u⁻¹]
    let R := concat23 A B
    let a := vDet A
    vWedge2 R - vTwist (a * c ^ 2) (vWedge2 (vDualTuple R)) -
      vTwist c (vStd R - vTwist a (vDual R)) = vSingle a - vSingle (c ^ 2) := by
  intro B R a
  have hR := concat23_eval A B
  have hB0 : B 0 = c := rfl
  have hB1 : B 1 = u := rfl
  have hB2 : B 2 = c ^ 2 * u⁻¹ := rfl
  have hStdR : vStd R = vStd A + vStd B := by
    simp only [R, vStd_fin5, vStd_fin2, vStd_fin3, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2]
    ring
  have hDualR : vDual R = vDual A + vDual B := by
    simp only [R, vDual, vDualTuple, vStd_fin5, vStd_fin2, vStd_fin3,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2]
    ring
  have hAdual : vSingle a * vDual A = vStd A := by
    simp only [a, vDet_fin2, vDual, vDualTuple, vStd_fin2, mul_add]
    have e0 : vSingle (A 0 * A 1) * vSingle (A 0)⁻¹ = vSingle (A 1) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e1 : vSingle (A 0 * A 1) * vSingle (A 1)⁻¹ = vSingle (A 0) := by
      rw [← vSingle_mul]; congr 1; cgroup
    rw [e0, e1, add_comm]
  have hBdual : vSingle (c ^ 2) * vDual B = vStd B := by
    simp only [vDual, vDualTuple, vStd_fin3, hB0, hB1, hB2, mul_add]
    have e0 : vSingle (c ^ 2) * vSingle c⁻¹ = vSingle c := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e1 : vSingle (c ^ 2) * vSingle u⁻¹ = vSingle (c ^ 2 * u⁻¹) := by
      rw [← vSingle_mul]
    have e2 : vSingle (c ^ 2) * vSingle (c ^ 2 * u⁻¹)⁻¹ = vSingle u := by
      rw [← vSingle_mul]; congr 1; cgroup
    rw [e0, e1, e2]; ring
  have hWedgeR : vWedge2 R = vSingle a + vSingle c * vStd B + vStd A * vStd B := by
    simp only [R, a, vWedge2_fin5, vDet_fin2, vStd_fin2, vStd_fin3,
      hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2, hB0, hB1, hB2]
    have e2 : u * (c ^ 2 * u⁻¹) = c * c := by cgroup
    rw [e2]
    simp only [vSingle_mul]
    ring
  have hWedgeRd : vSingle (a * c ^ 2) * vWedge2 (vDualTuple R) =
      vSingle (c ^ 2) + vSingle (a * c⁻¹) * vStd B + vStd A * vStd B := by
    have hraw : vWedge2 (vDualTuple R) =
        vSingle a⁻¹ + vSingle (c ^ 3)⁻¹ * vStd B + vDual A * vDual B := by
      simp only [R, a, vWedge2_fin5, vDualTuple, vDet_fin2, vStd_fin3, vDual, vStd_fin2,
        hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2, hB0, hB1, hB2]
      have ea : vSingle ((A 0)⁻¹ * (A 1)⁻¹) = vSingle (A 0 * A 1)⁻¹ := by congr 1; cgroup
      have eb0 : vSingle (c ^ 3)⁻¹ * vSingle c = vSingle (u⁻¹ * (c ^ 2 * u⁻¹)⁻¹) := by
        rw [← vSingle_mul]; congr 1; cgroup
      have eb1 : vSingle (c ^ 3)⁻¹ * vSingle u = vSingle (c⁻¹ * (c ^ 2 * u⁻¹)⁻¹) := by
        rw [← vSingle_mul]; congr 1; cgroup
      have eb2 : vSingle (c ^ 3)⁻¹ * vSingle (c ^ 2 * u⁻¹) = vSingle (c⁻¹ * u⁻¹) := by
        rw [← vSingle_mul]; congr 1; cgroup
      rw [mul_add, mul_add, eb0, eb1, eb2, ea]
      simp only [vSingle_mul]
      ring
    rw [hraw]
    have ea1 : vSingle (a * c ^ 2) * vSingle a⁻¹ = vSingle (c ^ 2) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have eb1 : vSingle (a * c ^ 2) * vSingle (c ^ 3)⁻¹ = vSingle (a * c⁻¹) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have eab : vSingle (a * c ^ 2) * (vDual A * vDual B) = vStd A * vStd B := by
      rw [vSingle_mul]
      calc vSingle a * vSingle (c ^ 2) * (vDual A * vDual B)
          = (vSingle a * vDual A) * (vSingle (c ^ 2) * vDual B) := by ring
        _ = vStd A * vStd B := by rw [hAdual, hBdual]
    calc vSingle (a * c ^ 2) * (vSingle a⁻¹ + vSingle (c ^ 3)⁻¹ * vStd B + vDual A * vDual B)
        = (vSingle (a * c ^ 2) * vSingle a⁻¹) +
          (vSingle (a * c ^ 2) * vSingle (c ^ 3)⁻¹) * vStd B +
          vSingle (a * c ^ 2) * (vDual A * vDual B) := by ring
      _ = vSingle (c ^ 2) + vSingle (a * c⁻¹) * vStd B + vStd A * vStd B := by
          rw [ea1, eb1, eab]
  have hcaB : vSingle c * (vSingle a * vDual B) = vSingle (a * c⁻¹) * vStd B := by
    have e1 : vSingle c * vSingle a = vSingle (a * c⁻¹) * vSingle (c ^ 2) := by
      rw [← vSingle_mul, ← vSingle_mul]; congr 1; cgroup
    calc vSingle c * (vSingle a * vDual B)
        = (vSingle c * vSingle a) * vDual B := by ring
      _ = vSingle (a * c⁻¹) * (vSingle (c ^ 2) * vDual B) := by rw [e1, mul_assoc]
      _ = vSingle (a * c⁻¹) * vStd B := by rw [hBdual]
  simp only [vTwist]
  rw [hWedgeR, hWedgeRd, hStdR, hDualR]
  calc vSingle a + vSingle c * vStd B + vStd A * vStd B -
        (vSingle (c ^ 2) + vSingle (a * c⁻¹) * vStd B + vStd A * vStd B) -
        vSingle c * (vStd A + vStd B - vSingle a * (vDual A + vDual B))
      = vSingle a - vSingle (c ^ 2) - vSingle (a * c⁻¹) * vStd B +
        vSingle c * (vSingle a * vDual A - vStd A) +
        vSingle c * (vSingle a * vDual B) := by ring
    _ = vSingle a - vSingle (c ^ 2) := by rw [hAdual, hcaB]; ring

theorem eq_4_4_kim_exterior_and_rank5_identities :
    (∀ {G : Type u} [CommGroup G] (A B : Fin 2 → G) (a : G),
      vDet A = a → vDet B = a →
      let R := concat22 A B
      let V := kimExtSqTuple R a
      vStd V = 2 • (1 : VList G) + vTwist a⁻¹ (vStd A * vStd B) ∧
      1 + vWedge2 V = vEnd R ∧
      vWedge3 V = 2 • vTwist a⁻¹ (vSym2 R)) ∧
    (∀ {G : Type u} [CommGroup G] (A B : Fin 2 → G) (q : G),
      vDet A = q⁻¹ → vDet B = q →
      let R := concat122 1 A B
      vTwist (q ^ 3) (vSym2 R - vStd R + vSym2 (vDualTuple R) - vDual R) +
        (vSingle q + vSingle (q ^ 5)) * (vWedge2 R - vStd R) -
        (vSingle (q ^ 2) + vSingle (q ^ 4)) * (vEnd R - vStd R - vDual R) =
        (1 - vSingle q) * (1 - vSingle (q ^ 5))) ∧
    (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (c u : G),
      let B : Fin 3 → G := ![c, u, c ^ 2 * u⁻¹]
      let R := concat23 A B
      let a := vDet A
      vWedge2 R - vTwist (a * c ^ 2) (vWedge2 (vDualTuple R)) -
        vTwist c (vStd R - vTwist a (vDual R)) = vSingle a - vSingle (c ^ 2)) :=
  ⟨fun A B a hA hB => eq_4_4_kim_exterior A B a hA hB,
   fun A B q hA hB => eq_5_3_line_two_planes A B q hA hB,
   fun A c u => eq_5_4_two_plus_three_selfdual A c u⟩

/-! ### Theorem 4: Eq. (7.3) Type-`E₆` Triple Cancellation & Order Contradiction -/

private lemma sym3_ad_identity {G : Type u} [CommGroup G] (A : Fin 2 → G) :
    vStd A * vAd A = vStd A + vTwist (vDet A)⁻¹ (vSym3 A) := by
  set s0 := vSingle (A 0); set s1 := vSingle (A 1)
  set i0 := vSingle (A 0)⁻¹; set i1 := vSingle (A 1)⁻¹
  have h0 : s0 * i0 = 1 := vSingle_mul_inv (A 0)
  have h1 : s1 * i1 = 1 := vSingle_mul_inv (A 1)
  simp only [vAd, vEnd, vStd_fin2, vDual, vDualTuple, vTwist, vDet_fin2, vSym3_fin2,
    mul_inv_rev, vSingle_mul]
  have e0 : i1 * i0 * (s0 * s0 * s0) = s0 * s0 * i1 := by
    calc _ = (s0 * i0) * (s0 * s0 * i1) := by ring
      _ = s0 * s0 * i1 := by rw [h0, one_mul]
  have e1 : i1 * i0 * (s0 * s0 * s1) = s0 := by
    calc _ = (s0 * i0) * (s1 * i1) * s0 := by ring
      _ = s0 := by rw [h0, h1]; ring
  have e2 : i1 * i0 * (s0 * s1 * s1) = s1 := by
    calc _ = (s0 * i0) * (s1 * i1) * s1 := by ring
      _ = s1 := by rw [h0, h1]; ring
  have e3 : i1 * i0 * (s1 * s1 * s1) = s1 * s1 * i0 := by
    calc _ = (s1 * i1) * (s1 * s1 * i0) := by ring
      _ = s1 * s1 * i0 := by rw [h1, one_mul]
  have hend : (s0 + s1) * (i0 + i1) - 1 = s0 * i1 + s1 * i0 + 1 := by
    calc (s0 + s1) * (i0 + i1) - 1
        = (s0 * i0) + (s1 * i1) + s0 * i1 + s1 * i0 - 1 := by ring
      _ = s0 * i1 + s1 * i0 + 1 := by rw [h0, h1]; ring
  have hlhs : (s0 + s1) * (s0 * i1 + s1 * i0 + 1) =
      s0 + s1 + (s0 * s0 * i1 + s0 + s1 + s1 * s1 * i0) := by
    calc (s0 + s1) * (s0 * i1 + s1 * i0 + 1)
        = s0 + s1 + s0 * s0 * i1 + s1 * s1 * i0 + s0 * (s1 * i1) + s1 * (s0 * i0) := by ring
      _ = s0 + s1 + (s0 * s0 * i1 + s0 + s1 + s1 * s1 * i0) := by rw [h0, h1]; ring
  rw [hend, hlhs, mul_add, mul_add, mul_add, e0, e1, e2, e3]

private lemma eq_7_3_e6_triple_cancel {G : Type u} [CommGroup G] (A : Fin 2 → G) (B : Fin 3 → G) :
    let R := concat23 A B
    let a := vDet A
    let b := vDet B
    let ν := a * b⁻¹
    vTwist ν (vDual A * vWedge2 R) - vTwist a (vWedge2 (vDualTuple R)) =
      -1 + vTwist ν (vAd A * vStd R) - vTwist b⁻¹ (vSym3 A) := by
  intro R a b ν
  have hR := concat23_eval A B
  have hStdR : vStd R = vStd A + vStd B := by
    simp only [R, vStd_fin5, vStd_fin2, vStd_fin3, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2]
    ring
  have hWedgeB : vWedge2 R = vSingle a + vTwist b (vDual B) + vStd A * vStd B := by
    simp only [R, a, b, vWedge2_fin5, vDet_fin2, vDet_fin3, vTwist, vDual, vDualTuple,
      vStd_fin2, vStd_fin3, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2]
    have e0 : vSingle (B 0 * B 1 * B 2) * vSingle (B 0)⁻¹ = vSingle (B 1 * B 2) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e1 : vSingle (B 0 * B 1 * B 2) * vSingle (B 1)⁻¹ = vSingle (B 0 * B 2) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e2 : vSingle (B 0 * B 1 * B 2) * vSingle (B 2)⁻¹ = vSingle (B 0 * B 1) := by
      rw [← vSingle_mul]; congr 1; cgroup
    rw [mul_add, mul_add, e0, e1, e2]
    simp only [vSingle_mul]
    ring
  have hWedgeRd : vWedge2 (vDualTuple R) =
      vSingle a⁻¹ + vTwist b⁻¹ (vStd B) + vDual A * vDual B := by
    simp only [R, a, b, vWedge2_fin5, vDet_fin2, vDet_fin3, vTwist, vDual, vDualTuple,
      vStd_fin2, vStd_fin3, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2]
    have e0 : vSingle (B 0 * B 1 * B 2)⁻¹ * vSingle (B 0) = vSingle ((B 1)⁻¹ * (B 2)⁻¹) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e1 : vSingle (B 0 * B 1 * B 2)⁻¹ * vSingle (B 1) = vSingle ((B 0)⁻¹ * (B 2)⁻¹) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e2 : vSingle (B 0 * B 1 * B 2)⁻¹ * vSingle (B 2) = vSingle ((B 0)⁻¹ * (B 1)⁻¹) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have ea : vSingle ((A 0)⁻¹ * (A 1)⁻¹) = vSingle (A 0 * A 1)⁻¹ := by congr 1; cgroup
    rw [mul_add, mul_add, e0, e1, e2, ea]
    simp only [vSingle_mul]
    ring
  have hAdual : vSingle a * vDual A = vStd A := by
    simp only [a, vDet_fin2, vDual, vDualTuple, vStd_fin2, mul_add]
    have e0 : vSingle (A 0 * A 1) * vSingle (A 0)⁻¹ = vSingle (A 1) := by
      rw [← vSingle_mul]; congr 1; cgroup
    have e1 : vSingle (A 0 * A 1) * vSingle (A 1)⁻¹ = vSingle (A 0) := by
      rw [← vSingle_mul]; congr 1; cgroup
    rw [e0, e1, add_comm]
  have hνb : vSingle ν * vSingle b = vSingle a := by
    rw [← vSingle_mul]; congr 1; simp only [ν]; cgroup
  have haai : vSingle a * vSingle a⁻¹ = 1 := vSingle_mul_inv a
  have hab : vSingle a * vSingle b⁻¹ = vSingle ν := by rw [← vSingle_mul]
  have hEndA : vDual A * vStd A = vAd A + 1 := by
    simp [vAd, vEnd, mul_comm]
  have hSym3 := sym3_ad_identity A
  have hνai : vSingle ν * vSingle a⁻¹ = vSingle b⁻¹ := by
    rw [← vSingle_mul]; congr 1; simp only [ν]; cgroup
  simp only [vTwist] at hWedgeB hWedgeRd hSym3 ⊢
  rw [hWedgeB, hWedgeRd, hStdR]
  calc vSingle ν * (vDual A * (vSingle a + vSingle b * vDual B + vStd A * vStd B)) -
        vSingle a * (vSingle a⁻¹ + vSingle b⁻¹ * vStd B + vDual A * vDual B)
      = vSingle ν * (vSingle a * vDual A) + (vSingle ν * vSingle b) * (vDual A * vDual B) +
        vSingle ν * ((vDual A * vStd A) * vStd B) -
        (vSingle a * vSingle a⁻¹ + (vSingle a * vSingle b⁻¹) * vStd B +
         vSingle a * (vDual A * vDual B)) := by ring
    _ = vSingle ν * vStd A - 1 + vSingle ν * (vAd A * vStd B) := by
        rw [hAdual, hνb, hEndA, haai, hab]; ring
    _ = -1 + vSingle ν * (vAd A * (vStd A + vStd B)) - vSingle ν * (vStd A * vAd A - vStd A) := by
        ring
    _ = -1 + vSingle ν * (vAd A * (vStd A + vStd B)) -
        vSingle ν * (vSingle a⁻¹ * vSym3 A) := by
        rw [hSym3]; ring
    _ = -1 + vSingle ν * (vAd A * (vStd A + vStd B)) - vSingle b⁻¹ * vSym3 A := by
        rw [← mul_assoc (vSingle ν) (vSingle a⁻¹), hνai]

private lemma eq_7_3_order_contradiction {G : Type u} [CommGroup G]
    (A : Fin 2 → G) (B : Fin 3 → G) (ord : OrdHom G)
    (h1 : ord (vTwist (vDet A * (vDet B)⁻¹) (vDual A * vWedge2 (concat23 A B))) ≤ 0)
    (h2 : ord (vTwist (vDet A) (vWedge2 (vDualTuple (concat23 A B)))) = 0)
    (h3 : ord 1 = -1)
    (h4 : ord (vTwist (vDet A * (vDet B)⁻¹) (vAd A * vStd (concat23 A B))) = 0)
    (h5 : ord (vTwist (vDet B)⁻¹ (vSym3 A)) ≤ 0) : False := by
  have heq := congrArg ord (eq_7_3_e6_triple_cancel A B)
  simp only [map_sub, map_add, map_neg] at heq
  omega

theorem eq_7_3_e6_triple_cancellation_and_order_contradiction :
    (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G),
      vStd A * vAd A = vStd A + vTwist (vDet A)⁻¹ (vSym3 A)) ∧
    (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (B : Fin 3 → G),
      let R := concat23 A B
      let a := vDet A
      let b := vDet B
      let ν := a * b⁻¹
      vTwist ν (vDual A * vWedge2 R) - vTwist a (vWedge2 (vDualTuple R)) =
        -1 + vTwist ν (vAd A * vStd R) - vTwist b⁻¹ (vSym3 A)) ∧
    (∀ {G : Type u} [CommGroup G] (A : Fin 2 → G) (B : Fin 3 → G) (ord : OrdHom G),
      let R := concat23 A B
      let a := vDet A
      let b := vDet B
      let ν := a * b⁻¹
      ord (vTwist ν (vDual A * vWedge2 R)) ≤ 0 →
      ord (vTwist a (vWedge2 (vDualTuple R))) = 0 →
      ord 1 = -1 →
      ord (vTwist ν (vAd A * vStd R)) = 0 →
      ord (vTwist b⁻¹ (vSym3 A)) ≤ 0 →
      False) :=
  ⟨fun A => sym3_ad_identity A,
   fun A B => eq_7_3_e6_triple_cancel A B,
   fun A B ord h1 h2 h3 h4 h5 => eq_7_3_order_contradiction A B ord h1 h2 h3 h4 h5⟩

end AutomorphicGaloisIrred
