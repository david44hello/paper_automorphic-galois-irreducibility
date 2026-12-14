/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import AutomorphicGaloisIrred.Core
import AutomorphicGaloisIrred.PfaffianObstruction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# `Sym⁴(SL₂)` Exclusion, `SO₅` Cayley Square Class, and 5-Square Quadratic Form Engine (§6.1--§6.2)

Unconditional pure-Mathlib `v4.35.0` proofs for:
1. `eq_6_2_sym4_closed_and_so5_cayley_square_class` (Eq. (6.2) `Sym⁴(SL₂)` closed polynomial
   + symmetric expression + `ℚ` `SO₄` witness, and Eq. (6.4) `SO₅` Cayley construction
   `[D(g)] = [det Q / q₀]`).
2. `five_square_form_two_square_classes` (Lemma 6.2 quadratic-form obstruction: a 5-variable
   diagonal form with constant nonzero square class over a char-0 field forces every positive
   integer — and with `√(-1)` every nonzero element — to be a square).
-/

@[expose] public section

namespace AutomorphicGaloisIrred

universe u

open scoped BigOperators Matrix

/-! ### Private Block-Matrix Algebra for `block14` -/

private lemma block14_one {R : Type u} [CommRing R] :
    (1 : Matrix (Fin 5) (Fin 5) R) = block14 1 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [block14]
  · simp [block14, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero j')]
  · simp [block14, Matrix.one_apply, Fin.succ_ne_zero i']
  · simp [block14, Matrix.one_apply]

private lemma block14_add {R : Type u} [CommRing R] (a b : R) (A B : Matrix (Fin 4) (Fin 4) R) :
    block14 a A + block14 b B = block14 (a + b) (A + B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [block14]

private lemma block14_sub {R : Type u} [CommRing R] (a b : R) (A B : Matrix (Fin 4) (Fin 4) R) :
    block14 a A - block14 b B = block14 (a - b) (A - B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [block14]

private lemma block14_transpose {R : Type u} [CommRing R] (a : R) (A : Matrix (Fin 4) (Fin 4) R) :
    (block14 a A)ᵀ = block14 a Aᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [block14]

private lemma block14_mul {R : Type u} [CommRing R] (a b : R) (A B : Matrix (Fin 4) (Fin 4) R) :
    block14 a A * block14 b B = block14 (a * b) (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [block14, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma block14_det {R : Type u} [CommRing R] (a : R) (A : Matrix (Fin 4) (Fin 4) R) :
    (block14 a A).det = a * A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h00 : block14 a A 0 0 = a := by simp [block14]
  have h0s : ∀ j : Fin 4, block14 a A 0 j.succ = 0 := by intro j; simp [block14]
  have hsub : (block14 a A).submatrix Fin.succ (Fin.succAbove 0) = A := by
    ext i j; simp [block14]
  simp only [Fin.val_zero, pow_zero, one_mul, h00, h0s, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, hsub]

private lemma block14_inv {K : Type u} [Field K] (a : K) (A : Matrix (Fin 4) (Fin 4) K)
    (ha : a ≠ 0) (hA : A.det ≠ 0) :
    (block14 a A)⁻¹ = block14 a⁻¹ A⁻¹ := by
  have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hmul : block14 a A * block14 a⁻¹ A⁻¹ = 1 := by
    rw [block14_mul, mul_inv_cancel₀ ha, Matrix.mul_nonsing_inv _ hunitA, ← block14_one]
  exact Matrix.inv_eq_right_inv hmul

private lemma symm_inv_transpose {K : Type u} [Field K] (Q : Matrix (Fin 4) (Fin 4) K)
    (hQsym : Qᵀ = Q) (hQdet : Q.det ≠ 0) :
    (Q⁻¹)ᵀ = Q⁻¹ := by
  have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
  have hmul : Q * (Q⁻¹)ᵀ = 1 := by
    calc
      Q * (Q⁻¹)ᵀ = Qᵀ * (Q⁻¹)ᵀ := by rw [hQsym]
      _ = (Q⁻¹ * Q)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (1 : Matrix (Fin 4) (Fin 4) K)ᵀ := by rw [Matrix.nonsing_inv_mul _ hunitQ]
      _ = 1 := Matrix.transpose_one
  exact (Matrix.inv_eq_right_inv hmul).symm

/-! ### Public Theorems (Verbatim `Challenge.lean` Signatures) -/

/-- Sections 6.1--6.2, Eqs. (6.2) and (6.4) (`Sym⁴(SL₂)` exclusion and `SO₅` Cayley square class). -/
theorem eq_6_2_sym4_closed_and_so5_cayley_square_class :
    (∀ {K : Type u} [Field K] (x : K), x ≠ 0 → sym4Poly (x + x⁻¹) (x ^ 2 + (x ^ 2)⁻¹) = 0) ∧
    (∀ {R : Type u} [CommRing R] (u z : R), sym4Poly u z = sym4SymmetricPoly (u + z) (u * z)) ∧
    sym4Poly ((5 : ℚ) / 2) ((10 : ℚ) / 3) ≠ 0 ∧
    (∀ {K : Type u} [Field K] (q0 : K) (Q_H B : Matrix (Fin 4) (Fin 4) K),
      (2 : K) ≠ 0 → q0 ≠ 0 → Q_Hᵀ = Q_H → Q_H.det ≠ 0 →
      isSkewSymm B → B.det ≠ 0 → (1 + Q_H⁻¹ * B).det ≠ 0 →
      let Q := block14 q0 Q_H
      let X := block14 (0 : K) (Q_H⁻¹ * B)
      let g := cayleyMat X
      isQOrthogonal Q g ∧
      g.det = 1 ∧
      g = block14 (1 : K) (cayleyMat (Q_H⁻¹ * B)) ∧
      (1 + cayleyMat (Q_H⁻¹ * B)).det ≠ 0 ∧
      charPolyRatioD g.charpoly = B.det / Q_H.det ∧
      sameSquareClass (charPolyRatioD g.charpoly) (Q.det / q0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ x hx
    rw [sym4Poly]
    have h0 : (x + x⁻¹) ^ 2 - 2 - (x ^ 2 + (x ^ 2)⁻¹) = 0 := by
      field_simp [hx]
      ring
    rw [h0, zero_mul]
  · intro R _ u z
    rw [sym4Poly, sym4SymmetricPoly]
    ring
  · rw [sym4Poly]
    norm_num
  · intro K _ q0 Q_H B h2 hq0 hQsym hQdet hBskew hBdet h1pXdet
    dsimp only
    set X_H : Matrix (Fin 4) (Fin 4) K := Q_H⁻¹ * B
    set g_H : Matrix (Fin 4) (Fin 4) K := cayleyMat X_H
    have hunitQ : IsUnit Q_H.det := isUnit_iff_ne_zero.mpr hQdet
    have hunit1p : IsUnit (1 + X_H).det := isUnit_iff_ne_zero.mpr h1pXdet
    have hQinvT : (Q_H⁻¹)ᵀ = Q_H⁻¹ := symm_inv_transpose Q_H hQsym hQdet
    have hQX : Q_H * X_H = B := by
      change Q_H * (Q_H⁻¹ * B) = B
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunitQ, Matrix.one_mul]
    have hXTQ : X_Hᵀ * Q_H = -B := by
      change (Q_H⁻¹ * B)ᵀ * Q_H = -B
      rw [Matrix.transpose_mul, hBskew.1, hQinvT, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hunitQ, Matrix.mul_one]
    have h1pX_eq : (1 : Matrix (Fin 5) (Fin 5) K) + block14 0 X_H = block14 1 (1 + X_H) := by
      rw [block14_one, block14_add, add_zero]
    have h1mX_eq : (1 : Matrix (Fin 5) (Fin 5) K) - block14 0 X_H = block14 1 (1 - X_H) := by
      rw [block14_one, block14_sub, sub_zero]
    have hg_eq : cayleyMat (block14 (0 : K) X_H) = block14 (1 : K) g_H := by
      rw [cayleyMat, h1mX_eq, h1pX_eq, block14_inv (1 : K) (1 + X_H) one_ne_zero h1pXdet,
        block14_mul, inv_one, mul_one]
      rfl
    have hgH_Qorth : isQOrthogonal Q_H g_H := by
      rw [isQOrthogonal]
      have hmid : (1 - X_H)ᵀ * Q_H * (1 - X_H) = (1 + X_H)ᵀ * Q_H * (1 + X_H) := by
        calc
          (1 - X_H)ᵀ * Q_H * (1 - X_H)
              = Q_H - Q_H * X_H - X_Hᵀ * Q_H + X_Hᵀ * Q_H * X_H := by
                simp only [Matrix.transpose_sub, Matrix.transpose_one]; noncomm_ring
          _ = Q_H + X_Hᵀ * Q_H * X_H := by rw [hQX, hXTQ]; abel
          _ = Q_H + Q_H * X_H + X_Hᵀ * Q_H + X_Hᵀ * Q_H * X_H := by rw [hQX, hXTQ]; abel
          _ = (1 + X_H)ᵀ * Q_H * (1 + X_H) := by
                simp only [Matrix.transpose_add, Matrix.transpose_one]; noncomm_ring
      have hinvT : ((1 + X_H)⁻¹)ᵀ * (1 + X_H)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hunit1p, Matrix.transpose_one]
      calc
        g_Hᵀ * Q_H * g_H
            = (((1 - X_H) * (1 + X_H)⁻¹)ᵀ) * Q_H * ((1 - X_H) * (1 + X_H)⁻¹) := rfl
        _ = ((1 + X_H)⁻¹)ᵀ * ((1 - X_H)ᵀ * Q_H * (1 - X_H)) * (1 + X_H)⁻¹ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = ((1 + X_H)⁻¹)ᵀ * ((1 + X_H)ᵀ * Q_H * (1 + X_H)) * (1 + X_H)⁻¹ := by rw [hmid]
        _ = (((1 + X_H)⁻¹)ᵀ * (1 + X_H)ᵀ) * Q_H * ((1 + X_H) * (1 + X_H)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = Q_H := by rw [hinvT, Matrix.one_mul, Matrix.mul_nonsing_inv _ hunit1p, Matrix.mul_one]
    have hg_Qorth : isQOrthogonal (block14 q0 Q_H) (cayleyMat (block14 (0 : K) X_H)) := by
      rw [isQOrthogonal, hg_eq, block14_transpose, block14_mul, block14_mul, one_mul, mul_one,
        hgH_Qorth]
    have hdet_eq : (1 - X_H).det = (1 + X_H).det := by
      have h1 : Q_H * (1 - X_H) = (Q_H * (1 + X_H))ᵀ := by
        calc
          Q_H * (1 - X_H) = Q_H - Q_H * X_H := by rw [Matrix.mul_sub, Matrix.mul_one]
          _ = Q_H - B := by rw [hQX]
          _ = Q_Hᵀ + Bᵀ := by rw [hQsym, hBskew.1]; abel
          _ = (Q_H + B)ᵀ := (Matrix.transpose_add _ _).symm
          _ = (Q_H * (1 + X_H))ᵀ := by rw [Matrix.mul_add, Matrix.mul_one, hQX]
      have h2' := congrArg Matrix.det h1
      rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul] at h2'
      exact mul_left_cancel₀ hQdet h2'
    have hgH_det : g_H.det = 1 := by
      rw [show g_H = (1 - X_H) * (1 + X_H)⁻¹ from rfl, Matrix.det_mul, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv', hdet_eq, mul_inv_cancel₀ h1pXdet]
    have hg_det : (cayleyMat (block14 (0 : K) X_H)).det = 1 := by
      rw [hg_eq, block14_det, one_mul, hgH_det]
    have h1pgH_mul : (1 + g_H) * (1 + X_H) = (2 : K) • (1 : Matrix (Fin 4) (Fin 4) K) := by
      have hgH_mul : g_H * (1 + X_H) = 1 - X_H := by
        rw [show g_H = (1 - X_H) * (1 + X_H)⁻¹ from rfl, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hunit1p, Matrix.mul_one]
      calc
        (1 + g_H) * (1 + X_H) = (1 + X_H) + g_H * (1 + X_H) := by rw [Matrix.add_mul, Matrix.one_mul]
        _ = (1 + X_H) + (1 - X_H) := by rw [hgH_mul]
        _ = (1 : Matrix (Fin 4) (Fin 4) K) + 1 := by abel
        _ = (2 : K) • (1 : Matrix (Fin 4) (Fin 4) K) := by rw [two_smul]
    have h1mgH_mul : (1 - g_H) * (1 + X_H) = (2 : K) • X_H := by
      have hgH_mul : g_H * (1 + X_H) = 1 - X_H := by
        rw [show g_H = (1 - X_H) * (1 + X_H)⁻¹ from rfl, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hunit1p, Matrix.mul_one]
      calc
        (1 - g_H) * (1 + X_H) = (1 + X_H) - g_H * (1 + X_H) := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = (1 + X_H) - (1 - X_H) := by rw [hgH_mul]
        _ = X_H + X_H := by abel
        _ = (2 : K) • X_H := by rw [two_smul]
    have h1pgH_det_mul : (1 + g_H).det * (1 + X_H).det = (2 : K) ^ 4 := by
      have h := congrArg Matrix.det h1pgH_mul
      simpa [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] using h
    have h1mgH_det_mul : (1 - g_H).det * (1 + X_H).det = (2 : K) ^ 4 * X_H.det := by
      have h := congrArg Matrix.det h1mgH_mul
      simpa [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] using h
    have h1pgH_det_ne : (1 + g_H).det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h1pgH_det_mul
      exact pow_ne_zero 4 h2 h1pgH_det_mul.symm
    have hD_eq : charPolyRatioD (cayleyMat (block14 (0 : K) X_H)).charpoly = B.det / Q_H.det := by
      rw [hg_eq, (pfaffian4_det_congruence_and_cayley_formula.2.2.2 g_H h2 h1pgH_det_ne).1]
      have h24 : (2 : K) ^ 4 ≠ 0 := pow_ne_zero 4 h2
      have hrat : (1 - g_H).det / (1 + g_H).det = X_H.det := by
        rw [div_eq_iff h1pgH_det_ne]
        apply mul_right_cancel₀ h1pXdet
        calc
          (1 - g_H).det * (1 + X_H).det = (2 : K) ^ 4 * X_H.det := h1mgH_det_mul
          _ = X_H.det * (2 : K) ^ 4 := mul_comm _ _
          _ = X_H.det * ((1 + g_H).det * (1 + X_H).det) := by rw [h1pgH_det_mul]
          _ = X_H.det * (1 + g_H).det * (1 + X_H).det := by rw [mul_assoc]
      rw [hrat]
      change (Q_H⁻¹ * B).det = B.det / Q_H.det
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_comm, div_eq_mul_inv]
    have hsq : sameSquareClass (charPolyRatioD (cayleyMat (block14 (0 : K) X_H)).charpoly)
        ((block14 q0 Q_H).det / q0) := by
      rw [hD_eq, block14_det, mul_div_cancel_left₀ _ hq0]
      have hBpf : B.det = pfaffian4 B ^ 2 := pfaffian4_det_congruence_and_cayley_formula.1 B hBskew
      have hpf_ne : pfaffian4 B ≠ 0 := by
        intro h0
        apply hBdet
        rw [hBpf, h0, zero_pow (by norm_num)]
      refine ⟨pfaffian4 B / Q_H.det, div_ne_zero hpf_ne hQdet, ?_⟩
      rw [hBpf]
      field_simp [hQdet]
    exact ⟨hg_Qorth, hg_det, hg_eq, h1pgH_det_ne, hD_eq, hsq⟩

/-- Section 6.2, Lemma 6.2 quadratic-form obstruction (Five-variable diagonal form square classes). -/
theorem five_square_form_two_square_classes :
    (∀ {K : Type u} [Field K] [CharZero K] (c : Fin 5 → K),
      (∀ i, c i ≠ 0) →
      (∀ x : Fin 5 → K, diagForm5 c x ≠ 0 → sameSquareClass (diagForm5 c x) (c 0)) →
      ∀ n : ℕ, 0 < n → ∃ r : K, (n : K) = r ^ 2) ∧
    (∀ {K : Type u} [Field K] [CharZero K] (c : Fin 5 → K),
      (∀ i, c i ≠ 0) →
      (∀ x : Fin 5 → K, diagForm5 c x ≠ 0 → sameSquareClass (diagForm5 c x) (c 0)) →
      (∃ i : K, i ^ 2 = -1) →
      (∀ a : K, ∃ u v : K, u ^ 2 - v ^ 2 = a) ∧
      (∀ a : K, a ≠ 0 → ∃ r : K, a = r ^ 2)) := by
  have hsum2 : ∀ {K : Type u} [Field K] (c : Fin 5 → K),
      (∀ i, c i ≠ 0) →
      (∀ x : Fin 5 → K, diagForm5 c x ≠ 0 → sameSquareClass (diagForm5 c x) (c 0)) →
      ∀ u v : K, u ^ 2 + v ^ 2 ≠ 0 → ∃ r : K, u ^ 2 + v ^ 2 = r ^ 2 := by
    intro K _ c hc hconst u v huv
    have h1 : diagForm5 c ![0, 1, 0, 0, 0] = c 1 := by
      simp [diagForm5, Fin.sum_univ_five]
    have hsc1 : sameSquareClass (c 1) (c 0) := by
      rw [← h1]
      exact hconst ![0, 1, 0, 0, 0] (by rw [h1]; exact hc 1)
    rcases hsc1 with ⟨s1, hs1ne, hs1⟩
    let x : Fin 5 → K := ![u, v / s1, 0, 0, 0]
    have hval : diagForm5 c x = c 0 * (u ^ 2 + v ^ 2) := by
      simp only [diagForm5, Fin.sum_univ_five, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hs1]
      field_simp [hs1ne]
      ring
    have hne : diagForm5 c x ≠ 0 := by
      rw [hval]
      exact mul_ne_zero (hc 0) huv
    rcases hconst x hne with ⟨r, _, hr⟩
    rw [hval] at hr
    exact ⟨r, mul_left_cancel₀ (hc 0) hr⟩
  refine ⟨?_, ?_⟩
  · intro K _ _ c hc hconst n hn
    induction n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ k ih =>
      rcases k with _ | k'
      · exact ⟨1, by norm_num⟩
      · rcases ih (Nat.succ_pos k') with ⟨r, hr⟩
        have hpos : (0 : ℕ) < k' + 2 := Nat.succ_pos _
        have hne : ((k' + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        have heq : r ^ 2 + (1 : K) ^ 2 = ((k' + 2 : ℕ) : K) := by
          rw [← hr]
          push_cast
          ring
        have hsq := hsum2 c hc hconst r 1 (by rw [heq]; exact hne)
        rcases hsq with ⟨s, hs⟩
        exact ⟨s, by rw [← heq, hs]⟩
  · intro K _ _ c hc hconst ⟨i, hi⟩
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hhyp : ∀ a : K, ∃ u v : K, u ^ 2 - v ^ 2 = a := by
      intro a
      refine ⟨(a + 1) / 2, (a - 1) / 2, ?_⟩
      field_simp [h2ne]
      ring
    refine ⟨hhyp, fun a ha => ?_⟩
    rcases hhyp a with ⟨u, v, huv⟩
    have heq : u ^ 2 + (i * v) ^ 2 = a := by
      calc
        u ^ 2 + (i * v) ^ 2 = u ^ 2 + i ^ 2 * v ^ 2 := by ring
        _ = u ^ 2 + (-1) * v ^ 2 := by rw [hi]
        _ = u ^ 2 - v ^ 2 := by ring
        _ = a := huv
    rcases hsum2 c hc hconst u (i * v) (by rw [heq]; exact ha) with ⟨r, hr⟩
    exact ⟨r, by rw [← heq, hr]⟩

end AutomorphicGaloisIrred
