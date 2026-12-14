/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import AutomorphicGaloisIrred.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# Pfaffian Square-Class Obstruction and Cayley Transform Engine (§6.2, §6.5)

Unconditional pure-Mathlib `v4.35.0` proofs for the three Pfaffian & Cayley engines:
1. `pfaffian4_det_congruence_and_cayley_formula` (`C.det = Pf(C)²`, `Pf(U C Uᵀ) = det(U) Pf(C)`,
   Cayley skew-symmetry, and `charPolyRatioD ((block14 1 W).charpoly) = (1-W).det/(1+W).det = (cayleyMat W).det`).
2. `lem_6_1_pfaffian_ratio_galois_descent` (Lemma 6.1: Galois invariance of `Pf(C_v)/Pf(C_w)`
   under a common orthogonal intertwiner `U`).
3. `eq_6_7_two_plane_pfaffian_and_adjoint_square_root` (Eq. (6.7): two-plane `det(I ∓ W)`
   factorization, `D_v`, and adjoint-trace square root).
-/

@[expose] public section

namespace AutomorphicGaloisIrred

universe u

open scoped BigOperators Matrix

/-! ### Private Helpers for `4 × 4` Determinants, Pfaffians, and Block Characteristic Polynomials -/

private lemma det_fin4_expand {R : Type u} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove_zero]
  simp only [Fin.succAbove, Fin.lt_def, Fin.coe_ofNat_eq_mod]
  norm_num
  ring

private lemma skew_entry {R : Type u} [CommRing R] {C : Matrix (Fin 4) (Fin 4) R}
    (hC : isSkewSymm C) (i j : Fin 4) : C j i = -C i j := by
  have h := congr_fun (congr_fun hC.1 i) j
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h

private lemma pfaffian4_sq_eq_det {R : Type u} [CommRing R] (C : Matrix (Fin 4) (Fin 4) R)
    (hC : isSkewSymm C) : C.det = pfaffian4 C ^ 2 := by
  have h00 : C 0 0 = 0 := hC.2 0
  have h11 : C 1 1 = 0 := hC.2 1
  have h22 : C 2 2 = 0 := hC.2 2
  have h33 : C 3 3 = 0 := hC.2 3
  have h10 : C 1 0 = -C 0 1 := skew_entry hC 0 1
  have h20 : C 2 0 = -C 0 2 := skew_entry hC 0 2
  have h30 : C 3 0 = -C 0 3 := skew_entry hC 0 3
  have h21 : C 2 1 = -C 1 2 := skew_entry hC 1 2
  have h31 : C 3 1 = -C 1 3 := skew_entry hC 1 3
  have h32 : C 3 2 = -C 2 3 := skew_entry hC 2 3
  rw [det_fin4_expand, pfaffian4, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

private lemma congruence_entry {R : Type u} [CommRing R] (U C : Matrix (Fin 4) (Fin 4) R)
    (hC : isSkewSymm C) (i j : Fin 4) :
    (U * C * Uᵀ) i j =
      (U i 0 * U j 1 - U i 1 * U j 0) * C 0 1 +
      (U i 0 * U j 2 - U i 2 * U j 0) * C 0 2 +
      (U i 0 * U j 3 - U i 3 * U j 0) * C 0 3 +
      (U i 1 * U j 2 - U i 2 * U j 1) * C 1 2 +
      (U i 1 * U j 3 - U i 3 * U j 1) * C 1 3 +
      (U i 2 * U j 3 - U i 3 * U j 2) * C 2 3 := by
  have h00 : C 0 0 = 0 := hC.2 0
  have h11 : C 1 1 = 0 := hC.2 1
  have h22 : C 2 2 = 0 := hC.2 2
  have h33 : C 3 3 = 0 := hC.2 3
  have h10 : C 1 0 = -C 0 1 := skew_entry hC 0 1
  have h20 : C 2 0 = -C 0 2 := skew_entry hC 0 2
  have h30 : C 3 0 = -C 0 3 := skew_entry hC 0 3
  have h21 : C 2 1 = -C 1 2 := skew_entry hC 1 2
  have h31 : C 3 1 = -C 1 3 := skew_entry hC 1 3
  have h32 : C 3 2 = -C 2 3 := skew_entry hC 2 3
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

private lemma pfaffian4_congruence {R : Type u} [CommRing R] (U C : Matrix (Fin 4) (Fin 4) R)
    (hC : isSkewSymm C) : pfaffian4 (U * C * Uᵀ) = U.det * pfaffian4 C := by
  rw [pfaffian4, congruence_entry U C hC 0 1, congruence_entry U C hC 2 3,
    congruence_entry U C hC 0 2, congruence_entry U C hC 1 3,
    congruence_entry U C hC 0 3, congruence_entry U C hC 1 2,
    det_fin4_expand, pfaffian4]
  ring

private lemma cayleyMat_skew {K : Type u} [Field K] (W : Matrix (Fin 4) (Fin 4) K)
    (h2 : (2 : K) ≠ 0) (hW : isOrthogonal W) (hdet : (1 + W).det ≠ 0) :
    isSkewSymm (cayleyMat W) := by
  have hunit : IsUnit (1 + W).det := isUnit_iff_ne_zero.mpr hdet
  have hunitT : IsUnit (1 + Wᵀ).det := by
    rw [show (1 + Wᵀ : Matrix (Fin 4) (Fin 4) K) = (1 + W)ᵀ by simp]
    rwa [Matrix.det_transpose]
  have hCmul : cayleyMat W * (1 + W) = 1 - W := by
    rw [cayleyMat, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  have hTmul : (1 + Wᵀ) * (cayleyMat W)ᵀ = 1 - Wᵀ := by
    have h1 : ((cayleyMat W) * (1 + W))ᵀ = (1 - W)ᵀ := congrArg Matrix.transpose hCmul
    simpa [Matrix.transpose_mul] using h1
  have hmid : (1 + Wᵀ) * (cayleyMat W)ᵀ * (1 + W) = (1 + Wᵀ) * (-cayleyMat W) * (1 + W) := by
    rw [hTmul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hCmul]
    have hWW : Wᵀ * W = 1 := hW
    calc
      (1 - Wᵀ) * (1 + W) = 1 + W - Wᵀ - Wᵀ * W := by noncomm_ring
      _ = W - Wᵀ := by rw [hWW]; abel
      _ = -(1 - W + Wᵀ - Wᵀ * W) := by rw [hWW]; abel
      _ = -((1 + Wᵀ) * (1 - W)) := by noncomm_ring
  have htrans : (cayleyMat W)ᵀ = -cayleyMat W := by
    have h1 := congrArg (fun M => (1 + Wᵀ)⁻¹ * M * (1 + W)⁻¹) hmid
    simp only [Matrix.mul_assoc] at h1
    rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one, Matrix.mul_one] at h1
    have h2' := congrArg (fun M => M) h1
    rw [← Matrix.mul_assoc (1 + Wᵀ)⁻¹ (1 + Wᵀ), ← Matrix.mul_assoc (1 + Wᵀ)⁻¹ (1 + Wᵀ),
      Matrix.nonsing_inv_mul _ hunitT, Matrix.one_mul, Matrix.one_mul] at h2'
    exact h2'
  refine ⟨htrans, fun i => ?_⟩
  have hii : cayleyMat W i i = -cayleyMat W i i := by
    have h := congr_fun (congr_fun htrans i) i
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have h2c : (2 : K) * cayleyMat W i i = 0 := by
    calc
      (2 : K) * cayleyMat W i i = cayleyMat W i i + cayleyMat W i i := two_mul _
      _ = cayleyMat W i i + -cayleyMat W i i := by nth_rw 2 [hii]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2c).resolve_left h2

private lemma charpoly_block14 {R : Type u} [CommRing R] (a : R) (W : Matrix (Fin 4) (Fin 4) R) :
    (block14 a W).charpoly = (Polynomial.X - Polynomial.C a) * W.charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h00 : Matrix.charmatrix (block14 a W) 0 0 = Polynomial.X - Polynomial.C a := by
    simp [Matrix.charmatrix, block14]
  have h0s : ∀ j : Fin 4, Matrix.charmatrix (block14 a W) 0 j.succ = 0 := by
    intro j
    have hne : (0 : Fin 5) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
    simp [Matrix.charmatrix, block14, Matrix.diagonal, hne]
  have hsub : (Matrix.charmatrix (block14 a W)).submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.charmatrix W := by
    ext i j
    simp [Matrix.charmatrix, block14, Matrix.diagonal]
  simp only [Fin.val_zero, pow_zero, one_mul, h00, h0s, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, hsub]

private lemma charpoly_eval_eq_det {K : Type u} [Field K] (W : Matrix (Fin 4) (Fin 4) K) (c : K) :
    W.charpoly.eval c = (c • (1 : Matrix (Fin 4) (Fin 4) K) - W).det := by
  rw [Matrix.charpoly]
  change Polynomial.evalRingHom c (Matrix.charmatrix W).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.charmatrix, Matrix.diagonal]
  · simp [Matrix.charmatrix, Matrix.diagonal, hij]

private lemma charPolyRatioD_block14_eq {K : Type u} [Field K] (W : Matrix (Fin 4) (Fin 4) K)
    (h2 : (2 : K) ≠ 0) (hdet : (1 + W).det ≠ 0) :
    charPolyRatioD ((block14 (1 : K) W).charpoly) = (1 - W).det / (1 + W).det := by
  rw [charpoly_block14, charPolyRatioD]
  have hderiv : (Polynomial.derivative ((Polynomial.X - Polynomial.C (1 : K)) * W.charpoly)).eval 1 =
      W.charpoly.eval 1 := by
    simp [Polynomial.derivative_mul]
  have heval_neg1 : ((Polynomial.X - Polynomial.C (1 : K)) * W.charpoly).eval (-1) =
      -(2 : K) * W.charpoly.eval (-1) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have h1 : W.charpoly.eval 1 = (1 - W).det := by
    rw [charpoly_eval_eq_det, one_smul]
  have hm1 : W.charpoly.eval (-1) = (1 + W).det := by
    rw [charpoly_eval_eq_det]
    have heq : (-1 : K) • (1 : Matrix (Fin 4) (Fin 4) K) - W = -(1 + W) := by
      ext i j
      simp [sub_eq_add_neg, add_comm]
    rw [heq, Matrix.det_neg, Fintype.card_fin]
    norm_num
  rw [hderiv, heval_neg1, h1, hm1]
  have hneg2 : -(2 : K) ≠ 0 := neg_ne_zero.mpr h2
  field_simp [h2, hneg2, hdet]

private lemma pfaffian4_map {L : Type u} [Field L] (γ : L ≃+* L) (C : Matrix (Fin 4) (Fin 4) L) :
    γ (pfaffian4 C) = pfaffian4 (C.map γ) := by
  simp only [pfaffian4, map_add, map_sub, map_mul, Matrix.map_apply]

private lemma cayleyMat_map_conj {L : Type u} [Field L] (γ : L ≃+* L)
    (W U : Matrix (Fin 4) (Fin 4) L) (hU : isOrthogonal U) (hdet : (1 + W).det ≠ 0)
    (hconj : W.map γ = U * W * Uᵀ) :
    (cayleyMat W).map γ = U * cayleyMat W * Uᵀ := by
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hunit : IsUnit (1 + W).det := isUnit_iff_ne_zero.mpr hdet
  have h1p : (1 + W).map γ = U * (1 + W) * Uᵀ := by
    calc
      (1 + W).map γ = (1 : Matrix (Fin 4) (Fin 4) L) + W.map γ := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      _ = U * Uᵀ + U * W * Uᵀ := by rw [hUU, hconj]
      _ = U * (1 + W) * Uᵀ := by noncomm_ring
  have h1m : (1 - W).map γ = U * (1 - W) * Uᵀ := by
    calc
      (1 - W).map γ = (1 : Matrix (Fin 4) (Fin 4) L) - W.map γ := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      _ = U * Uᵀ - U * W * Uᵀ := by rw [hUU, hconj]
      _ = U * (1 - W) * Uᵀ := by noncomm_ring
  have hCmul : cayleyMat W * (1 + W) = 1 - W := by
    rw [cayleyMat, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  have hstep : (cayleyMat W).map γ * (U * (1 + W) * Uᵀ) =
      (U * cayleyMat W * Uᵀ) * (U * (1 + W) * Uᵀ) := by
    calc
      (cayleyMat W).map γ * (U * (1 + W) * Uᵀ)
          = (cayleyMat W).map γ * (1 + W).map γ := by rw [h1p]
      _ = (cayleyMat W * (1 + W)).map γ := Matrix.map_mul.symm
      _ = (1 - W).map γ := by rw [hCmul]
      _ = U * (1 - W) * Uᵀ := h1m
      _ = U * (cayleyMat W * (1 + W)) * Uᵀ := by rw [hCmul]
      _ = U * (cayleyMat W * ((Uᵀ * U) * (1 + W))) * Uᵀ := by rw [hU, Matrix.one_mul]
      _ = (U * cayleyMat W * Uᵀ) * (U * (1 + W) * Uᵀ) := by simp only [Matrix.mul_assoc]
  have hrinv : (U * (1 + W) * Uᵀ) * (U * (1 + W)⁻¹ * Uᵀ) = 1 := by
    calc
      (U * (1 + W) * Uᵀ) * (U * (1 + W)⁻¹ * Uᵀ)
          = U * ((1 + W) * ((Uᵀ * U) * ((1 + W)⁻¹ * Uᵀ))) := by simp only [Matrix.mul_assoc]
      _ = U * (((1 + W) * (1 + W)⁻¹) * Uᵀ) := by rw [hU, Matrix.one_mul, Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
      _ = 1 := hUU
  calc
    (cayleyMat W).map γ
        = (cayleyMat W).map γ * 1 := (Matrix.mul_one _).symm
    _ = (cayleyMat W).map γ * ((U * (1 + W) * Uᵀ) * (U * (1 + W)⁻¹ * Uᵀ)) := by rw [hrinv]
    _ = ((cayleyMat W).map γ * (U * (1 + W) * Uᵀ)) * (U * (1 + W)⁻¹ * Uᵀ) := by
          rw [← Matrix.mul_assoc]
    _ = ((U * cayleyMat W * Uᵀ) * (U * (1 + W) * Uᵀ)) * (U * (1 + W)⁻¹ * Uᵀ) := by rw [hstep]
    _ = (U * cayleyMat W * Uᵀ) * ((U * (1 + W) * Uᵀ) * (U * (1 + W)⁻¹ * Uᵀ)) := by
          rw [Matrix.mul_assoc]
    _ = U * cayleyMat W * Uᵀ := by rw [hrinv, Matrix.mul_one]

/-! ### Public Theorems (Verbatim `Challenge.lean` Signatures) -/

/-- Section 6.2 (Explicit `4 × 4` Pfaffian determinant, congruence covariance, Cayley skew-symmetry,
and Eq. (6.3) rational formula). -/
theorem pfaffian4_det_congruence_and_cayley_formula :
    (∀ {R : Type u} [CommRing R] (C : Matrix (Fin 4) (Fin 4) R),
      isSkewSymm C → C.det = pfaffian4 C ^ 2) ∧
    (∀ {R : Type u} [CommRing R] (U C : Matrix (Fin 4) (Fin 4) R),
      isSkewSymm C → pfaffian4 (U * C * Uᵀ) = U.det * pfaffian4 C) ∧
    (∀ {K : Type u} [Field K] (W : Matrix (Fin 4) (Fin 4) K),
      (2 : K) ≠ 0 → isOrthogonal W → (1 + W).det ≠ 0 → isSkewSymm (cayleyMat W)) ∧
    (∀ {K : Type u} [Field K] (W : Matrix (Fin 4) (Fin 4) K),
      (2 : K) ≠ 0 → (1 + W).det ≠ 0 →
      charPolyRatioD ((block14 (1 : K) W).charpoly) = (1 - W).det / (1 + W).det ∧
      (1 - W).det / (1 + W).det = (cayleyMat W).det) := by
  refine ⟨fun C hC => pfaffian4_sq_eq_det C hC,
    fun U C hC => pfaffian4_congruence U C hC,
    fun W h2 hW hdet => cayleyMat_skew W h2 hW hdet,
    fun W h2 hdet => ⟨charPolyRatioD_block14_eq W h2 hdet, ?_⟩⟩
  rw [cayleyMat, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]

/-- Section 6.2, Lemma 6.1 algebraic core (Galois descent of Pfaffian ratios without a `k`-model). -/
theorem lem_6_1_pfaffian_ratio_galois_descent :
    ∀ {L : Type u} [Field L] (γ : L ≃+* L) (W_v W_w U : Matrix (Fin 4) (Fin 4) L),
      (2 : L) ≠ 0 →
      isOrthogonal W_v → isOrthogonal W_w → isOrthogonal U →
      (1 + W_v).det ≠ 0 → (1 + W_w).det ≠ 0 → (1 - W_w).det ≠ 0 →
      W_v.map γ = U * W_v * Uᵀ →
      W_w.map γ = U * W_w * Uᵀ →
      pfaffian4 (cayleyMat W_w) ≠ 0 ∧
      γ (pfaffian4 (cayleyMat W_v) / pfaffian4 (cayleyMat W_w)) =
        pfaffian4 (cayleyMat W_v) / pfaffian4 (cayleyMat W_w) ∧
      (pfaffian4 (cayleyMat W_v) / pfaffian4 (cayleyMat W_w)) ^ 2 =
        (cayleyMat W_v).det / (cayleyMat W_w).det := by
  intro L _ γ W_v W_w U h2 hWv hWw hU hpv hpw hmw hconjv hconjw
  have hCv_skew : isSkewSymm (cayleyMat W_v) := cayleyMat_skew W_v h2 hWv hpv
  have hCw_skew : isSkewSymm (cayleyMat W_w) := cayleyMat_skew W_w h2 hWw hpw
  have hCv_det : (cayleyMat W_v).det = pfaffian4 (cayleyMat W_v) ^ 2 :=
    pfaffian4_sq_eq_det (cayleyMat W_v) hCv_skew
  have hCw_det : (cayleyMat W_w).det = pfaffian4 (cayleyMat W_w) ^ 2 :=
    pfaffian4_sq_eq_det (cayleyMat W_w) hCw_skew
  have hCw_det_val : (cayleyMat W_w).det = (1 - W_w).det / (1 + W_w).det := by
    rw [cayleyMat, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]
  have hCw_det_ne : (cayleyMat W_w).det ≠ 0 := by
    rw [hCw_det_val]
    exact div_ne_zero hmw hpw
  have hpfw_ne : pfaffian4 (cayleyMat W_w) ≠ 0 := by
    intro h0
    apply hCw_det_ne
    rw [hCw_det, h0, zero_pow (by norm_num)]
  have hUdet_ne : U.det ≠ 0 := by
    have h1 : (Uᵀ * U).det = 1 := by rw [hU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hgv : γ (pfaffian4 (cayleyMat W_v)) = U.det * pfaffian4 (cayleyMat W_v) := by
    rw [pfaffian4_map, cayleyMat_map_conj γ W_v U hU hpv hconjv,
      pfaffian4_congruence U (cayleyMat W_v) hCv_skew]
  have hgw : γ (pfaffian4 (cayleyMat W_w)) = U.det * pfaffian4 (cayleyMat W_w) := by
    rw [pfaffian4_map, cayleyMat_map_conj γ W_w U hU hpw hconjw,
      pfaffian4_congruence U (cayleyMat W_w) hCw_skew]
  refine ⟨hpfw_ne, ?_, ?_⟩
  · rw [map_div₀, hgv, hgw, mul_div_mul_left _ _ hUdet_ne]
  · rw [div_pow, ← hCv_det, ← hCw_det]

/-- Section 6.5, Eq. (6.7) (Two-plane Pfaffian invariant `D_v` and adjoint-trace square root). -/
theorem eq_6_7_two_plane_pfaffian_and_adjoint_square_root :
    ∀ {K : Type u} [Field K] (x1 x2 y1 y2 d t1 t2 e1 e2 : K),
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
        (e1 ^ 2 - 4 * e2 + 8 * d) / e1 ^ 2) := by
  intro K _ x1 x2 y1 y2 d t1 t2 e1 e2 hd hxsum hxprod hysum hyprod he1 he2
  have hx1 : x1 ≠ 0 := by
    intro h0; apply hd; rw [← hxprod, h0, zero_mul]
  have hx2 : x2 ≠ 0 := by
    intro h0; apply hd; rw [← hxprod, h0, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hfac1 : (1 - x1⁻¹ * y1) * (1 - x1⁻¹ * y2) = (x1 ^ 2 - t2 * x1 + d) / x1 ^ 2 := by
      rw [← hysum, ← hyprod]; field_simp [hx1]; ring
    have hfac2 : (1 - x2⁻¹ * y1) * (1 - x2⁻¹ * y2) = (x2 ^ 2 - t2 * x2 + d) / x2 ^ 2 := by
      rw [← hysum, ← hyprod]; field_simp [hx2]; ring
    have hlin1 : x1 ^ 2 - t2 * x1 + d = (t1 - t2) * x1 := by
      rw [← hxprod, ← hxsum]; ring
    have hlin2 : x2 ^ 2 - t2 * x2 + d = (t1 - t2) * x2 := by
      rw [← hxprod, ← hxsum]; ring
    calc
      (1 - x1⁻¹ * y1) * (1 - x1⁻¹ * y2) * (1 - x2⁻¹ * y1) * (1 - x2⁻¹ * y2)
          = ((1 - x1⁻¹ * y1) * (1 - x1⁻¹ * y2)) * ((1 - x2⁻¹ * y1) * (1 - x2⁻¹ * y2)) := by ring
      _ = ((t1 - t2) * x1 / x1 ^ 2) * ((t1 - t2) * x2 / x2 ^ 2) := by
        rw [hfac1, hfac2, hlin1, hlin2]
      _ = (t1 - t2) ^ 2 / (x1 * x2) := by field_simp [hx1, hx2]
      _ = (t1 - t2) ^ 2 / d := by rw [hxprod]
  · have hfac1 : (1 + x1⁻¹ * y1) * (1 + x1⁻¹ * y2) = (x1 ^ 2 + t2 * x1 + d) / x1 ^ 2 := by
      rw [← hysum, ← hyprod]; field_simp [hx1]; ring
    have hfac2 : (1 + x2⁻¹ * y1) * (1 + x2⁻¹ * y2) = (x2 ^ 2 + t2 * x2 + d) / x2 ^ 2 := by
      rw [← hysum, ← hyprod]; field_simp [hx2]; ring
    have hlin1 : x1 ^ 2 + t2 * x1 + d = (t1 + t2) * x1 := by
      rw [← hxprod, ← hxsum]; ring
    have hlin2 : x2 ^ 2 + t2 * x2 + d = (t1 + t2) * x2 := by
      rw [← hxprod, ← hxsum]; ring
    calc
      (1 + x1⁻¹ * y1) * (1 + x1⁻¹ * y2) * (1 + x2⁻¹ * y1) * (1 + x2⁻¹ * y2)
          = ((1 + x1⁻¹ * y1) * (1 + x1⁻¹ * y2)) * ((1 + x2⁻¹ * y1) * (1 + x2⁻¹ * y2)) := by ring
      _ = ((t1 + t2) * x1 / x1 ^ 2) * ((t1 + t2) * x2 / x2 ^ 2) := by
        rw [hfac1, hfac2, hlin1, hlin2]
      _ = (t1 + t2) ^ 2 / (x1 * x2) := by field_simp [hx1, hx2]
      _ = (t1 + t2) ^ 2 / d := by rw [hxprod]
  · intro _
    rw [he1, he2]
    congr 1
    ring
  · rw [he1, he2]
    congr 1
    ring
  · intro he1ne
    have hsum_ne : t1 + t2 ≠ 0 := by rwa [← he1]
    rw [he1, he2]
    field_simp [hd, hsum_ne]
    ring

end AutomorphicGaloisIrred
