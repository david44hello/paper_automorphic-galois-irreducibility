/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import AutomorphicGaloisIrred.Core
import Mathlib.Tactic

/-!
# Type-`E₆` Root System and Levi Grading at Deleted Node 3 (§7.1, Lemma 7.1 Core)

Unconditional pure-Mathlib proof of the complete type-`E₆` root datum and Levi grading
used in Lemma 7.1 (`§7.1`):
- All six simple coroots lie in `L_H = {(x, y) ∈ ℤ⁵ × ℤ² : ∑ x_i = 2 ∑ y_j}` and span `L_H` over `ℤ`;
- The deleted simple coroot `α₃^\vee = (-1,-1,0,0,0 | -1,0)` pairs with `(α₁, α₂, α₄, α₅, α₆)` as
  `(-1, 0, -1, 0, 0)`;
- Every nonnegative integer tuple `c : Fin 6 → ℕ` with `e6QuadForm c = 1` satisfies `c i ≤ 3`
  via the exact sum-of-squares identity
    `12 * e6QuadForm c = 3(2c₀ - c₂)² + 3(2c₅ - c₄)² + 3(2c₁ - c₃)² + (3c₂ - 2c₃)² + (3c₄ - 2c₃)² + c₃²`,
  hence lies in `e6PosCoroots`;
- `e6PosCoroots` has cardinality `36`, partitioning by the deleted-node grade `c 2` into
  `11` Levi positive coroots (`10` in `A₄` + `1` in `A₁`), `20` Grade-`1` weights equal to
  `grade1Weights` (`∧²(g^\vee) ⊗ h^\vee`), and `5` Grade-`2` weights equal to `grade2Weights`
  (`∧⁴(g^\vee) ⊗ (det h)⁻¹`), with highest coroot `(1,2,2,3,2,1) ↦ (0,-1,-1,-1,-1 | -1,-1)`.
-/

@[expose] public section

namespace AutomorphicGaloisIrred

private lemma simple_coroots_in_L_H (k : Fin 6) : inHLattice (e6SimpleCoroot k) := by
  unfold inHLattice
  fin_cases k <;> decide

private lemma simple_coroots_span_L_H (v : HVec) (hv : inHLattice v) :
    ∃ c : Fin 6 → ℤ, corootEval c = v := by
  rcases v with ⟨x, y⟩
  have hsum : x 0 + x 1 + x 2 + x 3 + x 4 = 2 * (y 0 + y 1) := by
    simpa [inHLattice, Fin.sum_univ_five, Fin.sum_univ_two] using hv
  refine ⟨![-y 1,
            x 0 - y 0 - y 1,
            -(y 0 + y 1),
            x 0 + x 1 - 2 * (y 0 + y 1),
            x 0 + x 1 + x 2 - 2 * (y 0 + y 1),
            x 0 + x 1 + x 2 + x 3 - 2 * (y 0 + y 1)], ?_⟩
  ext i
  · fin_cases i <;>
      simp [corootEval, e6SimpleCoroot, Fin.sum_univ_six] <;> omega
  · fin_cases i <;>
      simp [corootEval, e6SimpleCoroot, Fin.sum_univ_six]

private lemma alpha3_pairings :
    retainedRootPairing 0 (e6SimpleCoroot 2) = -1 ∧
    retainedRootPairing 1 (e6SimpleCoroot 2) = 0 ∧
    retainedRootPairing 2 (e6SimpleCoroot 2) = -1 ∧
    retainedRootPairing 3 (e6SimpleCoroot 2) = 0 ∧
    retainedRootPairing 4 (e6SimpleCoroot 2) = 0 := by
  decide

private lemma e6QuadForm_sos (c : Fin 6 → ℤ) :
    12 * e6QuadForm c =
      3 * (2 * c 0 - c 2) ^ 2 +
      3 * (2 * c 5 - c 4) ^ 2 +
      3 * (2 * c 1 - c 3) ^ 2 +
      (3 * c 2 - 2 * c 3) ^ 2 +
      (3 * c 4 - 2 * c 3) ^ 2 +
      (c 3) ^ 2 := by
  unfold e6QuadForm
  ring

private lemma e6QuadForm_nat_bounds (c : Fin 6 → ℕ)
    (hq : e6QuadForm (fun i => (c i : ℤ)) = 1) :
    c 0 ≤ 2 ∧ c 1 ≤ 2 ∧ c 2 ≤ 3 ∧ c 3 ≤ 3 ∧ c 4 ≤ 3 ∧ c 5 ≤ 2 := by
  have hsos := e6QuadForm_sos (fun i => (c i : ℤ))
  rw [hq] at hsos
  have hc3 : c 3 ≤ 3 := by nlinarith
  have hc2 : c 2 ≤ 3 := by nlinarith
  have hc4 : c 4 ≤ 3 := by nlinarith
  have hc1 : c 1 ≤ 2 := by nlinarith
  have hc0 : c 0 ≤ 2 := by nlinarith
  have hc5 : c 5 ≤ 2 := by nlinarith
  exact ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩

private lemma e6PosCoroots_complete (c : Fin 6 → ℕ)
    (hq : e6QuadForm (fun i => (c i : ℤ)) = 1) :
    (fun i => (c i : ℤ)) ∈ e6PosCoroots := by
  have ⟨h0, h1, h2, h3, h4, h5⟩ := e6QuadForm_nat_bounds c hq
  rw [e6PosCoroots, Finset.mem_filter]
  refine ⟨?_, hq⟩
  rw [e6Box, Fintype.mem_piFinset]
  intro i
  fin_cases i
  · change (c 0 : ℤ) ∈ ({0, 1, 2, 3} : Finset ℤ); simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · change (c 1 : ℤ) ∈ ({0, 1, 2, 3} : Finset ℤ); simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · change (c 2 : ℤ) ∈ ({0, 1, 2, 3} : Finset ℤ); simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · change (c 3 : ℤ) ∈ ({0, 1, 2, 3} : Finset ℤ); simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · change (c 4 : ℤ) ∈ ({0, 1, 2, 3} : Finset ℤ); simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · change (c 5 : ℤ) ∈ ({0, 1, 2, 3} : Finset ℤ); simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-! ### Fast Flat-Record Encodings for `Fin 6 → ℤ` and `HVec` -/

private structure T6 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  deriving DecidableEq

private structure T7 where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  y0 : ℤ
  y1 : ℤ
  deriving DecidableEq

private def toVec6 (t : T6) : Fin 6 → ℤ :=
  ![t.c0, t.c1, t.c2, t.c3, t.c4, t.c5]

private lemma toVec6_injective : Function.Injective toVec6 := by
  intro t1 t2 h
  rcases t1 with ⟨a1, b1, c1, d1, e1, f1⟩
  rcases t2 with ⟨a2, b2, c2, d2, e2, f2⟩
  have h0 : a1 = a2 := congrFun h 0
  have h1 : b1 = b2 := congrFun h 1
  have h2 : c1 = c2 := congrFun h 2
  have h3 : d1 = d2 := congrFun h 3
  have h4 : e1 = e2 := congrFun h 4
  have h5 : f1 = f2 := congrFun h 5
  subst h0 h1 h2 h3 h4 h5
  rfl

private def toHVec (t : T7) : HVec :=
  (![t.x0, t.x1, t.x2, t.x3, t.x4], ![t.y0, t.y1])

private lemma toHVec_injective : Function.Injective toHVec := by
  intro t1 t2 h
  rcases t1 with ⟨x0, x1, x2, x3, x4, y0, y1⟩
  rcases t2 with ⟨x0', x1', x2', x3', x4', y0', y1'⟩
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have h0 : x0 = x0' := congrFun hx 0
  have h1 : x1 = x1' := congrFun hx 1
  have h2 : x2 = x2' := congrFun hx 2
  have h3 : x3 = x3' := congrFun hx 3
  have h4 : x4 = x4' := congrFun hx 4
  have h5 : y0 = y0' := congrFun hy 0
  have h6 : y1 = y1' := congrFun hy 1
  subst h0 h1 h2 h3 h4 h5 h6
  rfl

private def quad6 (a b d e f g : ℤ) : ℤ :=
  a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 - (a * d + d * e + e * f + f * g + b * e)

private def corootEvalT6 (t : T6) : T7 :=
  ⟨t.c1 - t.c2, -t.c1 - t.c2 + t.c3, -t.c3 + t.c4, -t.c4 + t.c5, -t.c5, t.c0 - t.c2, -t.c0⟩

private lemma corootEval_toVec6 (t : T6) :
    corootEval (toVec6 t) = toHVec (corootEvalT6 t) := by
  rcases t with ⟨c0, c1, c2, c3, c4, c5⟩
  ext i
  · fin_cases i <;> simp [corootEval, toVec6, toHVec, corootEvalT6, e6SimpleCoroot, Fin.sum_univ_six] <;> ring
  · fin_cases i <;> simp [corootEval, toVec6, toHVec, corootEvalT6, e6SimpleCoroot, Fin.sum_univ_six]
    ring

private def e6TupleList : List T6 :=
  [ -- Grade 0: A₁ (1) + A₄ (10) = 11
    ⟨1, 0, 0, 0, 0, 0⟩,
    ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩,
    ⟨0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0⟩, ⟨0, 0, 0, 0, 1, 1⟩,
    ⟨0, 1, 0, 1, 1, 0⟩, ⟨0, 0, 0, 1, 1, 1⟩, ⟨0, 1, 0, 1, 1, 1⟩,
    -- Grade 1: 20 positive coroots (c₂ = 1)
    ⟨0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0⟩,
    ⟨0, 0, 1, 1, 0, 0⟩, ⟨1, 0, 1, 1, 0, 0⟩,
    ⟨0, 1, 1, 1, 0, 0⟩, ⟨1, 1, 1, 1, 0, 0⟩,
    ⟨0, 0, 1, 1, 1, 0⟩, ⟨1, 0, 1, 1, 1, 0⟩,
    ⟨0, 1, 1, 1, 1, 0⟩, ⟨1, 1, 1, 1, 1, 0⟩,
    ⟨0, 0, 1, 1, 1, 1⟩, ⟨1, 0, 1, 1, 1, 1⟩,
    ⟨0, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1⟩,
    ⟨0, 1, 1, 2, 1, 0⟩, ⟨1, 1, 1, 2, 1, 0⟩,
    ⟨0, 1, 1, 2, 1, 1⟩, ⟨1, 1, 1, 2, 1, 1⟩,
    ⟨0, 1, 1, 2, 2, 1⟩, ⟨1, 1, 1, 2, 2, 1⟩,
    -- Grade 2: 5 positive coroots (c₂ = 2)
    ⟨1, 1, 2, 2, 1, 0⟩, ⟨1, 1, 2, 2, 1, 1⟩,
    ⟨1, 1, 2, 2, 2, 1⟩, ⟨1, 1, 2, 3, 2, 1⟩,
    ⟨1, 2, 2, 3, 2, 1⟩ ]

private def e6PosExplicit : Finset (Fin 6 → ℤ) := (e6TupleList.map toVec6).toFinset

private lemma sq_le_12_bounds (x : ℤ) (h : x ^ 2 ≤ 12) : -3 ≤ x ∧ x ≤ 3 := by
  constructor <;> nlinarith

private lemma sq_le_4_bounds (x : ℤ) (h : x ^ 2 ≤ 4) : -2 ≤ x ∧ x ≤ 2 := by
  constructor <;> nlinarith

private lemma sq_le_3_bounds (x : ℤ) (h : x ^ 2 ≤ 3) : -1 ≤ x ∧ x ≤ 1 := by
  constructor <;> nlinarith

private lemma sq_le_1_bounds (x : ℤ) (h : x ^ 2 ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor <;> nlinarith

private lemma mem_e6TupleList_of_fin4 (a b d e f g : Fin 4)
    (hq : quad6 (a : ℤ) (b : ℤ) (d : ℤ) (e : ℤ) (f : ℤ) (g : ℤ) = 1) :
    (⟨(a : ℤ), (b : ℤ), (d : ℤ), (e : ℤ), (f : ℤ), (g : ℤ)⟩ : T6) ∈ e6TupleList := by
  have hsos := e6QuadForm_sos ![(a : ℤ), (b : ℤ), (d : ℤ), (e : ℤ), (f : ℤ), (g : ℤ)]
  change 12 * quad6 (a : ℤ) (b : ℤ) (d : ℤ) (e : ℤ) (f : ℤ) (g : ℤ) = _ at hsos
  rw [hq] at hsos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsos
  have s1 := sq_nonneg (2 * (a : ℤ) - (d : ℤ))
  have s2 := sq_nonneg (2 * (g : ℤ) - (f : ℤ))
  have s3 := sq_nonneg (2 * (b : ℤ) - (e : ℤ))
  have s4 := sq_nonneg (3 * (d : ℤ) - 2 * (e : ℤ))
  have s5 := sq_nonneg (3 * (f : ℤ) - 2 * (e : ℤ))
  have s6 := sq_nonneg ((e : ℤ))
  have ⟨hdL, hdU⟩ := sq_le_12_bounds (3 * (d : ℤ) - 2 * (e : ℤ)) (by linarith only [hsos, s1, s2, s3, s5, s6])
  have ⟨hfL, hfU⟩ := sq_le_12_bounds (3 * (f : ℤ) - 2 * (e : ℤ)) (by linarith only [hsos, s1, s2, s3, s4, s6])
  have ⟨hbL, hbU⟩ := sq_le_4_bounds (2 * (b : ℤ) - (e : ℤ)) (by linarith only [hsos, s1, s2, s4, s5, s6])
  have ⟨haL, haU⟩ := sq_le_4_bounds (2 * (a : ℤ) - (d : ℤ)) (by linarith only [hsos, s2, s3, s4, s5, s6])
  have ⟨hgL, hgU⟩ := sq_le_4_bounds (2 * (g : ℤ) - (f : ℤ)) (by linarith only [hsos, s1, s3, s4, s5, s6])
  have he : (e : ℕ) = 0 ∨ (e : ℕ) = 1 ∨ (e : ℕ) = 2 ∨ (e : ℕ) = 3 := by omega
  rcases he with he | he | he | he
  · have hez : (e : ℤ) = 0 := by exact_mod_cast he
    have hd : (d : ℕ) < 2 := by omega
    have hf : (f : ℕ) < 2 := by omega
    have hb : (b : ℕ) < 2 := by omega
    have ha : (a : ℕ) < 2 := by omega
    have hg : (g : ℕ) < 2 := by omega
    have hc : ∀ (a' b' d' f' g' : Fin 2),
        quad6 (a' : ℤ) (b' : ℤ) (d' : ℤ) 0 (f' : ℤ) (g' : ℤ) = 1 →
        (⟨(a' : ℤ), (b' : ℤ), (d' : ℤ), 0, (f' : ℤ), (g' : ℤ)⟩ : T6) ∈ e6TupleList := by decide
    rw [hez] at hq ⊢
    exact hc ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ ⟨f, hf⟩ ⟨g, hg⟩ hq
  · have hez : (e : ℤ) = 1 := by exact_mod_cast he
    have hd : (d : ℕ) < 2 := by omega
    have hf : (f : ℕ) < 2 := by omega
    have hb : (b : ℕ) < 2 := by omega
    have ha : (a : ℕ) < 2 := by omega
    have hg : (g : ℕ) < 2 := by omega
    have hc : ∀ (a' b' d' f' g' : Fin 2),
        quad6 (a' : ℤ) (b' : ℤ) (d' : ℤ) 1 (f' : ℤ) (g' : ℤ) = 1 →
        (⟨(a' : ℤ), (b' : ℤ), (d' : ℤ), 1, (f' : ℤ), (g' : ℤ)⟩ : T6) ∈ e6TupleList := by decide
    rw [hez] at hq ⊢
    exact hc ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ ⟨f, hf⟩ ⟨g, hg⟩ hq
  · have hez : (e : ℤ) = 2 := by exact_mod_cast he
    rw [hez] at hsos s3 s4 s5
    have hd1 : 1 ≤ (d : ℕ) := by omega
    have hd2 : (d : ℕ) ≤ 2 := by omega
    have hf1 : 1 ≤ (f : ℕ) := by omega
    have hf2 : (f : ℕ) ≤ 2 := by omega
    have hb : (b : ℕ) < 3 := by omega
    have ha : (a : ℕ) < 2 := by
      by_contra hna
      have h2 : 2 ≤ 2 * (a : ℤ) - (d : ℤ) := by omega
      have hsq : 4 ≤ (2 * (a : ℤ) - (d : ℤ)) ^ 2 := by nlinarith only [h2]
      linarith only [hsos, s2, s3, s4, s5, hsq]
    have hg : (g : ℕ) < 2 := by
      by_contra hng
      have h2 : 2 ≤ 2 * (g : ℤ) - (f : ℤ) := by omega
      have hsq : 4 ≤ (2 * (g : ℤ) - (f : ℤ)) ^ 2 := by nlinarith only [h2]
      linarith only [hsos, s1, s3, s4, s5, hsq]
    have hc : ∀ (a' g' d' f' : Fin 2) (b' : Fin 3),
        quad6 (a' : ℤ) (b' : ℤ) ((d' : ℕ) + 1 : ℤ) 2 ((f' : ℕ) + 1 : ℤ) (g' : ℤ) = 1 →
        (⟨(a' : ℤ), (b' : ℤ), ((d' : ℕ) + 1 : ℤ), 2, ((f' : ℕ) + 1 : ℤ), (g' : ℤ)⟩ : T6) ∈ e6TupleList := by
      decide
    have hdz : (d : ℤ) = ((⟨(d : ℕ) - 1, by omega⟩ : Fin 2) : ℕ) + 1 := by simp; omega
    have hfz : (f : ℤ) = ((⟨(f : ℕ) - 1, by omega⟩ : Fin 2) : ℕ) + 1 := by simp; omega
    rw [hez, hdz, hfz] at hq ⊢
    exact hc ⟨a, ha⟩ ⟨g, hg⟩ ⟨(d : ℕ) - 1, by omega⟩ ⟨(f : ℕ) - 1, by omega⟩ ⟨b, hb⟩ hq
  · have hez : (e : ℤ) = 3 := by exact_mod_cast he
    rw [hez] at hsos s3 s4 s5
    have ⟨hdL', hdU'⟩ := sq_le_3_bounds (3 * (d : ℤ) - 2 * 3) (by linarith only [hsos, s1, s2, s3, s5])
    have ⟨hfL', hfU'⟩ := sq_le_3_bounds (3 * (f : ℤ) - 2 * 3) (by linarith only [hsos, s1, s2, s3, s4])
    have ⟨haL', haU'⟩ := sq_le_1_bounds (2 * (a : ℤ) - (d : ℤ)) (by linarith only [hsos, s2, s3, s4, s5])
    have ⟨hgL', hgU'⟩ := sq_le_1_bounds (2 * (g : ℤ) - (f : ℤ)) (by linarith only [hsos, s1, s3, s4, s5])
    have ⟨hbL', hbU'⟩ := sq_le_1_bounds (2 * (b : ℤ) - 3) (by linarith only [hsos, s1, s2, s4, s5])
    have hd : (d : ℤ) = 2 := by omega
    have hf : (f : ℤ) = 2 := by omega
    have ha : (a : ℤ) = 1 := by omega
    have hg : (g : ℤ) = 1 := by omega
    have hb : (b : ℤ) = 1 ∨ (b : ℤ) = 2 := by omega
    rw [hez, hd, hf, ha, hg]
    rcases hb with hb | hb <;> rw [hb] <;> decide

private lemma e6PosCoroots_eq_explicit : e6PosCoroots = e6PosExplicit := by
  ext c
  constructor
  · intro hc
    rw [e6PosCoroots, Finset.mem_filter] at hc
    rcases hc with ⟨hbox, hq⟩
    rw [e6Box, Fintype.mem_piFinset] at hbox
    have hlt : ∀ i : Fin 6, 0 ≤ c i ∧ c i < 4 := fun i => by
      have := hbox i
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    let f : Fin 6 → Fin 4 := fun i => ⟨(c i).toNat, by have := hlt i; omega⟩
    have hf : ∀ i : Fin 6, ((f i : ℕ) : ℤ) = c i := fun i => by
      have := hlt i
      simp [f]
      omega
    have htuple : c = toVec6 ⟨(f 0 : ℤ), (f 1 : ℤ), (f 2 : ℤ), (f 3 : ℤ), (f 4 : ℤ), (f 5 : ℤ)⟩ := by
      ext i
      fin_cases i
      · exact (hf 0).symm
      · exact (hf 1).symm
      · exact (hf 2).symm
      · exact (hf 3).symm
      · exact (hf 4).symm
      · exact (hf 5).symm
    rw [htuple] at hq ⊢
    exact List.mem_toFinset.mpr (List.mem_map_of_mem
      (mem_e6TupleList_of_fin4 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) hq))
  · intro hc
    rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨t, ht, rfl⟩
    rw [e6PosCoroots, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [e6Box, Fintype.mem_piFinset]
      have h1 : ∀ u ∈ e6TupleList,
          u.c0 ∈ ({0, 1, 2, 3} : Finset ℤ) ∧ u.c1 ∈ ({0, 1, 2, 3} : Finset ℤ) ∧
          u.c2 ∈ ({0, 1, 2, 3} : Finset ℤ) ∧ u.c3 ∈ ({0, 1, 2, 3} : Finset ℤ) ∧
          u.c4 ∈ ({0, 1, 2, 3} : Finset ℤ) ∧ u.c5 ∈ ({0, 1, 2, 3} : Finset ℤ) := by
        decide
      have ⟨b0, b1, b2, b3, b4, b5⟩ := h1 t ht
      intro i
      fin_cases i <;> assumption
    · have h2 : ∀ u ∈ e6TupleList, quad6 u.c0 u.c1 u.c2 u.c3 u.c4 u.c5 = 1 := by decide
      exact h2 t ht

private lemma e6TupleList_nodup : e6TupleList.Nodup := by decide

private lemma filter_e6PosExplicit (p : ℤ → Prop) [DecidablePred p] :
    e6PosExplicit.filter (fun c => p (c 2)) =
      ((e6TupleList.filter fun t => decide (p t.c2)).map toVec6).toFinset := by
  ext c
  simp only [e6PosExplicit, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hp⟩
    exact ⟨t, ⟨ht, hp⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, hp⟩

private def g1TupleList : List T7 :=
  (e6TupleList.filter fun t => decide (t.c2 = 1)).map corootEvalT6

private def g2TupleList : List T7 :=
  (e6TupleList.filter fun t => decide (t.c2 = 2)).map corootEvalT6

private lemma g1TupleList_nodup : g1TupleList.Nodup := by decide
private lemma g2TupleList_nodup : g2TupleList.Nodup := by decide

private lemma g1_image_eq :
    (e6PosExplicit.filter fun c => c 2 = 1).image corootEval = (g1TupleList.map toHVec).toFinset := by
  rw [filter_e6PosExplicit (· = 1)]
  ext v
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, g1TupleList]
  constructor
  · rintro ⟨c, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨corootEvalT6 t, ⟨t, ht, rfl⟩, (corootEval_toVec6 t).symm⟩
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨toVec6 t, ⟨t, ht, rfl⟩, corootEval_toVec6 t⟩

private lemma g2_image_eq :
    (e6PosExplicit.filter fun c => c 2 = 2).image corootEval = (g2TupleList.map toHVec).toFinset := by
  rw [filter_e6PosExplicit (· = 2)]
  ext v
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, g2TupleList]
  constructor
  · rintro ⟨c, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨corootEvalT6 t, ⟨t, ht, rfl⟩, (corootEval_toVec6 t).symm⟩
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨toVec6 t, ⟨t, ht, rfl⟩, corootEval_toVec6 t⟩

private lemma grade1Weights_eq : grade1Weights = (g1TupleList.map toHVec).toFinset := by
  ext v
  simp only [grade1Weights, Finset.mem_image, Finset.mem_product, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Finset.mem_univ, and_true, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨S, j⟩, hS, rfl⟩
    have hS' : S ∈ ({ {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4} } :
        Finset (Finset (Fin 5))) := by
      have hpow : ((Finset.univ : Finset (Fin 5)).powersetCard 2) =
          {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} := by decide
      rw [← hpow, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hS⟩
    have hfun : ∀ (S : Finset (Fin 5)) (j : Fin 2),
        S ∈ ({ {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4} } :
          Finset (Finset (Fin 5))) →
        (⟨if (0 : Fin 5) ∈ S then (-1 : ℤ) else 0,
          if (1 : Fin 5) ∈ S then (-1 : ℤ) else 0,
          if (2 : Fin 5) ∈ S then (-1 : ℤ) else 0,
          if (3 : Fin 5) ∈ S then (-1 : ℤ) else 0,
          if (4 : Fin 5) ∈ S then (-1 : ℤ) else 0,
          if (0 : Fin 2) = j then (-1 : ℤ) else 0,
          if (1 : Fin 2) = j then (-1 : ℤ) else 0⟩ : T7) ∈ g1TupleList := by decide
    refine ⟨_, hfun S j hS', ?_⟩
    ext i
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  · rintro ⟨w, hw, rfl⟩
    have hinv : ∀ u ∈ g1TupleList, ∃ (i1 i2 : Fin 5) (j : Fin 2), i1 < i2 ∧
        u = ⟨if (0 : Fin 5) = i1 ∨ (0 : Fin 5) = i2 then (-1 : ℤ) else 0,
             if (1 : Fin 5) = i1 ∨ (1 : Fin 5) = i2 then (-1 : ℤ) else 0,
             if (2 : Fin 5) = i1 ∨ (2 : Fin 5) = i2 then (-1 : ℤ) else 0,
             if (3 : Fin 5) = i1 ∨ (3 : Fin 5) = i2 then (-1 : ℤ) else 0,
             if (4 : Fin 5) = i1 ∨ (4 : Fin 5) = i2 then (-1 : ℤ) else 0,
             if (0 : Fin 2) = j then (-1 : ℤ) else 0,
             if (1 : Fin 2) = j then (-1 : ℤ) else 0⟩ := by decide
    rcases hinv w hw with ⟨i1, i2, j, hlt, rfl⟩
    refine ⟨({i1, i2}, j), Finset.card_pair (ne_of_lt hlt), ?_⟩
    ext i
    · fin_cases i <;> simp [toHVec]
    · fin_cases i <;> simp [toHVec]

private lemma grade2Weights_eq : grade2Weights = (g2TupleList.map toHVec).toFinset := by
  ext v
  simp only [grade2Weights, Finset.mem_image, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i0, rfl⟩
    have hfun : ∀ i0 : Fin 5,
        (⟨if (0 : Fin 5) = i0 then (0 : ℤ) else -1,
          if (1 : Fin 5) = i0 then (0 : ℤ) else -1,
          if (2 : Fin 5) = i0 then (0 : ℤ) else -1,
          if (3 : Fin 5) = i0 then (0 : ℤ) else -1,
          if (4 : Fin 5) = i0 then (0 : ℤ) else -1,
          (-1 : ℤ), (-1 : ℤ)⟩ : T7) ∈ g2TupleList := by decide
    refine ⟨_, hfun i0, ?_⟩
    ext i
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  · rintro ⟨w, hw, rfl⟩
    have hinv : ∀ u ∈ g2TupleList, ∃ i0 : Fin 5,
        u = ⟨if (0 : Fin 5) = i0 then (0 : ℤ) else -1,
             if (1 : Fin 5) = i0 then (0 : ℤ) else -1,
             if (2 : Fin 5) = i0 then (0 : ℤ) else -1,
             if (3 : Fin 5) = i0 then (0 : ℤ) else -1,
             if (4 : Fin 5) = i0 then (0 : ℤ) else -1,
             (-1 : ℤ), (-1 : ℤ)⟩ := by decide
    rcases hinv w hw with ⟨i0, rfl⟩
    refine ⟨i0, ?_⟩
    ext i
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

theorem type_e6_levi_root_grading :
    (∀ k : Fin 6, inHLattice (e6SimpleCoroot k)) ∧
    (∀ v : HVec, inHLattice v → ∃ c : Fin 6 → ℤ, corootEval c = v) ∧
    (retainedRootPairing 0 (e6SimpleCoroot 2) = -1 ∧
     retainedRootPairing 1 (e6SimpleCoroot 2) = 0 ∧
     retainedRootPairing 2 (e6SimpleCoroot 2) = -1 ∧
     retainedRootPairing 3 (e6SimpleCoroot 2) = 0 ∧
     retainedRootPairing 4 (e6SimpleCoroot 2) = 0) ∧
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
    e6HighestCoroot ∈ e6PosCoroots ∧
    corootEval e6HighestCoroot = (![0, -1, -1, -1, -1], ![-1, -1]) ∧
    Disjoint grade1Weights grade2Weights := by
  refine ⟨simple_coroots_in_L_H, simple_coroots_span_L_H, alpha3_pairings, e6PosCoroots_complete, ?_⟩
  rw [e6PosCoroots_eq_explicit]
  have hcard36 : e6PosExplicit.card = 36 := by
    rw [e6PosExplicit, List.toFinset_card_of_nodup (e6TupleList_nodup.map toVec6_injective),
        List.length_map]
    rfl
  have hcard0 : (e6PosExplicit.filter fun c => c 2 = 0).card = 11 := by
    rw [filter_e6PosExplicit (· = 0),
        List.toFinset_card_of_nodup ((e6TupleList_nodup.filter _).map toVec6_injective),
        List.length_map]
    rfl
  have hcard1 : (e6PosExplicit.filter fun c => c 2 = 1).card = 20 := by
    rw [filter_e6PosExplicit (· = 1),
        List.toFinset_card_of_nodup ((e6TupleList_nodup.filter _).map toVec6_injective),
        List.length_map]
    rfl
  have hcard2 : (e6PosExplicit.filter fun c => c 2 = 2).card = 5 := by
    rw [filter_e6PosExplicit (· = 2),
        List.toFinset_card_of_nodup ((e6TupleList_nodup.filter _).map toVec6_injective),
        List.length_map]
    rfl
  have hcard3 : (e6PosExplicit.filter fun c => 3 ≤ c 2).card = 0 := by
    rw [filter_e6PosExplicit (3 ≤ ·),
        List.toFinset_card_of_nodup ((e6TupleList_nodup.filter _).map toVec6_injective),
        List.length_map]
    rfl
  have hg1_card : grade1Weights.card = 20 := by
    rw [grade1Weights_eq, List.toFinset_card_of_nodup (g1TupleList_nodup.map toHVec_injective),
        List.length_map]
    rfl
  have hg2_card : grade2Weights.card = 5 := by
    rw [grade2Weights_eq, List.toFinset_card_of_nodup (g2TupleList_nodup.map toHVec_injective),
        List.length_map]
    rfl
  have hhigh_mem : e6HighestCoroot ∈ e6PosExplicit := by
    have hmem : (⟨1, 2, 2, 3, 2, 1⟩ : T6) ∈ e6TupleList := by decide
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hmem)
  have hhigh_eval : corootEval e6HighestCoroot = (![0, -1, -1, -1, -1], ![-1, -1]) := by
    exact corootEval_toVec6 ⟨1, 2, 2, 3, 2, 1⟩
  have hdisj : Disjoint grade1Weights grade2Weights := by
    rw [grade1Weights_eq, grade2Weights_eq, Finset.disjoint_left]
    intro v hv1 hv2
    rcases List.mem_map.mp (List.mem_toFinset.mp hv1) with ⟨t1, ht1, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hv2) with ⟨t2, ht2, heq⟩
    have hteq := toHVec_injective heq
    subst hteq
    have hno : ∀ u ∈ g1TupleList, u ∉ g2TupleList := by decide
    exact hno t2 ht1 ht2
  exact ⟨hcard36, hcard0, hcard1, hcard2, hcard3,
         g1_image_eq.trans grade1Weights_eq.symm, hg1_card,
         g2_image_eq.trans grade2Weights_eq.symm, hg2_card,
         hhigh_mem, hhigh_eval, hdisj⟩

end AutomorphicGaloisIrred
