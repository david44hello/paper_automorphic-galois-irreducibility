/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import AutomorphicGaloisIrred.Core
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Kummer Split-Prime Union Bound and Eq. (6.6) Cycle-Product Density-Zero Engine (§6.3--§6.4)

Unconditional pure-Mathlib `v4.35.0` proof of `kummer_split_prime_and_eq_6_6_density_zero`:
1. Completely-split union bound (`§6.3`): if `|Ω| < 2^s` and each `φ τ : G →* Multiplicative (Fin s → ZMod 2)`
   is surjective, then `∃ g : G, ∀ τ, φ τ g ≠ 1`.
2. Exact cycle-product count (`Eq. (6.6)`): for nonempty `C : Finset Ω`,
   `|{ε : SignMatrix Ω N | subsetPasses C ε}| = 2^((|Ω| - 1) * N)`.
3. Uniform permutation union bound (`§6.4`): for any `σ : Equiv.Perm Ω`,
   `|{ε : SignMatrix Ω N | someCyclePasses σ ε}| ≤ |Ω| * 2^((|Ω| - 1) * N)`.
4. Density-zero limit (`§6.4`): `0 ≤ d` and `∀ N, d ≤ m * (1/2)^N` imply `d = 0`.
-/

@[expose] public section

namespace AutomorphicGaloisIrred

universe u v

open scoped BigOperators

/-! ### Private Helpers -/

private lemma card_ker_mul_eq_card {G : Type u} {H : Type v} [Group G] [Group H] [Fintype G]
    [Fintype H] [DecidableEq H] (f : G →* H) (hsurj : Function.Surjective f) :
    Fintype.card H * (Finset.univ.filter fun g : G => f g = 1).card = Fintype.card G := by
  classical
  have hfiber : ∀ y : H, (Finset.univ.filter fun g : G => f g = y).card =
      (Finset.univ.filter fun g : G => f g = 1).card := by
    intro y
    rcases hsurj y with ⟨g0, rfl⟩
    refine Finset.card_bij (fun g _ => g0⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_mul, map_inv, hg, inv_mul_cancel]
    · intro g1 _ g2 _ h
      exact mul_left_cancel h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g0 * g, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hg, mul_one]
  have hsum : (Finset.univ : Finset G).card =
      ∑ y : H, (Finset.univ.filter fun g : G => f g = y).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := (Finset.univ : Finset H))
      (fun _ _ => Finset.mem_univ _)]
  rw [Finset.card_univ] at hsum
  calc
    Fintype.card H * (Finset.univ.filter fun g : G => f g = 1).card
        = ∑ _y : H, (Finset.univ.filter fun g : G => f g = 1).card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ∑ y : H, (Finset.univ.filter fun g : G => f g = y).card := by
          refine Finset.sum_congr rfl (fun y _ => (hfiber y).symm)
    _ = Fintype.card G := hsum.symm

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc
    a = a + 0 := (add_zero a).symm
    _ = a + (b + b) := by rw [zmod2_add_self b]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private lemma card_subsetPasses {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (C : Finset Ω) (N : ℕ) (hC : C.Nonempty) :
    (Finset.univ.filter fun ε : SignMatrix Ω N => subsetPasses C ε).card =
      2 ^ ((Fintype.card Ω - 1) * N) := by
  rcases hC with ⟨ρ0, hρ0⟩
  let SubT := {ρ : Ω // ρ ≠ ρ0}
  let toFun : {ε : SignMatrix Ω N // subsetPasses C ε} → (SubT × Fin N → ZMod 2) :=
    fun ⟨ε, _⟩ p => ε (p.1.1, p.2)
  let invFun : (SubT × Fin N → ZMod 2) → {ε : SignMatrix Ω N // subsetPasses C ε} :=
    fun f =>
      ⟨fun p =>
        if h : p.1 = ρ0 then
          ∑ ρ' ∈ C.erase ρ0, (if h' : ρ' = ρ0 then 0 else f (⟨ρ', h'⟩, p.2))
        else f (⟨p.1, h⟩, p.2),
       fun i => by
        rw [← Finset.add_sum_erase C _ hρ0]
        simp only [↓reduceDIte]
        have hsum_eq :
            ∑ x ∈ C.erase ρ0, (if h : x = ρ0 then
              ∑ ρ' ∈ C.erase ρ0, (if h' : ρ' = ρ0 then 0 else f (⟨ρ', h'⟩, i))
            else f (⟨x, h⟩, i)) =
            ∑ ρ' ∈ C.erase ρ0, (if h' : ρ' = ρ0 then 0 else f (⟨ρ', h'⟩, i)) := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hxne : x ≠ ρ0 := (Finset.mem_erase.mp hx).1
          simp only [hxne, ↓reduceDIte]
        rw [hsum_eq, zmod2_add_self]⟩
  have e : {ε : SignMatrix Ω N // subsetPasses C ε} ≃ (SubT × Fin N → ZMod 2) :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro ⟨ε, hε⟩
        apply Subtype.ext
        funext ⟨ρ, i⟩
        by_cases hρ : ρ = ρ0
        · rw [hρ]
          simp only [invFun, toFun, ↓reduceDIte]
          have hi := hε i
          rw [← Finset.add_sum_erase C _ hρ0] at hi
          have hsum_eq :
              ∑ ρ' ∈ C.erase ρ0, (if h' : ρ' = ρ0 then 0 else ε (ρ', i)) =
              ∑ ρ' ∈ C.erase ρ0, ε (ρ', i) := by
            refine Finset.sum_congr rfl (fun ρ' hρ' => ?_)
            have hne : ρ' ≠ ρ0 := (Finset.mem_erase.mp hρ').1
            simp only [hne, ↓reduceDIte]
          rw [hsum_eq]
          exact (zmod2_eq_of_add_eq_zero hi).symm
        · simp only [invFun, toFun, hρ, ↓reduceDIte]
      right_inv := by
        intro f
        funext ⟨⟨ρ, hρ⟩, i⟩
        simp only [toFun, invFun, hρ, ↓reduceDIte] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_prod,
    ZMod.card, Fintype.card_fin]
  have hsubcard : Fintype.card SubT = Fintype.card Ω - 1 := by
    simp [SubT]
  rw [hsubcard]

/-! ### Public Theorem (Verbatim `Challenge.lean` Signature) -/

/-- Sections 6.3--6.4, Lemma 6.3 union bound & Eq. (6.6) Kummer cycle-product density-zero engine. -/
theorem kummer_split_prime_and_eq_6_6_density_zero :
    (∀ {G Ω : Type u} [Group G] [Fintype G] [Fintype Ω] (s : ℕ)
      (φ : Ω → (G →* Multiplicative (Fin s → ZMod 2))),
      Fintype.card Ω < 2 ^ s →
      (∀ τ : Ω, Function.Surjective (φ τ)) →
      ∃ g : G, ∀ τ : Ω, φ τ g ≠ 1) ∧
    (∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (C : Finset Ω) (N : ℕ),
      C.Nonempty →
      (Finset.univ.filter fun ε : SignMatrix Ω N => subsetPasses C ε).card =
        2 ^ ((Fintype.card Ω - 1) * N)) ∧
    (∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω) (N : ℕ),
      (Finset.univ.filter fun ε : SignMatrix Ω N => someCyclePasses σ ε).card ≤
        Fintype.card Ω * 2 ^ ((Fintype.card Ω - 1) * N)) ∧
    (∀ (m : ℕ) (d : ℝ), 0 ≤ d → (∀ N : ℕ, d ≤ (m : ℝ) * ((1 : ℝ) / 2) ^ N) → d = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G Ω _ _ _ s φ hcard hsurj
    classical
    let bad : Ω → Finset G := fun τ => Finset.univ.filter fun g : G => φ τ g = 1
    have hHcard : Fintype.card (Multiplicative (Fin s → ZMod 2)) = 2 ^ s := by
      rw [Fintype.card_multiplicative, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hbad_card : ∀ τ : Ω, 2 ^ s * (bad τ).card = Fintype.card G := by
      intro τ
      rw [← hHcard]
      exact card_ker_mul_eq_card (φ τ) (hsurj τ)
    have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    have h2pos : 0 < 2 ^ s := pow_pos (by norm_num) s
    have hmul_lt : 2 ^ s * (Finset.univ.biUnion bad).card < 2 ^ s * Fintype.card G := by
      calc
        2 ^ s * (Finset.univ.biUnion bad).card
            ≤ 2 ^ s * ∑ τ : Ω, (bad τ).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ τ : Ω, 2 ^ s * (bad τ).card := by rw [Finset.mul_sum]
        _ = ∑ _τ : Ω, Fintype.card G := Finset.sum_congr rfl (fun τ _ => hbad_card τ)
        _ = Fintype.card Ω * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ < 2 ^ s * Fintype.card G := Nat.mul_lt_mul_of_pos_right hcard hGpos
    have hlt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset G).card := by
      rw [Finset.card_univ]
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨g, _, hg⟩
    refine ⟨g, fun τ hτ => hg ?_⟩
    exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ τ,
      Finset.mem_filter.mpr ⟨Finset.mem_univ g, hτ⟩⟩
  · intro Ω _ _ C N hC
    exact card_subsetPasses C N hC
  · intro Ω _ _ σ N
    have hsub : (Finset.univ.filter fun ε : SignMatrix Ω N => someCyclePasses σ ε) ⊆
        Finset.univ.biUnion (fun τ : Ω =>
          Finset.univ.filter fun ε : SignMatrix Ω N => subsetPasses (permCycle σ τ) ε) := by
      intro ε hε
      rcases (Finset.mem_filter.mp hε).2 with ⟨τ, hτ⟩
      exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ τ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hτ⟩⟩
    calc
      (Finset.univ.filter fun ε : SignMatrix Ω N => someCyclePasses σ ε).card
          ≤ (Finset.univ.biUnion (fun τ : Ω =>
              Finset.univ.filter fun ε : SignMatrix Ω N => subsetPasses (permCycle σ τ) ε)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ τ : Ω, (Finset.univ.filter fun ε : SignMatrix Ω N =>
              subsetPasses (permCycle σ τ) ε).card := Finset.card_biUnion_le
      _ = ∑ _τ : Ω, 2 ^ ((Fintype.card Ω - 1) * N) := by
            refine Finset.sum_congr rfl (fun τ _ => ?_)
            have hne : (permCycle σ τ).Nonempty := by
              have hpos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨τ⟩
              exact ⟨(σ ^ (0 : ℕ)) τ,
                Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩⟩
            exact card_subsetPasses (permCycle σ τ) N hne
      _ = Fintype.card Ω * 2 ^ ((Fintype.card Ω - 1) * N) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · intro m d hd0 hbound
    have hlim : Filter.Tendsto (fun N : ℕ => (m : ℝ) * ((1 : ℝ) / 2) ^ N)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun N : ℕ => ((1 : ℝ) / 2) ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using h0.const_mul (m : ℝ)
    have hd_le : d ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hbound)
    exact le_antisymm hd_le hd0

end AutomorphicGaloisIrred
