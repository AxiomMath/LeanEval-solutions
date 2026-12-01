module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Module.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Avoidance counting for `split_ge4`

A finite union of subspaces `S i ⊓ P` cannot cover `P` when
`1 + ∑ (|S i ⊓ P| - 1) < |P|`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_mem_avoid [Finite V] {ι : Type*} (P : Submodule K V) (s : Finset ι)
    (S : ι → Submodule K V)
    (h : (∑ i ∈ s, (Nat.card ↥(S i ⊓ P) - 1)) + 1 < Nat.card ↥P) :
    ∃ v ∈ P, ∀ i ∈ s, v ∉ S i := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  have hsub : (P : Set V).toFinset ⊆
      insert (0 : V) (s.biUnion fun i => ((S i ⊓ P : Submodule K V) : Set V).toFinset.erase 0) := by
    intro v hv
    rw [Set.mem_toFinset] at hv
    by_cases h0 : v = 0
    · simp [h0]
    · obtain ⟨i, hi, hvi⟩ := hcon v hv
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      exact ⟨i, hi, Finset.mem_erase.2 ⟨h0, by simpa using ⟨hvi, hv⟩⟩⟩
  have hcard := Finset.card_le_card hsub
  have hb := Finset.card_biUnion_le (s := s)
    (t := fun i => ((S i ⊓ P : Submodule K V) : Set V).toFinset.erase 0)
  have hsum : ∑ i ∈ s, (((S i ⊓ P : Submodule K V) : Set V).toFinset.erase 0).card =
      ∑ i ∈ s, (Nat.card ↥(S i ⊓ P) - 1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_erase_of_mem (by simp), Nat.card_eq_fintype_card, Set.toFinset_card]
    rfl
  have h2 : (P : Set V).toFinset.card = Nat.card ↥P := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
  have h3 := (Finset.card_insert_le (0 : V)
    (s.biUnion fun i => ((S i ⊓ P : Submodule K V) : Set V).toFinset.erase 0))
  omega


theorem exists_mem_avoid₂ [Finite V] {ι₁ ι₂ : Type*} (P : Submodule K V) (s₁ : Finset ι₁)
    (S₁ : ι₁ → Submodule K V) (s₂ : Finset ι₂) (S₂ : ι₂ → Submodule K V)
    (h : (∑ i ∈ s₁, (Nat.card ↥(S₁ i ⊓ P) - 1)) + (∑ j ∈ s₂, (Nat.card ↥(S₂ j ⊓ P) - 1)) + 1 <
      Nat.card ↥P) :
    ∃ v ∈ P, (∀ i ∈ s₁, v ∉ S₁ i) ∧ ∀ j ∈ s₂, v ∉ S₂ j := by
  classical
  obtain ⟨v, hv, hv'⟩ := exists_mem_avoid P (s₁.disjSum s₂) (Sum.elim S₁ S₂) (by
    rw [Finset.sum_disjSum]; simpa using h)
  refine ⟨v, hv, fun i hi => ?_, fun j hj => ?_⟩
  · simpa using hv' (Sum.inl i) (by simpa using hi)
  · simpa using hv' (Sum.inr j) (by simpa using hj)

theorem exists_mem_avoid_fam [Finite V] {m : ℕ} (ι : Fin m → Type*) [∀ j, Fintype (ι j)]
    (P : Submodule K V) (S : ∀ j, ι j → Submodule K V)
    (h : (∑ j, ∑ i, (Nat.card ↥(S j i ⊓ P) - 1)) + 1 < Nat.card ↥P) :
    ∃ v ∈ P, ∀ j i, v ∉ S j i := by
  classical
  obtain ⟨v, hv, hv'⟩ := exists_mem_avoid P (Finset.univ : Finset (Σ j, ι j))
    (fun x => S x.1 x.2) (by
      rw [Fintype.sum_sigma]; simpa using h)
  exact ⟨v, hv, fun j i => hv' ⟨j, i⟩ (Finset.mem_univ _)⟩

theorem natCard_submodule [Finite K] [Finite V] (S : Submodule K V) :
    Nat.card ↥S = Nat.card K ^ finrank K ↥S := by
  haveI : Module.Finite K V := Module.Finite.of_finite
  haveI : Module.Finite K ↥S := inferInstance
  exact Module.natCard_eq_pow_finrank (K := K) (V := ↥S)

/-- A proper subspace of `P` has at most `|P| / q` elements. -/
theorem natCard_mul_le [Finite K] [Finite V] (S P : Submodule K V) (h : S ⊓ P < P) :
    Nat.card K * Nat.card ↥(S ⊓ P) ≤ Nat.card ↥P := by
  haveI : Module.Finite K V := Module.Finite.of_finite
  have hlt : finrank K ↥(S ⊓ P) < finrank K ↥P := by
    have : (S ⊓ P : Submodule K V) < P := h
    exact Submodule.finrank_lt_finrank_of_lt this
  rw [natCard_submodule (S ⊓ P), natCard_submodule P, ← pow_succ']
  exact Nat.pow_le_pow_right Finite.card_pos hlt

/-- `q` proper subspaces do not cover `P`. -/
theorem exists_mem_avoid_proper [Finite K] [Finite V] {ι : Type*} (P : Submodule K V)
    (s : Finset ι) (S : ι → Submodule K V) (hs : s.card ≤ Nat.card K)
    (hp : ∀ i ∈ s, S i ⊓ P < P) : ∃ v ∈ P, ∀ i ∈ s, v ∉ S i := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · exact ⟨0, P.zero_mem, by simp⟩
  apply exists_mem_avoid P s S
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  set q := Nat.card K
  set t := Nat.card ↥P
  have hm : ∀ i ∈ s, q * Nat.card ↥(S i ⊓ P) ≤ t := fun i hi => natCard_mul_le _ _ (hp i hi)
  have hpos : ∀ i, 1 ≤ Nat.card ↥(S i ⊓ P) := fun i => Finite.card_pos
  have h1 : ∀ i ∈ s, Nat.card ↥(S i ⊓ P) - 1 ≤ t / q - 1 := fun i hi => by
    have : Nat.card ↥(S i ⊓ P) ≤ t / q := (Nat.le_div_iff_mul_le (by omega)).2 (by
      rw [mul_comm]; exact hm i hi)
    omega
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, smul_eq_mul] at h2
  have h3 : s.card * (t / q - 1) ≤ q * (t / q - 1) := Nat.mul_le_mul_right _ hs
  have h4 : q * (t / q) ≤ t := Nat.mul_div_le t q
  have h5 : 1 ≤ t / q := (Nat.le_div_iff_mul_le (by omega)).2 (by
    have := hm i0 hi0; have := hpos i0; nlinarith)
  obtain ⟨u', hu'⟩ : ∃ u', t / q = u' + 1 := ⟨t / q - 1, by omega⟩
  rw [hu'] at h2 h3 h4
  simp only [Nat.add_sub_cancel] at h2 h3
  have : q * (u' + 1) = q * u' + q := by ring
  omega

theorem arith1 (q t u a0 a1 a2 k b : ℕ) (hq : 4 ≤ q) (hqu : q * u ≤ t) (hu : q ^ 3 ≤ u)
    (h0 : a0 ≤ u) (h1 : a1 ≤ u) (h2 : a2 ≤ u) (hk : k + 1 ≤ q) (hb : b + 1 = q ^ 2) :
    a0 + a1 + a2 + k * b + 1 < t := by
  have hkb : k * b ≤ (q - 1) * b := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hkb
  have h3 : q' * b + 1 < (q' + 1) ^ 3 := by
    have : b = (q' + 1) ^ 2 - 1 := by omega
    nlinarith
  have h4 : 4 * u ≤ (q' + 1) * u := Nat.mul_le_mul_right _ hq
  nlinarith

theorem arith2 (q t u a0 k b : ℕ) (hq : 4 ≤ q) (hqu : q * u ≤ t) (hu : q ^ 3 ≤ u)
    (h0 : a0 ≤ u) (hk : k + 1 ≤ q) (hb : b + 1 = q ^ 3) :
    a0 + k * b + 1 < t := by
  have hkb : k * b ≤ (q - 1) * b := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hkb
  nlinarith

end CFSG.LeanEval.Ore.GLCore
