module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Solving `β s + E s²` equations over a finite field -/

public section

namespace NikolovSegal.KeyThm.Prop71

open Polynomial

theorem solve_odd {k : Type*} [Field k] [Fintype k] (hodd : Fintype.card k % 2 = 1)
    {β : k} (hβ : β ≠ 0) (E₀ E₁ κ : k) :
    ∃ s₀ s₁ : k, (β * s₀ + E₀ * s₀ ^ 2) + (β * s₁ + E₁ * s₁ ^ 2) = κ := by
  by_cases h0 : E₀ = 0
  · refine ⟨κ / β, 0, ?_⟩
    subst h0
    field_simp
    simp
    ring
  by_cases h1 : E₁ = 0
  · refine ⟨0, κ / β, ?_⟩
    subst h1
    field_simp
    simp
    ring
  have hf : (C E₀ * X ^ 2 + C β * X + C 0 : k[X]).degree = 2 := degree_quadratic h0
  have hg : (C E₁ * X ^ 2 + C β * X + C (-κ) : k[X]).degree = 2 := degree_quadratic h1
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  refine ⟨a, b, ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hab
  linear_combination hab

end NikolovSegal.KeyThm.Prop71

namespace NikolovSegal.KeyThm.Prop71

section Even

variable {k : Type*} [Field k] [Fintype k] [CharP k 2]

/-- `s ↦ β s + E s²` is additive in characteristic `2`. -/
@[expose] def parab (β E : k) : k →+ k where
  toFun s := β * s + E * s ^ 2
  map_zero' := by simp
  map_add' s t := by
    rw [CharTwo.add_sq]; ring

theorem parab_apply (β E s : k) : parab β E s = β * s + E * s ^ 2 := rfl

theorem card_ker_parab_le {β : k} (hβ : β ≠ 0) (E : k) : Nat.card (parab β E).ker ≤ 2 := by
  classical
  have hsub : ((parab β E).ker : Set k) ⊆ ({0, -β / E} : Finset k) := by
    intro s hs
    have hs' : β * s + E * s ^ 2 = 0 := hs
    have : s * (β + E * s) = 0 := by linear_combination hs'
    rcases mul_eq_zero.mp this with h | h
    · simp [h]
    · by_cases hE : E = 0
      · exfalso; subst hE; simp at h; exact hβ h
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        right
        field_simp
        linear_combination h
  calc Nat.card (parab β E).ker = Set.ncard ((parab β E).ker : Set k) := Nat.card_coe_set_eq _
    _ ≤ Set.ncard (({0, -β / E} : Finset k) : Set k) := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = Finset.card ({0, -β / E} : Finset k) := Set.ncard_coe_finset _
    _ ≤ 2 := Finset.card_le_two

theorem two_mul_card_range_parab {β : k} (hβ : β ≠ 0) (E : k) :
    Nat.card k ≤ 2 * Nat.card (parab β E).range := by
  have h := AddSubgroup.card_ker_mul_card_range (parab β E)
  have h2 := card_ker_parab_le hβ E
  rw [← h]
  exact Nat.mul_le_mul_right _ h2

theorem solve_even {β : k} (hβ : β ≠ 0) (E : Fin 3 → k) :
    (∀ κ : k, ∃ s : Fin 3 → k, ∑ i, (β * s i + E i * (s i) ^ 2) = κ) ∨
    ∃ H : AddSubgroup k, (∀ u v w : k, u - v ∈ H ∨ v - w ∈ H ∨ u - w ∈ H) ∧
      (∀ i, ∀ h ∈ H, ∃ s : k, β * s + E i * s ^ 2 = h) := by
  classical
  let Hs : Fin 3 → AddSubgroup k := fun i => (parab β (E i)).range
  let S : AddSubgroup k := Hs 0 ⊔ Hs 1 ⊔ Hs 2
  by_cases hS : S = ⊤
  · left
    intro κ
    have hκ : κ ∈ S := by rw [hS]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hκ
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := AddSubgroup.mem_sup.mp hy
    obtain ⟨s₀, hs₀⟩ := hy₀
    obtain ⟨s₁, hs₁⟩ := hy₁
    obtain ⟨s₂, hs₂⟩ := hz
    refine ⟨![s₀, s₁, s₂], ?_⟩
    simp only [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [← parab_apply, ← parab_apply, ← parab_apply, hs₀, hs₁, hs₂]
  · right
    have hle : ∀ i, Hs i ≤ S := by
      intro i
      fin_cases i
      · exact le_trans le_sup_left le_sup_left
      · exact le_trans le_sup_right le_sup_left
      · exact le_sup_right
    have hcard : ∀ i, Nat.card k ≤ 2 * Nat.card (Hs i) := fun i => two_mul_card_range_parab hβ (E i)
    have hSle : Nat.card S ≤ Nat.card k := Nat.card_le_card_of_injective _ Subtype.val_injective
    have hmul := AddSubgroup.card_mul_index S
    have hidx : S.index = 2 := by
      have h1 : S.index ≠ 1 := fun h => hS (AddSubgroup.index_eq_one.mp h)
      have h2 : S.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
      have h3 : Nat.card (Hs 0) ≤ Nat.card S := Nat.card_le_card_of_injective
        (Set.inclusion (hle 0)) (Set.inclusion_injective _)
      have h4 := hcard 0
      have hpos : 0 < Nat.card S := Nat.card_pos
      have : S.index ≤ 2 := by
        by_contra hgt
        push Not at hgt
        nlinarith
      omega
    have hHS : ∀ i, Hs i = S := by
      intro i
      refine AddSubgroup.eq_of_le_of_card_ge (hle i) ?_
      have := hcard i
      rw [hidx] at hmul
      omega
    refine ⟨S, ?_, ?_⟩
    · intro u v w
      have hc : Nat.card (k ⧸ S) = 2 := by
        rw [← AddSubgroup.index]; exact hidx
      haveI : Fintype (k ⧸ S) := Fintype.ofFinite _
      have key : ∀ a b : k, ((a : k ⧸ S) = (b : k ⧸ S)) → a - b ∈ S := by
        intro a b hab
        have := QuotientAddGroup.eq.mp hab
        have h2 := S.neg_mem this
        simpa [sub_eq_neg_add] using h2
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      have huv : (u : k ⧸ S) ≠ v := fun h => h1 (key _ _ h)
      have hvw : (v : k ⧸ S) ≠ w := fun h => h2 (key _ _ h)
      have huw : (u : k ⧸ S) ≠ w := fun h => h3 (key _ _ h)
      have h3c : ({(u : k ⧸ S), (v : k ⧸ S), (w : k ⧸ S)} : Finset (k ⧸ S)).card = 3 :=
        Finset.card_eq_three.mpr ⟨_, _, _, huv, huw, hvw, rfl⟩
      have := Finset.card_le_univ ({(u : k ⧸ S), (v : k ⧸ S), (w : k ⧸ S)} : Finset (k ⧸ S))
      rw [h3c, ← Nat.card_eq_fintype_card, hc] at this
      omega
    · intro i h hh
      rw [← hHS i] at hh
      exact hh
end Even

end NikolovSegal.KeyThm.Prop71
