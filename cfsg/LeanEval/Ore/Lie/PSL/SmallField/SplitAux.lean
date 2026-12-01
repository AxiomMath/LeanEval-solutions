module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitVec
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K]

theorem hK2_of_card [Fintype K] (hK : Fintype.card K = 2) (x : K) : x = 0 ∨ x = 1 := by
  classical
  by_contra h
  push Not at h
  have h1 : Fintype.card K ≥ 3 := by
    have : ({0, 1, x} : Finset K).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨0, 1, x, zero_ne_one, Ne.symm h.1, Ne.symm h.2, rfl⟩
    calc 3 = ({0, 1, x} : Finset K).card := this.symm
      _ ≤ Fintype.card K := Finset.card_le_univ _
  omega

theorem h11_of_card [Fintype K] (hK : Fintype.card K = 2) : (1 : K) + 1 = 0 := by
  rcases hK2_of_card hK (1 + 1) with h | h
  · exact h
  · exfalso
    have : (1 : K) = 0 := by
      have h' : (1 : K) + 1 = 1 + 0 := by rw [h, add_zero]
      exact add_left_cancel h'
    exact one_ne_zero this

theorem exists_dual_prescribed {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]
    {v : ι → V} (hv : LinearIndependent K v) (t : ι → K) :
    ∃ φ : V →ₗ[K] K, ∀ i, φ (v i) = t i := by
  classical
  let b := Basis.span hv
  let f : Submodule.span K (Set.range v) →ₗ[K] K := b.constr K t
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨g, fun i => ?_⟩
  have h1 : (b i : V) = v i := by simp [b]
  have h2 : g ((b i : V)) = f (b i) := by
    have := congrArg (fun h => h (b i)) hg
    simpa using this
  rw [← h1, h2]
  simp [f]

theorem dual_eq_dot {n : ℕ} (φ : (Fin n → K) →ₗ[K] K) : ∃ l : Fin n → K, ∀ x, φ x = l ⬝ᵥ x := by
  refine ⟨fun j => φ (Pi.single j 1), fun x => ?_⟩
  have hx : x = ∑ i, x i • (Pi.single i (1 : K) : Fin n → K) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [dotProduct, map_sum, mul_comm]

section count

open scoped Classical

variable [Fintype K]

theorem card_half_le {n : ℕ} (hK : Fintype.card K = 2) (r0 : Fin n → K) (S : Finset (Fin n → K))
    (x1 : Fin n → K) (hx1 : r0 ⬝ᵥ x1 = 1)
    (hSx : ∀ x ∈ S, x + x1 ∈ S) :
    (S.filter (fun x => r0 ⬝ᵥ x = 1)).card ≤ (S.filter (fun x => r0 ⬝ᵥ x = 0)).card := by
  apply Finset.card_le_card_of_injOn (fun x => x + x1)
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx ⊢
    refine ⟨hSx x hx.1, ?_⟩
    rw [dotProduct_add, hx.2, hx1, h11_of_card hK]
  · intro x _ y _ h
    simpa using h

theorem card_half_le' {n : ℕ} (r0 : Fin n → K) (S : Finset (Fin n → K))
    (x1 : Fin n → K) (hx1 : r0 ⬝ᵥ x1 = 1) (hSx : ∀ x ∈ S, x + x1 ∈ S) :
    (S.filter (fun x => r0 ⬝ᵥ x = 0)).card ≤ (S.filter (fun x => r0 ⬝ᵥ x = 1)).card := by
  apply Finset.card_le_card_of_injOn (fun x => x + x1)
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx ⊢
    refine ⟨hSx x hx.1, ?_⟩
    rw [dotProduct_add, hx.2, hx1, zero_add]
  · intro x _ y _ h
    simpa using h

theorem card_partition {n : ℕ} (hK : Fintype.card K = 2) (r0 : Fin n → K)
    (S : Finset (Fin n → K)) :
    S.card = (S.filter (fun x => r0 ⬝ᵥ x = 1)).card + (S.filter (fun x => r0 ⬝ᵥ x = 0)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => r0 ⬝ᵥ x = 1)
  rw [← h]
  congr 1
  apply congrArg
  apply Finset.filter_congr
  intro x _
  rcases hK2_of_card hK (r0 ⬝ᵥ x) with h | h <;> simp [h]

theorem half_le_of_submodule {n : ℕ} (hK : Fintype.card K = 2) (r0 : Fin n → K)
    (X : Submodule K (Fin n → K)) :
    2 * ((Finset.univ.filter (fun x => x ∈ X)).filter (fun x => r0 ⬝ᵥ x = 1)).card ≤
      (Finset.univ.filter (fun x => x ∈ X)).card := by
  set S := Finset.univ.filter (fun x => x ∈ X) with hS
  have hp := card_partition hK r0 S
  by_cases hex : ∃ x1 ∈ X, r0 ⬝ᵥ x1 = 1
  · obtain ⟨x1, hx1X, hx1⟩ := hex
    have := card_half_le hK r0 S x1 hx1 (fun x hx => by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact X.add_mem hx hx1X)
    omega
  · push Not at hex
    have : (S.filter (fun x => r0 ⬝ᵥ x = 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hex x hx
    omega

theorem exists_avoid {n : ℕ} (hK : Fintype.card K = 2) (r0 : Fin n → K) (hr : r0 ≠ 0)
    (X W : Submodule K (Fin n → K))
    (h : Nat.card X + Nat.card W < Nat.card (Fin n → K)) :
    ∃ z, r0 ⬝ᵥ z = 1 ∧ z ∉ X ∧ z ∉ W := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj⟩ : ∃ j, r0 j ≠ 0 := by
    by_contra h'; push Not at h'; exact hr (funext h')
  have hj1 : r0 j = 1 := (hK2_of_card hK _).resolve_left hj
  have hx0 : r0 ⬝ᵥ (Pi.single j 1 : Fin n → K) = 1 := by simp [hj1]
  have hV : (Finset.univ : Finset (Fin n → K)).card ≤
      2 * ((Finset.univ : Finset (Fin n → K)).filter (fun x => r0 ⬝ᵥ x = 1)).card := by
    have h1 := card_partition hK r0 Finset.univ
    have h2 := card_half_le' r0 Finset.univ (Pi.single j 1) hx0 (fun _ _ => Finset.mem_univ _)
    omega
  have hX := half_le_of_submodule hK r0 X
  have hW := half_le_of_submodule hK r0 W
  have hsub : ((Finset.univ : Finset (Fin n → K)).filter (fun x => r0 ⬝ᵥ x = 1)) ⊆ ((Finset.univ.filter (fun x => x ∈ X)).filter (fun x => r0 ⬝ᵥ x = 1)) ∪
      ((Finset.univ.filter (fun x => x ∈ W)).filter (fun x => r0 ⬝ᵥ x = 1)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hzX : z ∈ X
    · exact Or.inl ⟨hzX, hz⟩
    · exact Or.inr ⟨hcon z hz hzX, hz⟩
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le ((Finset.univ.filter (fun x => x ∈ X)).filter (fun x => r0 ⬝ᵥ x = 1))
    ((Finset.univ.filter (fun x => x ∈ W)).filter (fun x => r0 ⬝ᵥ x = 1))
  have hNX : Nat.card X = (Finset.univ.filter (fun x => x ∈ X)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hNW : Nat.card W = (Finset.univ.filter (fun x => x ∈ W)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hNV : Nat.card (Fin n → K) = (Finset.univ : Finset (Fin n → K)).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  omega

end count

end CFSG.LeanEval.Ore.F2
