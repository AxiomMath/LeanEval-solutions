module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.Count
public import LeanEval.Ore.Lie.PSL.SmallField.SplitDlt

/-!
Avoidance in `F₃⁴`: the affine hyperplane `{r0 ⬝ᵥ u = 1}` (27 points) is not covered by four
subspaces and a small finite set of total weight `< 27`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

open scoped Classical in
theorem exists_u_avoid4 (hK : Fintype.card K = 3) (r0 : Fin 4 → K) (hr : r0 ≠ 0)
    (S1 S2 S3 S4 : Submodule K (Fin 4 → K)) (E : Finset (Fin 4 → K)) (d1 d2 d3 d4 m : ℕ)
    (h1 : finrank K S1 ≤ d1) (h2 : finrank K S2 ≤ d2) (h3 : finrank K S3 ≤ d3)
    (h4 : finrank K S4 ≤ d4) (hE : E.card ≤ m) (hlt : 3 ^ (d1 - 1) + 3 ^ (d2 - 1) + 3 ^ (d3 - 1) +
      3 ^ (d4 - 1) + m < 27) :
    ∃ u, r0 ⬝ᵥ u = 1 ∧ u ∉ S1 ∧ u ∉ S2 ∧ u ∉ S3 ∧ u ∉ S4 ∧ u ∉ E := by
  obtain ⟨j, hj⟩ : ∃ j, r0 j ≠ 0 := by
    by_contra h'; push Not at h'; exact hr (funext h')
  have hx0 : r0 ⬝ᵥ (Pi.single j (r0 j)⁻¹ : Fin 4 → K) = 1 := by
    simp [dotProduct, Pi.single_apply, hj]
  have hker := finrank_dot_ker r0 _ hx0
  have hbig := card_fiber_ge (dotLin r0) 1 _ hx0
  rw [hK] at hbig
  have hk3 : finrank K (LinearMap.ker (dotLin r0)) = 3 := by simpa using hker
  rw [hk3] at hbig
  have hsec : ∀ (S : Submodule K (Fin 4 → K)) (d : ℕ), finrank K S ≤ d →
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S ∧ dotLin r0 x = 1).card ≤ 3 ^ (d - 1) := by
    intro S d hd
    have := card_section_le S (dotLin r0)
    rw [hK] at this
    exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  by_contra hcon
  push Not at hcon
  set A := Finset.univ.filter fun x : Fin 4 → K => dotLin r0 x = 1 with hA
  have hsub : A ⊆ (Finset.univ.filter fun x : Fin 4 → K => x ∈ S1 ∧ dotLin r0 x = 1) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S2 ∧ dotLin r0 x = 1) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S3 ∧ dotLin r0 x = 1) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S4 ∧ dotLin r0 x = 1) ∪ E := by
    intro x hx
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : r0 ⬝ᵥ x = 1 := hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases a1 : x ∈ S1
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a1, hx⟩)))
    by_cases a2 : x ∈ S2
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a2, hx⟩)))
    by_cases a3 : x ∈ S3
    · exact Or.inl (Or.inl (Or.inr ⟨a3, hx⟩))
    by_cases a4 : x ∈ S4
    · exact Or.inl (Or.inr ⟨a4, hx⟩)
    exact Or.inr (hcon x hx' a1 a2 a3 a4)
  have hc := Finset.card_le_card hsub
  have := Finset.card_union_le ((((Finset.univ.filter fun x : Fin 4 → K => x ∈ S1 ∧ dotLin r0 x = 1) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S2 ∧ dotLin r0 x = 1)) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S3 ∧ dotLin r0 x = 1)) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S4 ∧ dotLin r0 x = 1)) E
  have := Finset.card_union_le (((Finset.univ.filter fun x : Fin 4 → K => x ∈ S1 ∧ dotLin r0 x = 1) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S2 ∧ dotLin r0 x = 1)) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S3 ∧ dotLin r0 x = 1))
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S4 ∧ dotLin r0 x = 1)
  have := Finset.card_union_le ((Finset.univ.filter fun x : Fin 4 → K => x ∈ S1 ∧ dotLin r0 x = 1) ∪
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S2 ∧ dotLin r0 x = 1))
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S3 ∧ dotLin r0 x = 1)
  have := Finset.card_union_le (Finset.univ.filter fun x : Fin 4 → K => x ∈ S1 ∧ dotLin r0 x = 1)
      (Finset.univ.filter fun x : Fin 4 → K => x ∈ S2 ∧ dotLin r0 x = 1)
  have e1 := hsec S1 d1 h1
  have e2 := hsec S2 d2 h2
  have e3 := hsec S3 d3 h3
  have e4 := hsec S4 d4 h4
  have : 27 ≤ A.card := by simpa using hbig
  omega

end CFSG.LeanEval.Ore.F3
