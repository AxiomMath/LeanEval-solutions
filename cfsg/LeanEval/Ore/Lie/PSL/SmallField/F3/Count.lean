module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitLin

/-!
Counting over a finite field `K` (`q = |K|`): sizes of subspaces and of fibres of linear maps.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Module

universe u

variable {K : Type u} [Field K] [Fintype K]

section count

open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

theorem card_mem_submodule (S : Submodule K V) :
    (Finset.univ.filter fun x : V => x ∈ S).card = Fintype.card K ^ finrank K S := by
  rw [← Fintype.card_subtype]
  exact Module.card_eq_pow_finrank (K := K) (V := S)

/-- fibres of a linear map have at most `q ^ dim ker` elements -/
theorem card_fiber_le (f : V →ₗ[K] W) (w : W) :
    (Finset.univ.filter fun x : V => f x = w).card ≤ Fintype.card K ^ finrank K (LinearMap.ker f) := by
  by_cases h : ∃ x0, f x0 = w
  · obtain ⟨x0, hx0⟩ := h
    rw [← card_mem_submodule]
    apply Finset.card_le_card_of_injOn (fun x => x - x0)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      simp [hx, hx0]
    · intro x _ y _ hxy
      simpa using hxy
  · push Not at h
    have : (Finset.univ.filter fun x : V => f x = w) = ∅ := by
      ext x; simp [h x]
    rw [this]; simp

theorem card_fiber_ge (f : V →ₗ[K] W) (w : W) (x0 : V) (hx0 : f x0 = w) :
    Fintype.card K ^ finrank K (LinearMap.ker f) ≤ (Finset.univ.filter fun x : V => f x = w).card := by
  rw [← card_mem_submodule]
  apply Finset.card_le_card_of_injOn (fun x => x + x0)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      LinearMap.mem_ker] at hx ⊢
    simp [hx, hx0]
  · intro x _ y _ hxy
    simpa using hxy

/-- hyperplane sections of a subspace -/
theorem card_section_le (S : Submodule K V) (φ : V →ₗ[K] K) :
    (Finset.univ.filter fun x : V => x ∈ S ∧ φ x = 1).card ≤
      Fintype.card K ^ (finrank K S - 1) := by
  by_cases h : ∃ x0, x0 ∈ S ∧ φ x0 = 1
  · obtain ⟨x0, hx0S, hx0⟩ := h
    have hker : finrank K (LinearMap.ker (φ.domRestrict S)) + 1 = finrank K S := by
      have := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict S)
      have hr : LinearMap.range (φ.domRestrict S) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro c
        exact ⟨⟨c • x0, S.smul_mem c hx0S⟩, by simp [hx0]⟩
      rw [hr, finrank_top] at this
      simp only [finrank_self] at this
      omega
    have hc := card_fiber_le (φ.domRestrict S) 1
    have hcard : (Finset.univ.filter fun x : V => x ∈ S ∧ φ x = 1).card =
        (Finset.univ.filter fun x : S => (φ.domRestrict S) x = 1).card := by
      apply Finset.card_bij (fun x hx => (⟨x, (Finset.mem_filter.1 hx).2.1⟩ : S))
      · intro x hx
        have := (Finset.mem_filter.1 hx).2.2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using this⟩
      · intro x _ y _ hxy; simpa using hxy
      · intro y hy
        refine ⟨y, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨y.2, by simpa using hy⟩
    rw [hcard]
    calc _ ≤ _ := hc
      _ = _ := by rw [show finrank K (LinearMap.ker (φ.domRestrict S)) = finrank K S - 1 by omega]
  · push Not at h
    have : (Finset.univ.filter fun x : V => x ∈ S ∧ φ x = 1) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hx => h x hx.1 |>.elim hx.2
    rw [this]; simp

end count

end CFSG.LeanEval.Ore.F3
