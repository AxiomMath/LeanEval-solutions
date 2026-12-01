module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs

set_option maxSynthPendingDepth 3

/-!
# Topological facts about codimension-one points (helpers for `Vanishing.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}}

theorem le_iff_specializes {x y : X} : x ≤ y ↔ y ⤳ x := Iff.rfl

/-- A maximal point (coheight `0`) of an irreducible scheme has dense closure. -/
theorem closure_eq_univ_of_isMax [IrreducibleSpace X] {z : X} (hz : IsMax z) :
    closure {z} = Set.univ := by
  have h1 : z ≤ genericPoint X := le_iff_specializes.2 (genericPoint_specializes z)
  have h2 : genericPoint X ≤ z := hz h1
  have h3 : z ⤳ genericPoint X := le_iff_specializes.1 h2
  have h4 := (genericPoint_spec X).def
  apply Set.eq_univ_of_univ_subset
  rw [← h4]
  exact closure_minimal (by simpa using specializes_iff_mem_closure.1 h3) isClosed_closure

/-- If `z ⤳ y` with `y` of codimension one, then `z = y` or `z` is generic. -/
theorem eq_or_closure_eq_univ [IrreducibleSpace X] {y z : X} (hy : coheight y = 1) (h : z ⤳ y) :
    z = y ∨ closure {z} = Set.univ := by
  by_cases hzy : z = y
  · exact Or.inl hzy
  right
  have hlt : y < z := lt_of_le_not_ge (le_iff_specializes.2 h)
    (fun h' => hzy (h.antisymm (le_iff_specializes.1 h')).eq)
  have h1 := Order.coheight_add_one_le hlt
  rw [hy] at h1
  have h0 : coheight z = 0 := by
    have : coheight z + 1 ≤ 0 + 1 := by simpa using h1
    exact le_antisymm ((ENat.add_le_add_iff_right (by simp)).1 this) zero_le
  exact closure_eq_univ_of_isMax (Order.coheight_eq_zero.1 h0)

/-- Two codimension-one points, one in the closure of the other, are equal. -/
theorem eq_of_mem_closure_codimOne [IrreducibleSpace X] {x y : X} (hx : coheight x = 1)
    (hy : coheight y = 1) (h : y ∈ closure {x}) : y = x := by
  rcases eq_or_closure_eq_univ hy (specializes_iff_mem_closure.2 h) with h' | h'
  · exact h'.symm
  · exfalso
    have hz : IsMax x := by
      intro w _
      exact le_iff_specializes.2 (specializes_iff_mem_closure.2 (by rw [h']; trivial))
    have := Order.coheight_eq_zero.2 hz
    rw [hx] at this
    exact one_ne_zero this

/-- A closed irreducible proper subset through a codimension-one point `y` is `closure {y}`. -/
theorem eq_closure_of_codimOne_mem [IrreducibleSpace X] {Z : Set X} (hZ : IsClosed Z)
    (hirr : IsIrreducible Z) (hne : Z ≠ Set.univ) {y : X} (hy : coheight y = 1) (hyZ : y ∈ Z) :
    Z = closure {y} := by
  obtain ⟨z, hz⟩ := QuasiSober.sober hirr hZ
  have hzZ : closure {z} = Z := hz.def
  rcases eq_or_closure_eq_univ hy (specializes_iff_mem_closure.2 (hzZ ▸ hyZ)) with h | h
  · rw [← hzZ, h]
  · exact absurd (hzZ ▸ h) hne

end KLOS.Lsim

end
