module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.Defs

/-! # Generators of `SL_2(5)` -/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix

/-- Generator of order 4 of `SL_2(5)`. -/
def sl25A : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![0, 4; 1, 0], by decide +kernel⟩
/-- Generator of order 3 of `SL_2(5)`. -/
def sl25B : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![0, 1; 4, 4], by decide +kernel⟩

private def sl25Step (S : Finset (SpecialLinearGroup (Fin 2) (ZMod 5))) :
    Finset (SpecialLinearGroup (Fin 2) (ZMod 5)) :=
  S ∪ S.image (· * sl25A) ∪ S.image (· * sl25B)

private theorem sl25Step_sub (S : Finset (SpecialLinearGroup (Fin 2) (ZMod 5)))
    (h : ∀ x ∈ S, x ∈ Subgroup.closure {sl25A, sl25B}) :
    ∀ x ∈ sl25Step S, x ∈ Subgroup.closure {sl25A, sl25B} := by
  intro x hx
  simp only [sl25Step, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact h x hx
  · exact Subgroup.mul_mem _ (h y hy) (Subgroup.subset_closure (by simp))
  · exact Subgroup.mul_mem _ (h y hy) (Subgroup.subset_closure (by simp))

private theorem sl25_bfs : (sl25Step^[20] {1}) = Finset.univ := by decide +kernel

theorem sl25_closure_eq_top : Subgroup.closure {sl25A, sl25B} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have : ∀ n, ∀ x ∈ (sl25Step^[n] {1}), x ∈ Subgroup.closure {sl25A, sl25B} := by
    intro n
    induction n with
    | zero => intro x hx; simp at hx; subst hx; exact Subgroup.one_mem _
    | succ n ih => rw [Function.iterate_succ_apply']; exact sl25Step_sub _ ih
  exact this 20 x (by rw [sl25_bfs]; simp)

end NikolovSegal.MS.Forms.AbsIrr
