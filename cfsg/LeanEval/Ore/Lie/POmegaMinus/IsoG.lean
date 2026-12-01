module

public import CFSG.Open.StatedDefs

/-!
# The isometry group with an explicit carrier (private copy to avoid import clashes)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

/-- The isometry group of `Q` as a subgroup with the obvious carrier. -/
@[expose] def IsoG {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : Subgroup (GL ι K) where
  carrier := {A | ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro A B hA hB v
    simp only [Set.mem_setOf_eq] at *
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA, hB]
  inv_mem' := by
    intro A hA v
    simp only [Set.mem_setOf_eq] at *
    have := hA (Matrix.mulVec ((A⁻¹ : GL ι K) : Matrix ι ι K) v)
    rw [Matrix.mulVec_mulVec] at this
    simpa using this.symm

theorem mem_isoG {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) (A : GL ι K) :
    A ∈ IsoG Q ↔ ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v := Iff.rfl

theorem isometryCore_eq_isoG {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : CFSG.MatrixModel.isometryCore Q = IsoG Q := by
  unfold CFSG.MatrixModel.isometryCore
  exact le_antisymm ((Subgroup.closure_le _).mpr fun A hA => hA)
    (fun A hA => Subgroup.subset_closure hA)

end CFSG.LeanEval.Ore.OmegaMinus
