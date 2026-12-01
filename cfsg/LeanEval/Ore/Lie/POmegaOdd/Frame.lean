module

public import CFSG.Open.StatedDefs
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# POmegaOdd: frame lemmas

Characterisations of the isometry group of the odd-dimensional quadratic form as a subgroup (`mem_isoGrp`, `isometryCore_eq`) and of the stated `Ω` as the corresponding `IsoGrp` subgroup (`statedOmega_eq_IsoGrp`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

/-- The isometry group of `Q` as a subgroup with the obvious carrier. -/
@[expose] def IsoGrp {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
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

theorem mem_isoGrp {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) (A : GL ι K) :
    A ∈ IsoGrp Q ↔ ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v := Iff.rfl

theorem isometryCore_eq {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : CFSG.MatrixModel.isometryCore Q = IsoGrp Q := by
  unfold CFSG.MatrixModel.isometryCore
  exact le_antisymm ((Subgroup.closure_le _).mpr fun A hA => hA) (fun A hA => Subgroup.subset_closure hA)

theorem statedOmega_eq_IsoGrp {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : StatedOmega Q = ⁅IsoGrp Q, IsoGrp Q⁆ := by
  unfold StatedOmega
  rw [← isometryCore_eq]
  rfl

end CFSG.LeanEval.Ore
