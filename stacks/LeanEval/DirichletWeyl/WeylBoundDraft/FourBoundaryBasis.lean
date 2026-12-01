module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourBoundaryBasisCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourTensorNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpace
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterModFour

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourBoundaryBasis
open Complex FourBoundaryBasisCore

/-- The genuine four-row masses are strictly positive. -/
theorem mass_positive (r : Fin 3) : 0<mass r := by fin_cases r <;> norm_num [mass]

/-- All three original rows satisfy the full boundary laws with principal scalar character. -/
theorem mem (χ : DirichletCharacter ℂ 4) (r : Fin 3) :
    row r∈BoundaryRowSpace.space χ 1 := by
  refine ⟨?_,?_,?_⟩
  · intro c d b
    rw [row_indicator,row_indicator,support_unipotent]
  · intro u c d
    rw [row_indicator,row_indicator,support_diagonal,inv_pow,CharacterModFour.square_eq_one,
      inv_one,MulChar.one_apply_coe,mul_one]
  · intro a c d
    rw [row_indicator,row_indicator,support_scalar]
    by_cases hu : IsUnit a
    · rw [MulChar.one_apply hu]
      simp only [hu,decide_true,Bool.true_and,one_mul]
    · rw [MulChar.map_nonunit _ hu]
      simp only [hu,decide_false,Bool.false_and,Bool.false_eq_true,ite_false,zero_mul]

/-- The actual four-row support is primitive. -/
theorem primitive (r : Fin 3) (c d : ZMod 4) (hr : row r (c,d)≠0) :
    Nonempty (FiniteTopRows.Row c d) := by
  apply support_primitive r c d
  by_contra hs
  simp only [row_indicator,hs,ite_false,ne_eq,not_true_eq_false] at hr

/-- The three counting norms are exactly 2,8,2. -/
theorem squared (r : Fin 3) : BoundaryFiniteNorm.squared (row r)=mass r := by
  fin_cases r
  · exact BoundaryFourTensorNorm.four_squared.1
  · exact BoundaryFourTensorNorm.four_squared.2.1
  · exact BoundaryFourTensorNorm.four_squared.2.2

/-- Distinct four rows have disjoint supports, without collapsing the middle row. -/
theorem cross (r s : Fin 3) (h : r≠s) :
    FiniteRowScalarGram.value (fun c d=>row r (c,d)) (fun c d=>row s (c,d))=0 := by
  apply FiniteRowScalarGram.support_separated
  intro c d
  have H : ∀ (r s : Fin 3) (c d : ZMod 4),r≠s→support r c d=false ∨ support s c d=false := by decide +kernel
  rcases H r s c d h with hr|hs
  · left;rw [row_indicator,hr];rfl
  · right;rw [row_indicator,hs];rfl

/-- Exact finite diagonal Gram of the actual three-row family. -/
theorem gram (r s : Fin 3) :
    FiniteRowScalarGram.value (fun c d=>row r (c,d)) (fun c d=>row s (c,d))=
      if r=s then (mass r:ℂ) else 0 := by
  by_cases h : r=s
  · subst s
    rw [ite_eq_left rfl,BoundaryFiniteNorm.gram_self,squared]
  · rw [ite_eq_right h,cross r s h]

end DirichletWeylBound.FourBoundaryBasis
