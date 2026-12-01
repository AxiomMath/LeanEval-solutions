module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTopRows
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteTopRowAction
open Matrix Matrix.SpecialLinearGroup FiniteTopRows
open scoped MatrixGroups
variable {R : Type*} [CommRing R]

/-- Literal right multiplication of an ordered row by a determinant-one matrix. -/
def rowMul (g : SL(2,R)) (v : R×R) : R×R :=
  (v.1*g 0 0+v.2*g 1 0,v.1*g 0 1+v.2*g 1 1)

lemma mul_entry (g h : SL(2,R)) (i j : Fin 2) :
    (g*h) i j=g i 0*h 0 j+g i 1*h 1 j := by
  change (g.val*h.val) i j=_
  rw [Matrix.mul_apply,Fin.sum_univ_two]

lemma rowMul_one (v : R×R) : rowMul 1 v=v := by
  apply Prod.ext <;> simp [rowMul]

lemma rowMul_mul (g h : SL(2,R)) (v : R×R) : rowMul h (rowMul g v)=rowMul (g*h) v := by
  apply Prod.ext <;> simp [rowMul,mul_entry] <;> ring

lemma determinant (g : SL(2,R)) (u v : R×R) :
    (rowMul g u).1*(rowMul g v).2-(rowMul g u).2*(rowMul g v).1=u.1*v.2-u.2*v.1 := by
  have h : g 0 0*g 1 1-g 0 1*g 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.property
  dsimp [rowMul]
  linear_combination (u.1*v.2-u.2*v.1)*h

/-- Exact bijection of determinant-one top-row fibers under right multiplication. -/
def equivalence (g : SL(2,R)) (c d : R) :
    Row c d ≃ Row (rowMul g (c,d)).1 (rowMul g (c,d)).2 where
  toFun p := ⟨rowMul g p.val,by rw [determinant];exact p.property⟩
  invFun p := ⟨rowMul g⁻¹ p.val,by
    have h := determinant g⁻¹ p.val (rowMul g (c,d))
    rw [rowMul_mul,mul_inv_cancel,rowMul_one] at h
    exact h.trans p.property⟩
  left_inv p := Subtype.ext (by
    change rowMul g⁻¹ (rowMul g p.val)=p.val
    rw [rowMul_mul,mul_inv_cancel,rowMul_one])
  right_inv p := Subtype.ext (by
    change rowMul g (rowMul g⁻¹ p.val)=p.val
    rw [rowMul_mul,inv_mul_cancel,rowMul_one])

lemma matrix_rowMul (g : SL(2,R)) (u v : R×R) :
    (!![(rowMul g u).1,(rowMul g u).2;(rowMul g v).1,(rowMul g v).2]:Matrix (Fin 2) (Fin 2) R)=
      !![u.1,u.2;v.1,v.2]*g.val := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rowMul,Matrix.mul_apply,Fin.sum_univ_two]

/-- Summing the actual whole top-row fiber commutes with modular right translation. -/
lemma sum_right [Fintype R] [DecidableEq R] {E : Type*} [AddCommMonoid E]
    (W : Matrix (Fin 2) (Fin 2) R→E)
    (g : SL(2,R)) (c d : R) :
    (∑ p : Row (rowMul g (c,d)).1 (rowMul g (c,d)).2,
      W !![p.val.1,p.val.2;(rowMul g (c,d)).1,(rowMul g (c,d)).2])=
      ∑ p : Row c d,W (!![p.val.1,p.val.2;c,d]*g.val) := by
  rw [←Equiv.sum_comp (equivalence g c d)]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg W (matrix_rowMul g p.val (c,d))

end DirichletWeylBound.FiniteTopRowAction
