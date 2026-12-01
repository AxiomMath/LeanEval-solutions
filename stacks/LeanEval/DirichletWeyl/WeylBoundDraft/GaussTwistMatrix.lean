module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeMatrix

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussTwistMatrix
open Matrix UpperHalfPlane KloostermanCosets
variable (q : ℕ) [NeZero q]

/-- The actual level-q Bruhat representative gives the exact twist Fricke substitution. -/
theorem representative_point (d : (ZMod q)ˣ) (z : UpperHalfPlane) :
    representativeSL d • ((-(lowerRight d : ℝ)/(q:ℝ)) +ᵥ z) =
      ((upperLeft d : ℝ)/(q:ℝ)) +ᵥ (FrickeMatrix.W (q*q) • z) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast (NeZero.ne q)
  have hz : (z:ℂ)≠0 := UpperHalfPlane.ne_zero z
  have hd := congrArg (fun n : ℤ => (n:ℂ)) (representative_det d)
  push_cast at hd
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,coe_vadd,coe_vadd,FrickeMatrix.coe_smul]
  simp only [representativeSL,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  simp only [algebraMap_int_eq,Int.coe_castRingHom]
  push_cast
  have hden : (q:ℂ)*(-(lowerRight d:ℂ)/(q:ℂ) + (z:ℂ))+(lowerRight d:ℂ)=(q:ℂ)*z := by
    field_simp
    ring
  rw [hden]
  field_simp
  linear_combination -hd

end DirichletWeylBound.GaussTwistMatrix
