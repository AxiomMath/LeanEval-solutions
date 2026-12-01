module
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Tactic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussTwistLevelMatrix
open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
variable (q : ℕ) (g : SL(2,ℤ)) (k : ℤ) (hC : g 1 0=(q:ℤ)^2*k)

include hC

lemma determinant : g 0 0*g 1 1-g 0 1*((q:ℤ)^2*k)=1 := by
  simpa only [Matrix.det_fin_two,hC] using g.property

/-- The integral correction in N(a/q) g = correction N(a*d²/q). -/
def correction (a : ℤ) : SL(2,ℤ) :=
  ⟨!![g 0 0+a*q*k,g 0 1-a*g 1 1*g 0 1*q*k-a^2*(g 1 1)^2*k;
       (q:ℤ)^2*k,g 1 1-a*(g 1 1)^2*q*k],by
    rw [Matrix.det_fin_two_of]
    have hd := determinant q g k hC
    linear_combination (1-a*g 1 1*q*k)*hd⟩

lemma correction_mem (a : ℤ) : correction q g k hC a∈Gamma0 q := by
  apply Gamma0_mem.mpr
  change (((q:ℤ)^2*k:ℤ):ZMod q)=0
  simp

lemma correction_lower_right (a : ℤ) :
    ((correction q g k hC a) 1 1:ZMod q)=(g 1 1:ZMod q) := by
  change ((g 1 1-a*(g 1 1)^2*q*k:ℤ):ZMod q)=_
  push_cast
  simp

/-- Exact rational-translation geometry at any positive modulus. -/
lemma point [NeZero q] (a : ℤ) (z : ℍ) :
    correction q g k hC a • (((a*(g 1 1)^2:ℤ):ℝ)/(q:ℝ)+ᵥz)=
      ((a:ℝ)/(q:ℝ))+ᵥ(g•z) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hd := congrArg (fun n : ℤ => (n:ℂ)) (determinant q g k hC)
  push_cast at hd
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply,coe_vadd,coe_vadd,coe_specialLinearGroup_apply]
  simp only [correction,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,algebraMap_int_eq,Int.coe_castRingHom,hC]
  push_cast
  have he : (q:ℂ)^2*k*((a:ℂ)*(g 1 1:ℂ)^2/(q:ℂ)+(z:ℂ))+
      ((g 1 1:ℂ)-a*(g 1 1:ℂ)^2*q*k)=(q:ℂ)^2*k*z+(g 1 1:ℂ) := by field_simp;ring
  rw [he]
  have hz : (q:ℂ)^2*k*(z:ℂ)+(g 1 1:ℂ)≠0 := by
    have h := UpperHalfPlane.denom_ne_zero (mapGL ℝ g) z
    change (((g 1 0:ℝ):ℂ)*(z:ℂ)+((g 1 1:ℝ):ℂ))≠0 at h
    push_cast at h
    simpa only [hC,Int.cast_mul,Int.cast_pow,Int.cast_natCast] using h
  field_simp
  linear_combination (a:ℂ)*(g 1 1:ℂ)*hd

end DirichletWeylBound.GaussTwistLevelMatrix
