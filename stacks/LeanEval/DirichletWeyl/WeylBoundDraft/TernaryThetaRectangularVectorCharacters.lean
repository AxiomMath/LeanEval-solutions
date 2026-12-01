module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorPhase
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorCharacters
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularVectorPhase TernaryThetaCosetTranslation

lemma e_int_div (M : ℕ) [NeZero M] (n : ℤ) :
    e ((n:ℝ)/(M:ℝ))=ZMod.stdAddChar (n:ZMod M) := by
  rw [ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

lemma sPhase_character (A N : ℕ) [NeZero A] [NeZero N] (r s : Residues A N) :
    sPhase A N r s=ZMod.stdAddChar (r.1*s.1)*
      ZMod.stdAddChar (r.2.1*s.2.2)*ZMod.stdAddChar (r.2.2*s.2.1) := by
  rw [sPhase_formula,add_div,e_add,e_add]
  have hc (M : ℕ) [NeZero M] (a b : ℤ) :
      e ((a:ℝ)*(b:ℝ)/(M:ℝ))=ZMod.stdAddChar ((a:ZMod M)*(b:ZMod M)) := by
    simpa only [Int.cast_mul] using e_int_div M (a*b)
  have h18 := hc (2*A^2) (representative A N r 0) (representative A N s 0)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h18
  rw [h18,hc N,hc N]
  simp only [representative,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,ZMod.intCast_cast,ZMod.cast_id]
  ring

lemma sum_character (M : ℕ) [NeZero M] (t : ZMod M) :
    (∑ a : ZMod M,ZMod.stdAddChar (t*a))=if t=0 then (M:ℂ) else 0 := by
  classical
  by_cases ht : t=0
  · simp [ht]
  · simp only [ite_eq_right ht]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M ht)

lemma star_character (M : ℕ) [NeZero M] (a : ZMod M) :
    star (ZMod.stdAddChar a)=ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle a)).symm

lemma sPhase_mul_star (A N : ℕ) [NeZero A] [NeZero N] (r s t : Residues A N) :
    sPhase A N r s*star (sPhase A N r t)=sPhase A N r (s-t) := by
  simp only [sPhase_character,star_mul,star_character,Prod.fst_sub,Prod.snd_sub]
  rw [mul_sub,mul_sub,mul_sub]
  rw [AddChar.map_sub_eq_div,AddChar.map_sub_eq_div,AddChar.map_sub_eq_div]
  simp only [AddChar.map_neg_eq_inv,div_eq_mul_inv]
  ring

lemma sPhase_sum (A N : ℕ) [NeZero A] [NeZero N] (s : Residues A N) :
    (∑ r : Residues A N,sPhase A N r s)=if s=0 then 2*(A:ℂ)^2*(N:ℂ)^2 else 0 := by
  classical
  simp only [sPhase_character,Fintype.sum_prod_type]
  simp_rw [mul_comm ( _ : ZMod (2*A^2)) s.1,mul_comm (_ : ZMod N) s.2.2,
    mul_comm (_ : ZMod N) s.2.1]
  simp only [←Finset.mul_sum,←Finset.sum_mul,sum_character]
  rcases s with ⟨a,b,c⟩
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0 <;>
    simp [ha,hb,hc,pow_two,mul_assoc]

lemma sPhase_orthogonality (A N : ℕ) [NeZero A] [NeZero N] (s t : Residues A N) :
    (∑ r : Residues A N,sPhase A N r s*star (sPhase A N r t))=
      if s=t then 2*(A:ℂ)^2*(N:ℂ)^2 else 0 := by
  simp_rw [sPhase_mul_star,sPhase_sum,sub_eq_zero]

end DirichletWeylBound.TernaryThetaRectangularVectorCharacters
