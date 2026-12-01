module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorPhase
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorCharacters
open TernaryThetaOddDiscriminant TernaryThetaOddCosetArithmetic
open TernaryThetaOddVectorPhase TernaryThetaCosetTranslation

lemma e_int_div (M : ℕ) [NeZero M] (n : ℤ) :
    e ((n:ℝ)/(M:ℝ))=ZMod.stdAddChar (n:ZMod M) := by
  rw [ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

lemma sPhase_character (N : ℕ) [NeZero N] (r s : Residues N) :
    sPhase N r s=ZMod.stdAddChar (r.1*s.1)*
      ZMod.stdAddChar (r.2.1*s.2.2)*ZMod.stdAddChar (r.2.2*s.2.1) := by
  rw [sPhase_formula,add_div,e_add,e_add]
  have hc (M : ℕ) [NeZero M] (a b : ℤ) :
      e ((a:ℝ)*(b:ℝ)/(M:ℝ))=ZMod.stdAddChar ((a:ZMod M)*(b:ZMod M)) := by
    simpa only [Int.cast_mul] using e_int_div M (a*b)
  have h18 := hc 18 (representative N r 0) (representative N s 0)
  norm_num only [Nat.cast_ofNat] at h18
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

lemma sPhase_mul_star (N : ℕ) [NeZero N] (r s t : Residues N) :
    sPhase N r s*star (sPhase N r t)=sPhase N r (s-t) := by
  simp only [sPhase_character,star_mul,star_character,Prod.fst_sub,Prod.snd_sub]
  rw [mul_sub,mul_sub,mul_sub]
  rw [AddChar.map_sub_eq_div,AddChar.map_sub_eq_div,AddChar.map_sub_eq_div]
  simp only [AddChar.map_neg_eq_inv,div_eq_mul_inv]
  ring

lemma sPhase_sum (N : ℕ) [NeZero N] (s : Residues N) :
    (∑ r : Residues N,sPhase N r s)=if s=0 then 18*(N:ℂ)^2 else 0 := by
  classical
  simp only [sPhase_character,Fintype.sum_prod_type]
  simp_rw [mul_comm ( _ : ZMod 18) s.1,mul_comm (_ : ZMod N) s.2.2,
    mul_comm (_ : ZMod N) s.2.1]
  simp only [←Finset.mul_sum,←Finset.sum_mul,sum_character]
  rcases s with ⟨a,b,c⟩
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0 <;>
    simp [ha,hb,hc,pow_two,mul_assoc]

lemma sPhase_orthogonality (N : ℕ) [NeZero N] (s t : Residues N) :
    (∑ r : Residues N,sPhase N r s*star (sPhase N r t))=
      if s=t then 18*(N:ℂ)^2 else 0 := by
  simp_rw [sPhase_mul_star,sPhase_sum,sub_eq_zero]

end DirichletWeylBound.TernaryThetaOddVectorCharacters
