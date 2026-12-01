module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveMatrices

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPrimitiveAction
open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open BinaryLatticeGCD BinaryPrimitiveMatrices
open scoped MatrixGroups

lemma mul_entry (g h : SL(2,ℤ)) (i j : Fin 2) :
    (g*h) i j=g i 0*h 0 j+g i 1*h 1 j := by
  change (g.val*h.val) i j=_
  rw [Matrix.mul_apply,Fin.sum_univ_two]

lemma representative_mul_bottom (g : SL(2,ℤ)) (n : BinaryLatticeGCD.Primitive) (j : Fin 2) :
    (representative n*g) 1 j=n.val 1*g 0 j+n.val 0*g 1 j := by
  rw [mul_entry]
  rfl

/-- The literal right action on primitive integer bottom rows, in the fixed (d,c) order. -/
def act (g : SL(2,ℤ)) (n : BinaryLatticeGCD.Primitive) : BinaryLatticeGCD.Primitive :=
  ⟨![n.val 0*g 1 1+n.val 1*g 0 1,n.val 0*g 1 0+n.val 1*g 0 0],by
    have h := Int.isCoprime_iff_gcd_eq_one.mp ((representative n*g).isCoprime_row 1).symm
    rw [representative_mul_bottom,representative_mul_bottom] at h
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,add_comm] using h⟩

lemma act_one (n : BinaryLatticeGCD.Primitive) : act 1 n=n := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [act]

lemma act_mul (g h : SL(2,ℤ)) (n : BinaryLatticeGCD.Primitive) : act h (act g n)=act (g*h) n := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [act,mul_entry] <;> ring

/-- Actual integer reindexing of the full primitive lattice, preserving every vector. -/
def equivalence (g : SL(2,ℤ)) : BinaryLatticeGCD.Primitive ≃ BinaryLatticeGCD.Primitive where
  toFun := act g
  invFun := act g⁻¹
  left_inv n := by rw [act_mul,mul_inv_cancel,act_one]
  right_inv n := by rw [act_mul,inv_mul_cancel,act_one]

/-- The Bezout completion has exactly the same transformed height as the original row. -/
lemma height_act (g : SL(2,ℤ)) (n : BinaryLatticeGCD.Primitive) (z : ℍ) :
    (representative (act g n) • z).im=(representative n • (g • z)).im := by
  rw [←mul_smul,PoincareSeries.im_smul,PoincareSeries.im_smul]
  congr 2
  unfold PoincareSeries.denominator
  rw [representative_mul_bottom,representative_mul_bottom]
  change ((n.val 0*g 1 0+n.val 1*g 0 0:ℤ):ℂ)*z+((n.val 0*g 1 1+n.val 1*g 0 1:ℤ):ℂ)=_
  push_cast
  ring

/-- Genuine covariance of the weighted primitive-height series under every integral modular map. -/
lemma series_covariance (K : BinaryLatticeGCD.Primitive→ℂ) (g : SL(2,ℤ)) (z : ℍ) (s : ℂ) :
    (∑' n : BinaryLatticeGCD.Primitive,K n*((representative n • (g • z)).im:ℂ)^s)=
      ∑' n : BinaryLatticeGCD.Primitive,K (act g⁻¹ n)*((representative n • z).im:ℂ)^s := by
  conv_rhs => rw [←(equivalence g).tsum_eq]
  apply tsum_congr
  intro n
  change K n*((representative n • (g • z)).im:ℂ)^s=
    K (act g⁻¹ (act g n))*((representative (act g n) • z).im:ℂ)^s
  rw [act_mul,mul_inv_cancel,act_one,height_act]

end DirichletWeylBound.BinaryPrimitiveAction
