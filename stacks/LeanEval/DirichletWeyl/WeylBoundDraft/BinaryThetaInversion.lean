module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPeriodicTheta
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaInversion
open Complex UpperHalfPlane BinaryGaussianCoordinates BinaryGaussianFourier
open BinaryPeriodicTheta MultidimensionalPoisson

variable (q : ℕ) [NeZero q]

lemma residue_cast (n : Fin 2→ℤ) (i : Fin 2) :
    ((residues 2 q n i).val:ZMod q)=(n i:ZMod q) := by
  have h := congrArg (fun v : Fin 2→ℤ=>(v i:ZMod q)) ((residueEquiv 2 q).symm_apply_apply n)
  change (((residueEquiv 2 q n).2 i*(q:ℤ)+((residues 2 q n i).val:ℤ):ℤ):ZMod q)=(n i:ZMod q) at h
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,zero_add] using h

/-- The finite positive symplectic transform, with the original two residue coordinates. -/
def transform (A : (Fin 2→Fin q)→ℂ) (b : Fin 2→Fin q) : ℂ :=
  ∑ a : Fin 2→Fin q,A a*ZMod.stdAddChar
    ((b 0).val*(a 1).val-(b 1).val*(a 0).val : ZMod q)

/-- Exact integer change of coordinates inverse to the Gaussian frequency rotation. -/
def rotateInt : (Fin 2→ℤ)≃(Fin 2→ℤ) where
  toFun n := ![-n 1,n 0]
  invFun n := ![n 1,-n 0]
  left_inv n := by funext i;fin_cases i <;> simp
  right_inv n := by funext i;fin_cases i <;> simp

omit [NeZero q] in
lemma rotate_lattice (n : Fin 2→ℤ) :
    rotate (latticePoint 2 1 (rotateInt n))=latticePoint 2 1 n := by
  ext i
  fin_cases i <;> simp [rotate,latticePoint,rotateInt]

lemma phase_character (m : Fin 2→ℤ) (a : Fin 2→Fin q) :
    Complex.exp (2*Real.pi*Complex.I*((∑ i,(m i:ℝ)*((a i).val:ℝ))/(q:ℝ)))=
      ZMod.stdAddChar ((m 0:ZMod q)*((a 0).val:ZMod q)+(m 1:ZMod q)*((a 1).val:ZMod q)) := by
  have h := ZMod.stdAddChar_coe (N:=q) (m 0*((a 0).val:ℤ)+m 1*((a 1).val:ℤ))
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
  rw [h]
  congr 1
  simp only [Fin.sum_univ_two]
  push_cast
  ring

lemma dualWeight_rotate (A : (Fin 2→Fin q)→ℂ) (n : Fin 2→ℤ) :
    dualWeight q A (rotateInt n)=transform q A (residues 2 q n) := by
  unfold dualWeight transform
  apply Finset.sum_congr rfl
  intro a _
  rw [phase_character]
  congr 2
  simp only [rotateInt,Equiv.coe_fn_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,Int.cast_neg,residue_cast]
  ring

/-- Genuine two-dimensional periodic theta inversion, with every normalization fixed. -/
lemma theta_inversion (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    theta q A z t=((q:ℂ)^2*(t:ℂ))⁻¹*
      theta q (transform q A) z (1/((q:ℝ)^2*t)) := by
  rw [theta_poisson q A z ht]
  congr 1
  rw [←rotateInt.tsum_eq]
  unfold theta
  apply tsum_congr
  intro n
  rw [rotate_lattice,dualWeight_rotate]
  rw [mul_comm]
  congr 1
  congr 1
  rw [one_div,div_eq_mul_inv]

end DirichletWeylBound.BinaryThetaInversion
