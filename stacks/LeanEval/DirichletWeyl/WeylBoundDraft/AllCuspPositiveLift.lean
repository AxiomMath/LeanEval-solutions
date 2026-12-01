module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDoubleCosetKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPositiveLift
open Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspNormalizedMatrix HyperbolicQuotient KloostermanCosets
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integralLower_nonzero (i j : SingularCusp χ) (d : Classes χ i j) :
    integralMatrix χ i j (lift χ i j d) 1 0 ≠ 0 := by
  intro h
  apply lowerLeft_nonzero χ i j d
  change matrix χ i j (lift χ i j d) 1 0=0
  rw [lowerLeft_width,h,Int.cast_zero,mul_zero]

lemma integralMatrix_central (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    integralMatrix χ i j (minusIdentity q*b)=-(integralMatrix χ i j b) := by
  simp [integralMatrix,minusIdentity]

/-- A true lift selected so its integral conjugate lies in the positive c-cell. -/
def positiveLift (i j : SingularCusp χ) (d : Classes χ i j) : CongruenceSubgroup.Gamma0 q :=
  if 0 < integralMatrix χ i j (lift χ i j d) 1 0 then lift χ i j d
  else minusIdentity q*lift χ i j d

lemma positiveLift_projection (i j : SingularCusp χ) (d : Classes χ i j) :
    gamma0Projection q (positiveLift χ i j d)=(representative χ i j d).val := by
  unfold positiveLift
  split_ifs
  · exact lift_projection χ i j d
  · rw [map_mul,(gamma0Projection_eq_one_iff (minusIdentity q)).mpr (Or.inr rfl),one_mul,lift_projection]

lemma positiveLift_lower_pos (i j : SingularCusp χ) (d : Classes χ i j) :
    0 < integralMatrix χ i j (positiveLift χ i j d) 1 0 := by
  unfold positiveLift
  split_ifs with h
  · exact h
  · rw [integralMatrix_central]
    change 0 < -(integralMatrix χ i j (lift χ i j d) 1 0)
    have hn := integralLower_nonzero χ i j d
    omega

/-- The positive integer c parameter before applying the exact cusp-width factors. -/
def modulus (i j : SingularCusp χ) (d : Classes χ i j) : ℕ+ :=
  ⟨(integralMatrix χ i j (positiveLift χ i j d) 1 0).toNat,
    by have h := positiveLift_lower_pos χ i j d; omega⟩

lemma modulus_cast (i j : SingularCusp χ) (d : Classes χ i j) :
    (modulus χ i j d : ℤ)=integralMatrix χ i j (positiveLift χ i j d) 1 0 :=
  Int.toNat_of_nonneg (positiveLift_lower_pos χ i j d).le

lemma modulus_abs (i j : SingularCusp χ) (d : Classes χ i j) :
    (modulus χ i j d : ℤ)=|integralMatrix χ i j (lift χ i j d) 1 0| := by
  rw [modulus_cast]
  unfold positiveLift
  split_ifs with h
  · exact (abs_of_pos h).symm
  · rw [integralMatrix_central]
    change -(integralMatrix χ i j (lift χ i j d) 1 0)=|integralMatrix χ i j (lift χ i j d) 1 0|
    exact (abs_of_nonpos (le_of_not_gt h)).symm

/-- Exact absolute normalized c, including both cusp-width square roots. -/
lemma lowerLeft_abs (i j : SingularCusp χ) (d : Classes χ i j) :
    |lowerLeft χ i j d| =
      Real.sqrt (CuspWidthArithmetic.width q (RationalCuspAtlas.matrix j.val) : ℝ) *
      Real.sqrt (CuspWidthArithmetic.width q (RationalCuspAtlas.matrix i.val) : ℝ) *
      (modulus χ i j d : ℝ) := by
  rw [lowerLeft,lowerLeft_width,abs_mul,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  exact_mod_cast (modulus_abs χ i j d).symm

/-- Literal integral positive-c matrix associated to the genuine off double coset. -/
def cell (i j : SingularCusp χ) (d : Classes χ i j) : Cell (modulus χ i j d) :=
  ⟨integralMatrix χ i j (positiveLift χ i j d),(modulus_cast χ i j d).symm⟩

end DirichletWeylBound.AllCuspPositiveLift
