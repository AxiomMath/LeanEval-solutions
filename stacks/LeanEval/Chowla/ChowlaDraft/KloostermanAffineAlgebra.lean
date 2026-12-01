module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ArtinSchreierAffineAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Actual unit-coordinate Artin–Schreier algebra and its rational evaluation maps. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
noncomputable section
variable (k : Type*) [Field k]

/-- The coordinate ring of the punctured affine line. -/
abbrev UnitAffineBase := Localization.Away (X : k[X])

/-- Its x-coordinate. -/
def unitAffineX : UnitAffineBase k := algebraMap k[X] (UnitAffineBase k) X

/-- Its inverse x-coordinate. -/
def unitAffineInvX : UnitAffineBase k := IsLocalization.Away.invSelf (X : k[X])

/-- The actual right-hand side of the Kloosterman affine equation. -/
def unitAffineRHS (a b c : k) : UnitAffineBase k :=
  algebraMap k (UnitAffineBase k) a * unitAffineX k +
  algebraMap k (UnitAffineBase k) b * unitAffineInvX k +
  algebraMap k (UnitAffineBase k) c

/-- Evaluation on the punctured line is defined at every nonzero coordinate. -/
def unitAffineEval (x : k) (hx : x≠0) : UnitAffineBase k →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom (X : k[X]) (f := Polynomial.aeval x)
    (by simpa using (isUnit_iff_ne_zero.mpr hx))

/-- The punctured-line coordinate ring is nontrivial. -/
instance unitAffineBaseNontrivial : Nontrivial (UnitAffineBase k) :=
  (unitAffineEval k 1 one_ne_zero).toRingHom.domain_nontrivial

/-- The punctured-line coordinate ring has characteristic `p` when the base field does. -/
instance unitAffineBaseCharP (p : ℕ) [CharP k p] : CharP (UnitAffineBase k) p :=
  charP_of_injective_algebraMap (algebraMap k (UnitAffineBase k)).injective p

/-- Evaluation of the coordinate `x` at a nonzero point. -/
@[simp] theorem unitAffineEval_X (x : k) (hx : x≠0) :
    unitAffineEval k x hx (unitAffineX k)=x := by
  simp [unitAffineEval,unitAffineX,IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]

/-- Evaluation of the inverse coordinate `1/x` at a nonzero point. -/
@[simp] theorem unitAffineEval_invX (x : k) (hx : x≠0) :
    unitAffineEval k x hx (unitAffineInvX k)=x⁻¹ := by
  have h := congrArg (unitAffineEval k x hx)
    (IsLocalization.Away.mul_invSelf (S := UnitAffineBase k) (X : k[X]))
  change unitAffineEval k x hx (unitAffineX k * unitAffineInvX k) = _ at h
  rw [map_mul,map_one,unitAffineEval_X] at h
  apply mul_left_cancel₀ hx
  rw [h,mul_inv_cancel₀ hx]

/-- Evaluation of the Kloosterman right-hand side `ax + b/x + c` at a nonzero point. -/
@[simp] theorem unitAffineEval_RHS (a b c x : k) (hx : x≠0) :
    unitAffineEval k x hx (unitAffineRHS k a b c)=a*x+b/x+c := by
  simp [unitAffineRHS,div_eq_mul_inv]

/-- The genuine monic affine coordinate quotient. -/
abbrev KloostermanAffineAlgebra (p : ℕ) (a b c : k) :=
  AffineASAlgebra (UnitAffineBase k) p (unitAffineRHS k a b c)

/-- An actual affine solution induces its coordinate evaluation homomorphism. -/
def kloostermanAffineEval (p : ℕ) (a b c x y : k) (hx : x≠0)
    (hxy : y^p-y=a*x+b/x+c) : KloostermanAffineAlgebra k p a b c →ₐ[k] k :=
  AdjoinRoot.liftAlgHom _ (unitAffineEval k x hx) y (by
    simpa [affineASPolynomial,sub_eq_zero] using hxy)

/-- Every affine evaluation map is onto the ground field. -/
theorem kloostermanAffineEval_surjective (p : ℕ) (a b c x y : k) (hx : x≠0)
    (hxy : y^p-y=a*x+b/x+c) : Function.Surjective (kloostermanAffineEval k p a b c x y hx hxy) := by
  intro z
  exact ⟨algebraMap k _ z,by simp⟩

/-- The x-coordinate inside the actual affine quotient. -/
def kloostermanAffineX (p : ℕ) (a b c : k) : KloostermanAffineAlgebra k p a b c :=
  algebraMap (UnitAffineBase k) _ (unitAffineX k)

/-- The y-coordinate inside the actual affine quotient. -/
def kloostermanAffineY (p : ℕ) (a b c : k) : KloostermanAffineAlgebra k p a b c :=
  AdjoinRoot.root _

/-- Evaluation of the affine coordinate `x` at an affine solution. -/
@[simp] theorem kloostermanAffineEval_X (p : ℕ) (a b c x y : k) (hx : x≠0)
    (hxy : y^p-y=a*x+b/x+c) :
    kloostermanAffineEval k p a b c x y hx hxy (kloostermanAffineX k p a b c)=x := by
  change AdjoinRoot.liftAlgHom _ _ _ _ (AdjoinRoot.of _ (unitAffineX k))=x
  rw [AdjoinRoot.liftAlgHom_of,unitAffineEval_X]

/-- Evaluation of the affine coordinate `y` at an affine solution. -/
@[simp] theorem kloostermanAffineEval_Y (p : ℕ) (a b c x y : k) (hx : x≠0)
    (hxy : y^p-y=a*x+b/x+c) :
    kloostermanAffineEval k p a b c x y hx hxy (kloostermanAffineY k p a b c)=y :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The actual unit affine solution type. -/
abbrev KloostermanAffinePoint (p : ℕ) (a b c : k) :=
  {xy : k × k // xy.1≠0 ∧ xy.2^p-xy.2=a*xy.1+b/xy.1+c}

/-- The rational evaluation ideal attached to a genuine affine point. -/
def kloostermanAffinePointIdeal (p : ℕ) (a b c : k) (z : KloostermanAffinePoint k p a b c) :
    Ideal (KloostermanAffineAlgebra k p a b c) :=
  RingHom.ker (kloostermanAffineEval k p a b c z.val.1 z.val.2 z.property.1 z.property.2)

/-- These evaluation ideals are actual maximal ideals. -/
theorem kloostermanAffinePointIdeal_isMaximal (p : ℕ) (a b c : k)
    (z : KloostermanAffinePoint k p a b c) :
    (kloostermanAffinePointIdeal k p a b c z).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _
    (kloostermanAffineEval_surjective k p a b c z.val.1 z.val.2 z.property.1 z.property.2)

/-- The actual residue quotient at an affine evaluation ideal is the ground field. -/
def kloostermanAffinePointQuotient (p : ℕ) (a b c : k) (z : KloostermanAffinePoint k p a b c) :
    (KloostermanAffineAlgebra k p a b c ⧸ kloostermanAffinePointIdeal k p a b c z) ≃ₐ[k] k :=
  Ideal.quotientKerAlgEquivOfSurjective
    (kloostermanAffineEval_surjective k p a b c z.val.1 z.val.2 z.property.1 z.property.2)

/-- Ground-field-valued algebra homomorphisms are determined by their kernels. -/
theorem algHom_eq_of_ker_eq {A : Type*} [CommRing A] [Algebra k A] (f g : A →ₐ[k] k)
    (h : RingHom.ker f=RingHom.ker g) : f=g := by
  ext a
  have hm : a-algebraMap k A (f a) ∈ RingHom.ker f := by
    change f (a-algebraMap k A (f a))=0
    simp
  rw [h] at hm
  change g (a-algebraMap k A (f a))=0 at hm
  have hh : g a-f a=0 := by simpa using hm
  exact (sub_eq_zero.mp hh).symm

/-- Distinct genuine affine points have distinct actual evaluation maximal ideals. -/
theorem kloostermanAffinePointIdeal_injective (p : ℕ) (a b c : k) :
    Function.Injective (kloostermanAffinePointIdeal k p a b c) := by
  intro z w h
  have he := algHom_eq_of_ker_eq k
    (kloostermanAffineEval k p a b c z.val.1 z.val.2 z.property.1 z.property.2)
    (kloostermanAffineEval k p a b c w.val.1 w.val.2 w.property.1 w.property.2) h
  apply Subtype.ext
  apply Prod.ext
  · simpa using congrArg (fun φ => φ (kloostermanAffineX k p a b c)) he
  · simpa using congrArg (fun φ => φ (kloostermanAffineY k p a b c)) he

/-- The actual affine quotient is finite free of rank p and standard étale over the unit line. -/
theorem kloostermanAffineAlgebra_finite_etale {p : ℕ} (hp : 1< p) [CharP k p] (a b c : k) :
    Module.Finite (UnitAffineBase k) (KloostermanAffineAlgebra k p a b c) ∧
    Module.Free (UnitAffineBase k) (KloostermanAffineAlgebra k p a b c) ∧
    Module.finrank (UnitAffineBase k) (KloostermanAffineAlgebra k p a b c)=p ∧
    Algebra.IsStandardEtale (UnitAffineBase k) (KloostermanAffineAlgebra k p a b c) := by
  exact ⟨(affineASAlgebra_finite_free _ hp _).1,(affineASAlgebra_finite_free _ hp _).2,
    affineASAlgebra_finrank _ hp _,affineASAlgebra_isStandardEtale _ hp _⟩

end
end ChowlaAndTwinPrimeOverFqT
