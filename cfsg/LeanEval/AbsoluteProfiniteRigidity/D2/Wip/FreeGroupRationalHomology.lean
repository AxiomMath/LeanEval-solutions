module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Tactic

@[expose] public section

/-! Rational homology of a free group and the Laurent action of an automorphism. -/

namespace Submission.FreeGroupRationalHomology

noncomputable section

variable (N : Type*) [Group N] [IsFreeGroup N]

abbrev Homology := IsFreeGroup.Generators N →₀ ℚ

/-- The universal rational exponent vector of a free group. -/
def exponent : N →* Multiplicative (Homology N) :=
  IsFreeGroup.lift fun i => Multiplicative.ofAdd (Finsupp.single i 1)

@[simp] theorem exponent_of (i : IsFreeGroup.Generators N) :
    (exponent N (IsFreeGroup.of i)).toAdd = Finsupp.single i 1 := by
  simp [exponent, IsFreeGroup.lift_of]

/-- Linearization on the rational free abelianization. -/
def linearize (f : N →* N) : Homology N →ₗ[ℚ] Homology N :=
  Finsupp.linearCombination ℚ fun i => (exponent N (f (IsFreeGroup.of i))).toAdd

@[simp] theorem linearize_single (f : N →* N) (i : IsFreeGroup.Generators N) (a : ℚ) :
    linearize N f (Finsupp.single i a) = a • (exponent N (f (IsFreeGroup.of i))).toAdd :=
  Finsupp.linearCombination_single _ _ _

@[simp] theorem linearize_exponent (f : N →* N) (x : N) :
    linearize N f (exponent N x).toAdd = (exponent N (f x)).toAdd := by
  have h : (AddMonoidHom.toMultiplicative (linearize N f).toAddMonoidHom).comp
      (exponent N) = (exponent N).comp f := by
    apply IsFreeGroup.ext_hom
    intro i
    apply Multiplicative.toAdd.injective
    change linearize N f (exponent N (IsFreeGroup.of i)).toAdd =
      (exponent N (f (IsFreeGroup.of i))).toAdd
    simp
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

@[simp] theorem linearize_id : linearize N (MonoidHom.id N) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i a
  simp

@[simp] theorem linearize_comp (f g : N →* N) :
    linearize N (f.comp g) = (linearize N f).comp (linearize N g) := by
  apply Finsupp.lhom_ext
  intro i a
  simp

variable {N}

/-- The integral-power action linearized on rational homology. -/
def linearAction (φ : Multiplicative ℤ →* MulAut N) :
    Multiplicative ℤ →* Module.End ℚ (Homology N) where
  toFun z := linearize N (φ z).toMonoidHom
  map_one' := by
    rw [φ.map_one]
    change linearize N (MonoidHom.id N) = LinearMap.id
    exact linearize_id N
  map_mul' a b := by
    rw [φ.map_mul]
    change linearize N ((φ a).toMonoidHom.comp (φ b).toMonoidHom) =
      (linearize N (φ a).toMonoidHom).comp (linearize N (φ b).toMonoidHom)
    exact linearize_comp N _ _

/-- The group-ring action, identified with Laurent polynomials. -/
def laurentAction (φ : Multiplicative ℤ →* MulAut N) :
    LaurentPolynomial ℚ →ₐ[ℚ] Module.End ℚ (Homology N) :=
  AddMonoidAlgebra.lift ℚ _ ℤ (linearAction φ)

/-- Rational homology retaining the chosen action in its type. -/
def HomologyWithAction (_φ : Multiplicative ℤ →* MulAut N) := Homology N

instance (φ : Multiplicative ℤ →* MulAut N) : AddCommGroup (HomologyWithAction φ) :=
  inferInstanceAs (AddCommGroup (Homology N))

instance (φ : Multiplicative ℤ →* MulAut N) : Module ℚ (HomologyWithAction φ) :=
  inferInstanceAs (Module ℚ (Homology N))

def exponentWithAction (φ : Multiplicative ℤ →* MulAut N) :
    N →* Multiplicative (HomologyWithAction φ) := exponent N

@[simp] theorem exponentWithAction_of (φ : Multiplicative ℤ →* MulAut N)
    (i : IsFreeGroup.Generators N) :
    (exponentWithAction φ (IsFreeGroup.of i)).toAdd = Finsupp.single i 1 :=
  exponent_of N i

/-- The Laurent module associated with the specified cyclic action. -/
instance laurentModule (φ : Multiplicative ℤ →* MulAut N) :
    Module (LaurentPolynomial ℚ) (HomologyWithAction φ) :=
  Module.compHom (Homology N) (laurentAction φ).toRingHom

section Action

variable (φ : Multiplicative ℤ →* MulAut N)

instance laurentScalarTower : IsScalarTower ℚ (LaurentPolynomial ℚ) (HomologyWithAction φ) :=
  IsScalarTower.of_algebraMap_smul fun a x => by
    change laurentAction φ (algebraMap ℚ (LaurentPolynomial ℚ) a) x = a • x
    rw [AlgHom.commutes]
    rfl

@[simp] theorem T_smul (z : ℤ) (v : HomologyWithAction φ) :
    (LaurentPolynomial.T z : LaurentPolynomial ℚ) • v =
      linearize N (φ (Multiplicative.ofAdd z)).toMonoidHom v := by
  change laurentAction φ (LaurentPolynomial.T z) v = _
  simp only [laurentAction, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

@[simp] theorem T_smul_exponent (z : ℤ) (x : N) :
    (LaurentPolynomial.T z : LaurentPolynomial ℚ) • (exponentWithAction φ x).toAdd =
      (exponentWithAction φ (φ (Multiplicative.ofAdd z) x)).toAdd := by
  rw [T_smul φ]
  exact linearize_exponent N _ x

end Action

end

end Submission.FreeGroupRationalHomology
