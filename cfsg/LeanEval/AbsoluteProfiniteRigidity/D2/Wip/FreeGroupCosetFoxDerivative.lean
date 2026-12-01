module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-! Fox derivatives evaluated on a subgroup's base coset. Their restriction to
the subgroup is an additive character and therefore kills commutators. -/

namespace Submission.FreeGroupCosetFoxDerivative

open scoped commutatorElement

noncomputable section

open Classical

variable {X : Type*}
abbrev F (X : Type*) := FreeGroup X
def base (H : Subgroup (F X)) : F X ⧸ H := QuotientGroup.mk 1

abbrev Coeff (H : Subgroup (F X)) := Multiplicative ((F X ⧸ H) → ℤ)

/-- The left-translation action on integer-valued functions on left cosets. -/
def shift (H : Subgroup (F X)) : F X →* MulAut (Coeff H) where
  toFun g :=
    { toFun := fun f => Multiplicative.ofAdd (fun q => Multiplicative.toAdd f (g⁻¹ • q))
      invFun := fun f => Multiplicative.ofAdd (fun q => Multiplicative.toAdd f (g • q))
      left_inv := by intro f; ext q; simp
      right_inv := by intro f; ext q; simp
      map_mul' := by intro f k; rfl }
  map_one' := by ext f q; simp
  map_mul' := by intro g h; ext f q; simp [mul_smul]

/-- The universal crossed homomorphism attached to one free generator. -/
def foxLift (H : Subgroup (F X)) (j : X) :
    F X →* Coeff H ⋊[shift H] F X := by
  classical
  exact FreeGroup.lift fun i =>
    ⟨Multiplicative.ofAdd (fun q => if i = j ∧ q = base H then 1 else 0),
      FreeGroup.of i⟩

theorem foxLift_right (H : Subgroup (F X)) (j : X) (g : F X) :
    (foxLift H j g).right = g := by
  have h : SemidirectProduct.rightHom.comp (foxLift H j) = MonoidHom.id (F X) := by
    apply FreeGroup.ext_hom
    intro i
    simp [foxLift, SemidirectProduct.rightHom]
  exact DFunLike.congr_fun h g

def derivative (H : Subgroup (F X)) (j : X) (g : F X) (q : F X ⧸ H) : ℤ :=
  Multiplicative.toAdd (foxLift H j g).left q

@[simp] theorem derivative_one (H : Subgroup (F X)) (j : X) (q : F X ⧸ H) :
    derivative H j 1 q = 0 := by simp [derivative]

@[simp] theorem derivative_of (H : Subgroup (F X)) (j i : X) (q : F X ⧸ H) :
    derivative H j (FreeGroup.of i) q =
      if i = j ∧ q = base H then 1 else 0 := by
  simp [derivative, foxLift]

theorem derivative_mul (H : Subgroup (F X)) (j : X) (g h : F X) (q : F X ⧸ H) :
    derivative H j (g * h) q = derivative H j g q + derivative H j h (g⁻¹ • q) := by
  unfold derivative
  rw [(foxLift H j).map_mul]
  simp only [SemidirectProduct.mul_left, foxLift_right]
  rfl

theorem derivative_inv (H : Subgroup (F X)) (j : X) (g : F X) (q : F X ⧸ H) :
    derivative H j g⁻¹ q = -derivative H j g (g • q) := by
  unfold derivative
  rw [map_inv]
  simp only [SemidirectProduct.inv_left, foxLift_right]
  change -Multiplicative.toAdd ((foxLift H j) g).left ((g⁻¹)⁻¹ • q) = _
  rw [inv_inv]

/-- A subgroup element fixes the base left coset. -/
theorem smul_base_of_mem (H : Subgroup (F X)) {g : F X} (hg : g ∈ H) :
    g • base H = base H := by
  change (g • QuotientGroup.mk 1 : F X ⧸ H) = QuotientGroup.mk 1
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hg)

/-- Evaluation at the base coset turns the crossed homomorphism into a
homomorphism on the subgroup. -/
def subgroupDerivative (H : Subgroup (F X)) (j : X) : H →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (derivative H j g (base H))
  map_one' := by simp
  map_mul' := by
    intro g h
    change derivative H j ((g : F X) * (h : F X)) (base H) =
      derivative H j g (base H) + derivative H j h (base H)
    rw [derivative_mul, smul_base_of_mem H (H.inv_mem g.property)]

/-- Every subgroup commutator has zero derivative at the base coset. -/
theorem derivative_commutator_of_mem (H : Subgroup (F X)) (j : X)
    {x y : F X} (hx : x ∈ H) (hy : y ∈ H) :
    derivative H j ⁅x, y⁆ (base H) = 0 := by
  have h := map_commutatorElement (subgroupDerivative H j) (g₁ := (⟨x, hx⟩ : H)) (g₂ := ⟨y, hy⟩)
  simpa [subgroupDerivative, commutatorElement_def] using h

end

end Submission.FreeGroupCosetFoxDerivative
