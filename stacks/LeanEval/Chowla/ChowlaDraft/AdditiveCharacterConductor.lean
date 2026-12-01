module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.AdditiveCharacterProduct
public import LeanEval.Chowla.ChowlaDraft.PrimitiveAdditiveCharacter

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Algebraic conductors of additive characters: active finite-field factors and
scalar annihilators. No cancellation estimate is asserted. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped BigOperators Classical

noncomputable section

section Primitive
variable {R : Type*} [CommRing R]

/-- Primitivity detects exactly the zero scalar among trivial shifts. -/
theorem primitive_addChar_shift_eq_zero_iff {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (a : R) : ψ.mulShift a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    exact hψ ha (h.trans AddChar.one_eq_zero.symm)
  · intro h
    simp [h, AddChar.one_eq_zero]

/-- A primitive character on a finite ring parametrizes every additive character. -/
theorem primitive_addChar_mulShift_bijective [Fintype R] {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) : Function.Bijective ψ.mulShift := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive hψ, AddChar.card_eq.symm⟩

/-- The scalar associated to an arbitrary character is unique. -/
theorem existsUnique_primitive_addChar_scalar [Fintype R] {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) (χ : AddChar R ℂ) : ∃! a, ψ.mulShift a = χ := by
  obtain ⟨a, ha⟩ := (primitive_addChar_mulShift_bijective hψ).surjective χ
  exact ⟨a, ha, fun b hb => (AddChar.to_mulShift_inj_of_isPrimitive hψ)
    (hb.trans ha.symm)⟩

/-- A unit scalar preserves primitivity; on a finite ring the converse also holds. -/
theorem primitive_addChar_mulShift_iff [Finite R] {ψ : AddChar R ℂ}
    (hψ : ψ.IsPrimitive) (a : R) : (ψ.mulShift a).IsPrimitive ↔ IsUnit a := by
  constructor
  · intro h
    by_contra ha
    exact AddChar.not_isPrimitive_mulShift ψ ha h
  · intro ha b hb
    rw [AddChar.mulShift_mulShift]
    apply hψ
    intro hab
    exact hb ((ha.mul_right_eq_zero).mp hab)
/-- Ring equivalences preserve and reflect additive-character primitivity. -/
theorem addChar_ringEquiv_isPrimitive_iff {S : Type*} [CommRing S]
    (e : R ≃+* S) (ψ : AddChar S ℂ) :
    (ψ.compAddMonoidHom e.toAddMonoidHom).IsPrimitive ↔ ψ.IsPrimitive := by
  constructor
  · intro h a ha hshift
    apply h (show e.symm a ≠ 0 from fun hz => ha (by simpa using congrArg e hz))
    ext x
    have hx := congrArg (fun η : AddChar S ℂ => η (e x)) hshift
    change ψ (e (e.symm a * x)) = 1
    simpa only [AddChar.mulShift_apply, map_mul, e.apply_symm_apply,
      AddChar.one_apply] using hx
  · intro h a ha hshift
    apply h (show e a ≠ 0 from fun hz => ha (e.injective (hz.trans (map_zero e).symm)))
    ext x
    have hx := congrArg (fun η : AddChar R ℂ => η (e.symm x)) hshift
    change ψ (e (a * e.symm x)) = 1 at hx
    simpa only [AddChar.mulShift_apply, map_mul, e.apply_symm_apply,
      AddChar.one_apply] using hx
end Primitive

section Product
variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]

/-- Scalar multiplication acts independently on each local character. -/
theorem addCharPiLocal_mulShift (ψ : AddChar (∀ i, R i) ℂ) (a : ∀ i, R i) (i : ι) :
    addCharPiLocal (ψ.mulShift a) i = (addCharPiLocal ψ i).mulShift (a i) := by
  ext x
  simp only [addCharPiLocal_apply, AddChar.mulShift_apply, Pi.single_mul_right]

@[simp] theorem addCharPiLocal_zero (i : ι) :
    addCharPiLocal (0 : AddChar (∀ i, R i) ℂ) i = 0 := by
  ext x
  rfl

variable [Fintype ι]

/-- A product-ring character is primitive exactly when every local character is. -/
theorem addCharPi_isPrimitive_iff (χ : ∀ i, AddChar (R i) ℂ) :
    (addCharPi χ).IsPrimitive ↔ ∀ i, (χ i).IsPrimitive := by
  classical
  constructor
  · intro h i a ha hshift
    have hsingle : (Pi.single i a : ∀ j, R j) ≠ 0 := by
      intro hz
      exact ha (by simpa using congrFun hz i)
    apply h hsingle
    ext x
    change (addCharPi χ) ((Pi.single i a) * x) = 1
    rw [← Pi.single_mul_left]
    change addCharPiLocal (addCharPi χ) i (a * x i) = 1
    rw [addCharPiLocal_addCharPi]
    exact congrArg (fun η : AddChar (R i) ℂ => η (x i)) hshift
  · intro h a ha hshift
    have hz : ∀ i, a i = 0 := by
      intro i
      by_contra hi
      apply h i hi
      have he := congrArg (fun η : AddChar (∀ j, R j) ℂ => addCharPiLocal η i) hshift
      simpa only [addCharPiLocal_mulShift, addCharPiLocal_addCharPi,
        AddChar.one_eq_zero, addCharPiLocal_zero] using he
    exact ha (funext hz)

/-- Primitivity can be read directly from the local restrictions. -/
theorem addChar_isPrimitive_iff_local (ψ : AddChar (∀ i, R i) ℂ) :
    ψ.IsPrimitive ↔ ∀ i, (addCharPiLocal ψ i).IsPrimitive := by
  have h : addCharPi (fun i => addCharPiLocal ψ i) = ψ := by
    ext x
    exact (addChar_eq_prod_local ψ x).symm
  rw [← h, addCharPi_isPrimitive_iff]
  simp only [addCharPiLocal_addCharPi]

/-- The indices at which the local additive character is nontrivial. -/
def additiveCharSupport (ψ : AddChar (∀ i, R i) ℂ) : Finset ι :=
  Finset.univ.filter (fun i => addCharPiLocal ψ i ≠ 0)

/-- Membership in the support of an additive character of a product is nontriviality of its `i`-th local component. -/
@[simp] theorem mem_additiveCharSupport (ψ : AddChar (∀ i, R i) ℂ) (i : ι) :
    i ∈ additiveCharSupport ψ ↔ addCharPiLocal ψ i ≠ 0 := by
  simp [additiveCharSupport]

/-- The character assembled on only the active coordinates. -/
def activeAddChar (ψ : AddChar (∀ i, R i) ℂ) :
    AddChar (∀ i : {i // addCharPiLocal ψ i ≠ 0}, R i) ℂ :=
  addCharPi (fun i => addCharPiLocal ψ i)

/-- Exact factorization through active coordinates, with no inactive contribution. -/
theorem activeAddChar_factorization (ψ : AddChar (∀ i, R i) ℂ) (x : ∀ i, R i) :
    ψ x = activeAddChar ψ (fun i => x i) := by
  rw [addChar_eq_prod_local, activeAddChar, addCharPi_apply]
  symm
  calc
    _ = ∏ i ∈ additiveCharSupport ψ, addCharPiLocal ψ i (x i) :=
      (Finset.prod_subtype (additiveCharSupport ψ) (mem_additiveCharSupport ψ)
        (fun i => addCharPiLocal ψ i (x i))).symm
    _ = _ := Finset.prod_filter_of_ne (fun i _ hi hzero => hi (by rw [hzero]; rfl))

@[simp] theorem additiveCharSupport_zero :
    additiveCharSupport (0 : AddChar (∀ i, R i) ℂ) = ∅ := by
  ext i
  simp [additiveCharSupport]

/-- Empty support is equivalent to the globally trivial character. -/
theorem additiveCharSupport_eq_empty_iff (ψ : AddChar (∀ i, R i) ℂ) :
    additiveCharSupport ψ = ∅ ↔ ψ = 0 := by
  constructor
  · intro h
    apply (addChar_eq_zero_iff_local ψ).mpr
    intro i
    by_contra hi
    have hm := (mem_additiveCharSupport ψ i).mpr hi
    rw [h] at hm
    exact Finset.notMem_empty i hm
  · intro h
    simp [h]
end Product

section Fields
variable {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, Field (K i)]

/-- Over a field, primitive means nontrivial. -/
theorem field_addChar_isPrimitive_iff {L : Type*} [Field L] (ψ : AddChar L ℂ) :
    ψ.IsPrimitive ↔ ψ ≠ 0 := by
  constructor
  · intro h hz
    exact h one_ne_zero (by simp [hz, AddChar.one_eq_zero])
  · intro h
    exact AddChar.IsPrimitive.of_ne_one (by simpa only [AddChar.one_eq_zero] using h)

/-- A product of field characters is primitive exactly when none is trivial. -/
theorem fieldProduct_addChar_isPrimitive_iff (ψ : AddChar (∀ i, K i) ℂ) :
    ψ.IsPrimitive ↔ ∀ i, addCharPiLocal ψ i ≠ 0 := by
  rw [addChar_isPrimitive_iff_local]
  simp only [field_addChar_isPrimitive_iff]

/-- The active character is primitive, including the empty product ring. -/
theorem activeAddChar_isPrimitive (ψ : AddChar (∀ i, K i) ℂ) :
    (activeAddChar ψ).IsPrimitive := by
  rw [activeAddChar, addCharPi_isPrimitive_iff]
  exact fun i => (field_addChar_isPrimitive_iff _).mpr i.property

variable (ψ₀ : ∀ i, AddChar (K i) ℂ) (hψ₀ : ∀ i, ψ₀ i ≠ 0)
include hψ₀

/-- Chosen nontrivial local characters assemble to a primitive base character. -/
theorem addCharPi_primitive : (addCharPi ψ₀).IsPrimitive :=
  (addCharPi_isPrimitive_iff ψ₀).mpr
    (fun i => (field_addChar_isPrimitive_iff _).mpr (hψ₀ i))

/-- A local factor of a scalar-shifted base character is trivial exactly at zero scalar. -/
theorem addCharPi_local_scalar_eq_zero_iff (a : ∀ i, K i) (i : ι) :
    addCharPiLocal ((addCharPi ψ₀).mulShift a) i = 0 ↔ a i = 0 := by
  rw [addCharPiLocal_mulShift, addCharPiLocal_addCharPi]
  exact addChar_mulShift_eq_zero_iff (hψ₀ i) (a i)

/-- The active coordinates are precisely the nonzero coordinates of the scalar. -/
theorem additiveCharSupport_scalar (a : ∀ i, K i) :
    additiveCharSupport ((addCharPi ψ₀).mulShift a) = Finset.univ.filter (fun i => a i ≠ 0) := by
  ext i
  simp [addCharPi_local_scalar_eq_zero_iff ψ₀ hψ₀]

variable [∀ i, Fintype (K i)]

/-- Every character has a unique scalar relative to the chosen local bases. -/
theorem existsUnique_fieldProduct_addChar_scalar (ψ : AddChar (∀ i, K i) ℂ) :
    ∃! a : ∀ i, K i, (addCharPi ψ₀).mulShift a = ψ :=
  existsUnique_primitive_addChar_scalar (addCharPi_primitive ψ₀ hψ₀) ψ

/-- Global primitivity is equivalent both to nonzero local scalars and to a unit scalar. -/
theorem fieldProduct_scalar_isPrimitive_iff (a : ∀ i, K i) :
    ((addCharPi ψ₀).mulShift a).IsPrimitive ↔ ∀ i, a i ≠ 0 := by
  rw [primitive_addChar_mulShift_iff (addCharPi_primitive ψ₀ hψ₀), Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero]
end Fields

end
end ChowlaAndTwinPrimeOverFqT
