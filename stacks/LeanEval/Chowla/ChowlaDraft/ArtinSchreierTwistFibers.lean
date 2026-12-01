module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Artin–Schreier map and twist classes on a finite field

Defines the additive Artin–Schreier map `x ↦ x^p - x`, identifies its kernel with the prime field, the quotient `ArtinSchreierClasses` of `F` by its image (of cardinality `p`), and the cardinality of each fiber (`p` or `0`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped Classical
noncomputable section
variable (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The actual additive Artin–Schreier map. -/
def artinSchreierMap : F →+ F := (frobenius F p).toAddMonoidHom - AddMonoidHom.id F

@[simp] theorem artinSchreierMap_apply (x : F) : artinSchreierMap F p x = x^p-x := rfl

/-- The kernel consists exactly of the elements of the prime subfield. -/
def artinSchreierKernelEquiv : (artinSchreierMap F p).ker ≃ (⊥ : Subfield F) where
  toFun x := ⟨x.val, (Subfield.mem_bot_iff_pow_eq_self F p).mpr (sub_eq_zero.mp x.property)⟩
  invFun x := ⟨x.val, sub_eq_zero.mpr ((Subfield.mem_bot_iff_pow_eq_self F p).mp x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every nonempty Artin–Schreier fiber has p elements. -/
theorem card_artinSchreier_kernel : Nat.card (artinSchreierMap F p).ker = p := by
  rw [Nat.card_congr (artinSchreierKernelEquiv F p), Subfield.card_bot F p]

/-- The genuine additive twist classes. -/
abbrev ArtinSchreierClasses := F ⧸ (artinSchreierMap F p).range

/-- The quotient class of a field element. -/
def artinSchreierClass : F →+ ArtinSchreierClasses F p := QuotientAddGroup.mk' _

variable [Finite F]
/-- The set of Artin–Schreier twist classes of a finite field is finite. -/
instance artinSchreierClassesFintype : Fintype (ArtinSchreierClasses F p) := Fintype.ofFinite _

/-- There are exactly `p` Artin–Schreier twist classes. -/
theorem card_artinSchreierClasses : Nat.card (ArtinSchreierClasses F p) = p := by
  change (artinSchreierMap F p).range.index = p
  rw [AddSubgroup.index_range, card_artinSchreier_kernel]

omit [Finite F] in
/-- An element is in the trivial twist class iff it has the form `y^p - y`. -/
theorem artinSchreierClass_eq_zero_iff (a : F) :
    artinSchreierClass F p a = 0 ↔ ∃ y : F, y^p-y=a := by
  exact QuotientAddGroup.eq_zero_iff a

omit [Finite F] in
/-- The fiber of `y ↦ y^p - y` over `a` has `p` points if `a` is in the trivial class, and none otherwise. -/
theorem card_artinSchreier_fiber (a : F) :
    Nat.card {y : F // y^p-y=a} = if artinSchreierClass F p a=0 then p else 0 := by
  by_cases ha : artinSchreierClass F p a=0
  · obtain ⟨b,hb⟩ := (artinSchreierClass_eq_zero_iff F p a).mp ha
    have e : {y : F // y^p-y=a} ≃ (artinSchreierMap F p).ker := by
      rw [←hb]
      exact (artinSchreierMap F p).fiberEquivKer b
    rw [Nat.card_congr e, card_artinSchreier_kernel, ite_eq_left ha]
  · have : IsEmpty {y : F // y^p-y=a} :=
      ⟨fun y => ha ((artinSchreierClass_eq_zero_iff F p a).mpr ⟨y.val,y.property⟩)⟩
    simp [ha]

/-- The genuine affine solution count for an additive twist. -/
def artinSchreierTwistCount {A : Type*} (f : A → F) (c : F) : ℕ :=
  Nat.card {xy : A×F // xy.2^p-xy.2=f xy.1+c}

/-- True twist counts are p times the corresponding negative-class fiber. -/
theorem artinSchreierTwistCount_eq_fiber {A : Type*} [Fintype A] (f : A → F) (c : F) :
    artinSchreierTwistCount F p f c =
      p*Nat.card {x : A // artinSchreierClass F p (f x)= -artinSchreierClass F p c} := by
  let e : {xy : A×F // xy.2^p-xy.2=f xy.1+c} ≃
      Σ x : A, {y : F // y^p-y=f x+c} :=
    { toFun := fun xy => ⟨xy.val.1,xy.val.2,xy.property⟩
      invFun := fun xy => ⟨(xy.1,xy.2.val),xy.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [artinSchreierTwistCount,Nat.card_congr e,Nat.card_sigma]
  simp_rw [card_artinSchreier_fiber F p,map_add,add_eq_zero_iff_eq_neg]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_ite,mul_comm]

end
end ChowlaAndTwinPrimeOverFqT
