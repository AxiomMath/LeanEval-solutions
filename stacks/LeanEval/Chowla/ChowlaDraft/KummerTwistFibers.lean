module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Actual unit solutions of finite-field Kummer twists and their power-coset fibers. -/
namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical
noncomputable section
variable (F : Type*) [Field F]

/-- The genuine subgroup of mth powers of finite-field units. -/
def kummerPowerSubgroup (m : ℕ) : Subgroup Fˣ := (powMonoidHom m : Fˣ →* Fˣ).range

/-- Unit classes modulo mth powers. -/
abbrev KummerClasses (m : ℕ) := Fˣ ⧸ kummerPowerSubgroup F m

/-- The canonical class homomorphism. -/
def kummerClass (m : ℕ) : Fˣ →* KummerClasses F m := QuotientGroup.mk' _

/-- The group `Fˣ/(Fˣ)^m` of `m`-th power classes is finite when `F` is finite. -/
instance kummerClassesFintype [Finite F] (m : ℕ) : Fintype (KummerClasses F m) :=
  Fintype.ofFinite _

/-- A unit is in the identity class exactly when it is an actual mth power. -/
theorem kummerClass_eq_one_iff (m : ℕ) (a : Fˣ) :
    kummerClass F m a=1 ↔ ∃ y : Fˣ, y^m=a := by
  exact QuotientGroup.eq_one_iff a

variable [Finite F]

/-- A divisor of the unit-group cardinality is positive. -/
theorem kummer_exponent_pos {m : ℕ} (hm : m ∣ Nat.card F-1) : 0< m := by
  apply Nat.pos_of_dvd_of_pos (show m ∣ Nat.card Fˣ from by simpa only [Nat.card_units] using hm)
  exact Nat.card_pos

/-- The actual mth-power kernel has m elements. -/
theorem card_kummer_power_kernel {m : ℕ} (hm : m ∣ Nat.card F-1) :
    Nat.card (powMonoidHom m : Fˣ →* Fˣ).ker=m := by
  rw [IsCyclic.card_powMonoidHom_ker,Nat.card_units,Nat.gcd_eq_right hm]

/-- The actual power quotient has m classes. -/
theorem card_kummerClasses {m : ℕ} (hm : m ∣ Nat.card F-1) :
    Nat.card (KummerClasses F m)=m := by
  change (powMonoidHom m : Fˣ →* Fˣ).range.index=m
  rw [IsCyclic.index_powMonoidHom_range,Nat.card_units,Nat.gcd_eq_right hm]

/-- Actual unit roots of a power equation form a kernel-sized fiber precisely in the identity class. -/
theorem card_kummer_unit_power_fiber {m : ℕ} (hm : m ∣ Nat.card F-1) (a : Fˣ) :
    Nat.card {y : Fˣ // y^m=a} = if kummerClass F m a=1 then m else 0 := by
  by_cases ha : kummerClass F m a=1
  · obtain ⟨b,hb⟩ := (kummerClass_eq_one_iff F m a).mp ha
    have e : {y : Fˣ // y^m=a} ≃ (powMonoidHom m : Fˣ →* Fˣ).ker := by
      rw [←hb]
      exact (powMonoidHom m : Fˣ →* Fˣ).fiberEquivKer b
    rw [Nat.card_congr e,card_kummer_power_kernel F hm,ite_eq_left ha]
  · have : IsEmpty {y : Fˣ // y^m=a} := ⟨fun y => ha ((kummerClass_eq_one_iff F m a).mpr ⟨y.val,y.property⟩)⟩
    simp [ha]

/-- The actual affine unit-solution count for y^m=t*f(x). -/
def kummerTwistCount {A : Type*} (m : ℕ) (f : A → Fˣ) (t : Fˣ) : ℕ :=
  Nat.card {xy : A × Fˣ // xy.2^m=t*f xy.1}

/-- True twist solutions count m times the corresponding inverse-class fiber. -/
theorem kummerTwistCount_eq_fiber {A : Type*} [Fintype A] {m : ℕ}
    (hm : m ∣ Nat.card F-1) (f : A → Fˣ) (t : Fˣ) :
    kummerTwistCount F m f t = m*Nat.card {x : A // kummerClass F m (f x)=(kummerClass F m t)⁻¹} := by
  let e : {xy : A × Fˣ // xy.2^m=t*f xy.1} ≃ Σ x : A, {y : Fˣ // y^m=t*f x} :=
    { toFun := fun xy => ⟨xy.val.1,xy.val.2,xy.property⟩
      invFun := fun xy => ⟨(xy.1,xy.2.val),xy.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [kummerTwistCount,Nat.card_congr e,Nat.card_sigma]
  simp_rw [card_kummer_unit_power_fiber F hm,map_mul,mul_eq_one_iff_eq_inv']
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_ite,mul_comm]

/-- The count is independent of the representative of the twist class. -/
theorem kummerTwistCount_eq_of_class_eq {A : Type*} [Fintype A] {m : ℕ}
    (hm : m ∣ Nat.card F-1) (f : A → Fˣ) {t u : Fˣ}
    (htu : kummerClass F m t=kummerClass F m u) :
    kummerTwistCount F m f t=kummerTwistCount F m f u := by
  rw [kummerTwistCount_eq_fiber F hm,kummerTwistCount_eq_fiber F hm,htu]

end
end ChowlaAndTwinPrimeOverFqT
