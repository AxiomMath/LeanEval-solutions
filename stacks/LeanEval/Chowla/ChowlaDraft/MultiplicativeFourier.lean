module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Normalized multiplicative Fourier expansion on the units of finite rings.
The results hold for finite commutative monoids, including the trivial monoid. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped BigOperators Classical
noncomputable section

variable {R : Type*} [CommMonoid R]

/-- A multiplicative character restricts to an additive character of the unit group. -/
def mulCharUnitAddChar (χ : MulChar R ℂ) : AddChar (Additive Rˣ) ℂ :=
  ⟨fun u => χ (u.toMul : R), χ.map_one, fun u v => map_mul χ (u.toMul : R) (v.toMul : R)⟩

@[simp] theorem mulCharUnitAddChar_apply (χ : MulChar R ℂ) (u : Rˣ) :
    mulCharUnitAddChar χ (Additive.ofMul u) = χ (u : R) := rfl

/-- Extend a character of the unit group by zero to the nonunits. -/
def unitAddCharMulChar (ψ : AddChar (Additive Rˣ) ℂ) : MulChar R ℂ :=
  MulChar.ofUnitHom (MonoidHom.toHomUnits
    { toFun := fun u : Rˣ => ψ (Additive.ofMul u)
      map_one' := ψ.map_zero_eq_one
      map_mul' := fun u v => ψ.map_add_eq_mul (Additive.ofMul u) (Additive.ofMul v) })

@[simp] theorem unitAddCharMulChar_apply (ψ : AddChar (Additive Rˣ) ℂ) (u : Rˣ) :
    unitAddCharMulChar ψ (u : R) = ψ (Additive.ofMul u) := by
  simp [unitAddCharMulChar]

/-- The actual multiplicative characters are precisely the characters of the unit group. -/
def mulCharUnitAddCharEquiv : MulChar R ℂ ≃ AddChar (Additive Rˣ) ℂ where
  toFun := mulCharUnitAddChar
  invFun := unitAddCharMulChar
  left_inv χ := MulChar.ext (fun u => by simp)
  right_inv ψ := by
    ext u
    exact unitAddCharMulChar_apply ψ u.toMul

variable [Fintype R]

/-- The group of complex multiplicative characters of a finite ring is finite. -/
instance multiplicativeFourierCharactersFinite : Finite (MulChar R ℂ) :=
  Finite.of_equiv (AddChar (Additive Rˣ) ℂ) mulCharUnitAddCharEquiv.symm
/-- The complex multiplicative characters of a finite ring form a `Fintype`. -/
instance multiplicativeFourierCharactersFintype : Fintype (MulChar R ℂ) := Fintype.ofFinite _

/-- The multiplicative character group has exactly as many elements as the unit group. -/
theorem card_complex_mulChar_eq_units :
    Fintype.card (MulChar R ℂ) = Fintype.card Rˣ := by
  rw [Fintype.card_congr mulCharUnitAddCharEquiv, AddChar.card_eq, Fintype.card_additive]

/-- Character cardinality is bounded by the cardinality of the original finite monoid. -/
theorem card_complex_mulChar_le : Fintype.card (MulChar R ℂ) ≤ Fintype.card R := by
  rw [card_complex_mulChar_eq_units]
  exact Fintype.card_le_of_injective Units.val Units.val_injective

/-- Every character value on a unit has norm one. -/
theorem norm_mulChar_unit (χ : MulChar R ℂ) (u : Rˣ) : ‖χ (u : R)‖ = 1 :=
  (mulCharUnitAddChar χ).norm_apply (Additive.ofMul u)

/-- Multiplicative character orthogonality on the unit group. -/
theorem sum_mulChar_unit (u : Rˣ) :
    (∑ χ : MulChar R ℂ, χ (u : R)) = if u = 1 then (Fintype.card Rˣ : ℂ) else 0 := by
  have he := mulCharUnitAddCharEquiv.symm.sum_comp (fun χ : MulChar R ℂ => χ (u : R))
  rw [← he]
  simp only [mulCharUnitAddCharEquiv, Equiv.coe_fn_symm_mk, unitAddCharMulChar_apply]
  rw [AddChar.sum_apply_eq_ite, Fintype.card_additive]
  rfl

/-- The normalized Fourier coefficient. -/
def multiplicativeFourierCoeff (f : Rˣ → ℂ) (χ : MulChar R ℂ) : ℂ :=
  (Fintype.card Rˣ : ℂ)⁻¹ * ∑ u : Rˣ, f u * χ ((u⁻¹ : Rˣ) : R)

/-- Normalized Fourier inversion on units. -/
theorem multiplicative_fourier_inversion (f : Rˣ → ℂ) (u : Rˣ) :
    (∑ χ : MulChar R ℂ, multiplicativeFourierCoeff f χ * χ (u : R)) = f u := by
  simp only [multiplicativeFourierCoeff, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v : Rˣ, (Fintype.card Rˣ : ℂ)⁻¹ * f v *
        ∑ χ : MulChar R ℂ, χ (((v⁻¹*u : Rˣ) : R)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Units.val_mul, map_mul]
      ring
    _ = ∑ v : Rˣ, if v = u then f v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [sum_mulChar_unit]
      by_cases hv : v = u
      · subst v
        simp only [inv_mul_cancel, ite_true]
        rw [mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Rˣ)), one_mul]
      · have hne : v⁻¹*u ≠ 1 := fun h => hv (inv_mul_eq_one.mp h)
        simp [hv,hne]
    _ = f u := by simp

/-- Unit-bounded functions have Fourier coefficients of norm at most one. -/
theorem norm_multiplicativeFourierCoeff_le_one {f : Rˣ → ℂ}
    (hf : ∀ u, ‖f u‖ ≤ 1) (χ : MulChar R ℂ) : ‖multiplicativeFourierCoeff f χ‖ ≤ 1 := by
  have hsum : ‖∑ u : Rˣ, f u * χ ((u⁻¹ : Rˣ) : R)‖ ≤ (Fintype.card Rˣ : ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _u : Rˣ, (1 : ℝ) := Finset.sum_le_sum (fun u _ => by
        rw [norm_mul, norm_mulChar_unit, mul_one]
        exact hf u)
      _ = _ := by simp
  rw [multiplicativeFourierCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card Rˣ : ℝ)⁻¹ * Fintype.card Rˣ :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Rˣ))

/-- Every complex multiplicative character is bounded by one, including at nonunits. -/
theorem norm_mulChar_apply_le_one (χ : MulChar R ℂ) (r : R) : ‖χ r‖ ≤ 1 := by
  by_cases hr : IsUnit r
  · obtain ⟨u,rfl⟩ := hr
    exact (norm_mulChar_unit χ u).le
  · simp [χ.map_nonunit hr]

/-- The principal coefficient is the normalized average over units. -/
@[simp] theorem multiplicativeFourierCoeff_principal (f : Rˣ → ℂ) :
    multiplicativeFourierCoeff f 1 = (Fintype.card Rˣ : ℂ)⁻¹ * ∑ u : Rˣ, f u := by
  simp [multiplicativeFourierCoeff]

/-- Exact weighted multiplicative Fourier expansion. -/
theorem weighted_multiplicative_fourier {A : Type*} [Fintype A]
    (x : A → Rˣ) (w : A → ℂ) (f : Rˣ → ℂ) :
    (∑ a, w a * f (x a)) = ∑ χ : MulChar R ℂ,
      multiplicativeFourierCoeff f χ * ∑ a, w a * χ (x a : R) := by
  conv_lhs => arg 2; ext a; rw [← multiplicative_fourier_inversion f (x a)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Weighted expansion with the principal character explicitly separated. -/
theorem weighted_multiplicative_fourier_principal {A : Type*} [Fintype A]
    (x : A → Rˣ) (w : A → ℂ) (f : Rˣ → ℂ) :
    (∑ a, w a * f (x a)) = multiplicativeFourierCoeff f 1 * ∑ a, w a +
      ∑ χ ∈ (Finset.univ : Finset (MulChar R ℂ)).erase 1,
        multiplicativeFourierCoeff f χ * ∑ a, w a * χ (x a : R) := by
  rw [weighted_multiplicative_fourier,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar R ℂ))]
  simp

/-- A common twisted-sum bound loses only the number of unit-group characters. -/
theorem norm_weighted_multiplicative_fourier_le {A : Type*} [Fintype A]
    (x : A → Rˣ) (w : A → ℂ) {f : Rˣ → ℂ} (hf : ∀ u, ‖f u‖ ≤ 1)
    {B : ℝ} (hb : ∀ χ : MulChar R ℂ, ‖∑ a, w a * χ (x a : R)‖ ≤ B) :
    ‖∑ a, w a*f (x a)‖ ≤ (Fintype.card Rˣ : ℝ) * B := by
  rw [weighted_multiplicative_fourier]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _χ : MulChar R ℂ, B := Finset.sum_le_sum (fun χ _ => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_multiplicativeFourierCoeff_le_one hf χ)
        (norm_nonneg _)).trans (by simpa using hb χ))
    _ = _ := by simp [card_complex_mulChar_eq_units]

/-- Separate principal and nonprincipal bounds retain the principal sum exactly. -/
theorem norm_weighted_multiplicative_fourier_le_principal {A : Type*} [Fintype A]
    (x : A → Rˣ) (w : A → ℂ) {f : Rˣ → ℂ} (hf : ∀ u, ‖f u‖ ≤ 1)
    {B : ℝ} (hb : ∀ χ : MulChar R ℂ, χ ≠ 1 → ‖∑ a, w a * χ (x a : R)‖ ≤ B) :
    ‖∑ a, w a*f (x a)‖ ≤ ‖∑ a, w a‖ + ((Fintype.card Rˣ-1 : ℕ) : ℝ) * B := by
  rw [weighted_multiplicative_fourier_principal]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_multiplicativeFourierCoeff_le_one hf 1)
      (norm_nonneg _)).trans_eq (one_mul _)
  · apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _χ ∈ (Finset.univ : Finset (MulChar R ℂ)).erase 1, B :=
        Finset.sum_le_sum (fun χ hχ => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (norm_multiplicativeFourierCoeff_le_one hf χ)
            (norm_nonneg _)).trans (by simpa using hb χ (Finset.mem_erase.mp hχ).1))
      _ = _ := by simp [card_complex_mulChar_eq_units]

/-- Bounds can use the cardinality of the whole ring instead of its unit group. -/
theorem norm_weighted_multiplicative_fourier_le_card {A : Type*} [Fintype A]
    (x : A → Rˣ) (w : A → ℂ) {f : Rˣ → ℂ} (hf : ∀ u, ‖f u‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ χ : MulChar R ℂ, ‖∑ a, w a * χ (x a : R)‖ ≤ B) :
    ‖∑ a, w a*f (x a)‖ ≤ (Fintype.card R : ℝ) * B := by
  apply (norm_weighted_multiplicative_fourier_le x w hf hb).trans
  have hcard : Fintype.card Rˣ ≤ Fintype.card R :=
    Fintype.card_le_of_injective Units.val Units.val_injective
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

/-- Pullback along any monoid homomorphism is a bounded multiplicative twist. -/
theorem norm_mulChar_comp_le_one {A : Type*} [Monoid A]
    (ρ : A →* R) (χ : MulChar R ℂ) (a : A) :
    ‖(χ.toMonoidHom.comp ρ) a‖ ≤ 1 := norm_mulChar_apply_le_one χ (ρ a)

end
end ChowlaAndTwinPrimeOverFqT
