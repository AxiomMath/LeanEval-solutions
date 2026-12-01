module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CompleteCharacterSum

open Complex

/-- Reduction from the complete-sum modulus `q*r` to the character modulus `q`. -/
def toModulus (q r : ℕ) : ZMod (q * r) →+* ZMod q :=
  ZMod.castHom (dvd_mul_right q r) (ZMod q)

/-- Reduction to the complementary modulus. -/
def toComplement (q r : ℕ) : ZMod (q * r) →+* ZMod r :=
  ZMod.castHom (dvd_mul_left r q) (ZMod r)

/-- Fourier sum of a function induced from the smaller modulus, with positive phase. -/
def inducedFourier {q r : ℕ} [NeZero q] [NeZero r]
    (f : ZMod q → ℂ) (a : ZMod (q * r)) : ℂ :=
  ∑ x : ZMod (q * r), f (toModulus q r x) * ZMod.stdAddChar (a * x)

/-- Translation by `q` leaves every induced function unchanged. -/
theorem induced_translation {q r : ℕ} [NeZero q] [NeZero r]
    (f : ZMod q → ℂ) (a : ZMod (q * r)) :
    inducedFourier f a = ZMod.stdAddChar (a * (q : ZMod (q * r))) * inducedFourier f a := by
  have ht := Equiv.sum_comp (Equiv.addRight (q : ZMod (q * r)))
    (fun x : ZMod (q * r) => f (toModulus q r x) * ZMod.stdAddChar (a * x))
  calc
    inducedFourier f a = ∑ x : ZMod (q * r),
        f (toModulus q r (x + (q : ZMod (q * r)))) * ZMod.stdAddChar (a * (x + (q : ZMod (q * r)))) := ht.symm
    _ = ∑ x : ZMod (q * r),
        ZMod.stdAddChar (a * (q : ZMod (q * r))) *
          (f (toModulus q r x) * ZMod.stdAddChar (a * x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [map_add, map_natCast, ZMod.natCast_self, add_zero, mul_add,
        AddChar.map_add_eq_mul]
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Annihilation by `q` implies zero frequency modulo the complementary modulus. -/
theorem toComplement_eq_zero_of_mul_modulus_eq_zero {q r : ℕ} [NeZero q] [NeZero r]
    (a : ZMod (q * r)) (ha : a * (q : ZMod (q * r)) = 0) :
    toComplement q r a = 0 := by
  have hz : ((a.val * q : ℕ) : ZMod (q * r)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact ha
  have hd := (ZMod.natCast_eq_zero_iff (a.val * q) (q * r)).mp hz
  have hr : r ∣ a.val := (Nat.mul_dvd_mul_iff_left (NeZero.pos q)).mp
    (by simpa only [mul_comm a.val q] using hd)
  have hc : toComplement q r a = (a.val : ZMod r) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ _
  rw [hc]
  exact (ZMod.natCast_eq_zero_iff a.val r).mpr hr

/-- The Fourier transform of an induced function is supported on multiples of `r`. -/
theorem inducedFourier_eq_zero {q r : ℕ} [NeZero q] [NeZero r]
    (f : ZMod q → ℂ) (a : ZMod (q * r)) (ha : toComplement q r a ≠ 0) :
    inducedFourier f a = 0 := by
  have hn : ZMod.stdAddChar (a * (q : ZMod (q * r))) ≠ 1 := by
    intro h
    apply ha
    apply toComplement_eq_zero_of_mul_modulus_eq_zero a
    apply ZMod.injective_stdAddChar
    simpa only [AddChar.map_zero_eq_one] using h
  have ht := induced_translation f a
  have hz : (1 - ZMod.stdAddChar (a * (q : ZMod (q * r)))) * inducedFourier f a = 0 := by
    linear_combination ht
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn.symm)

/-- The normalized complete sum in Petrow–Young, Annals 192 (2020), p.449.
The second multiplicative character is conjugated, and the final phase uses the inverse unit. -/
def completeSum {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod (q * r)) : ℂ :=
  (((q * r : ℕ) : ℂ) ^ (3 : ℕ))⁻¹ *
    ∑ y : (ZMod (q * r))ˣ, ∑ x₁ : ZMod (q * r),
      ∑ x₂ : ZMod (q * r), ∑ x₃ : ZMod (q * r),
        χ (toModulus q r x₁) * starRingEnd ℂ (χ (toModulus q r (x₂ * x₃))) *
          χ (toModulus q r (y : ZMod (q * r))) ^ 2 *
          ZMod.stdAddChar (m₁ * x₁ + m₂ * x₂ + m₃ * x₃ + x₁ * (y : ZMod (q * r)) + x₂ * x₃ * (↑(y⁻¹) : ZMod (q * r)))

/-- Exact reduction to the partial Fourier transform in the first variable. -/
theorem completeSum_eq_partial_fourier {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m₁ m₂ m₃ : ZMod (q * r)) :
    completeSum χ m₁ m₂ m₃ = (((q * r : ℕ) : ℂ) ^ (3 : ℕ))⁻¹ *
      ∑ y : (ZMod (q * r))ˣ, ∑ x₂ : ZMod (q * r), ∑ x₃ : ZMod (q * r),
        (starRingEnd ℂ (χ (toModulus q r (x₂ * x₃))) *
          χ (toModulus q r (y : ZMod (q * r))) ^ 2 *
          ZMod.stdAddChar (m₂ * x₂ + m₃ * x₃ + x₂ * x₃ * (↑(y⁻¹) : ZMod (q * r)))) *
          inducedFourier χ (m₁ + (y : ZMod (q * r))) := by
  unfold completeSum
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x₂ hx₂
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x₃ hx₃
  rw [inducedFourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x₁ hx₁
  have he : m₁ * x₁ + m₂ * x₂ + m₃ * x₃ + x₁ * (y : ZMod (q * r)) + x₂ * x₃ * (↑(y⁻¹) : ZMod (q * r)) =
      (m₁ + (y : ZMod (q * r))) * x₁ + (m₂ * x₂ + m₃ * x₃ + x₂ * x₃ * (↑(y⁻¹) : ZMod (q * r))) := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

/-- A unit cannot cancel a nonunit frequency modulo the complementary modulus. -/
theorem frequency_add_unit_ne_zero {q r : ℕ} (m : ZMod (q * r))
    (hm : ¬ IsUnit (toComplement q r m)) (y : (ZMod (q * r))ˣ) :
    toComplement q r (m + (y : ZMod (q * r))) ≠ 0 := by
  intro h
  apply hm
  have he : toComplement q r m = -toComplement q r (y : ZMod (q * r)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [map_add] using h
  rw [he]
  exact (y.isUnit.map (toComplement q r)).neg

/-- The complete sum vanishes away from unit first frequencies modulo `r`. -/
theorem completeSum_eq_zero_of_not_isUnit {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m₁ m₂ m₃ : ZMod (q * r))
    (hm : ¬ IsUnit (toComplement q r m₁)) : completeSum χ m₁ m₂ m₃ = 0 := by
  rw [completeSum_eq_partial_fourier]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro y hy
  have hz := inducedFourier_eq_zero χ (m₁ + (y : ZMod (q * r))) (frequency_add_unit_ne_zero m₁ hm y)
  simp only [hz, mul_zero, Finset.sum_const_zero]

/-- Natural-frequency support: the first frequency must be coprime to `r`. -/
theorem completeSum_eq_zero_of_not_coprime {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m₁ m₂ m₃ : ℕ) (hm : ¬ Nat.Coprime m₁ r) :
    completeSum χ (m₁ : ZMod (q * r)) m₂ m₃ = 0 := by
  apply completeSum_eq_zero_of_not_isUnit
  simpa only [map_natCast, ZMod.isUnit_iff_coprime] using hm

/-- Natural-frequency version of the induced Fourier support. -/
theorem inducedFourier_eq_zero_of_not_dvd {q r : ℕ} [NeZero q] [NeZero r]
    (f : ZMod q → ℂ) (a : ℕ) (ha : ¬ r ∣ a) :
    inducedFourier f (a : ZMod (q * r)) = 0 := by
  apply inducedFourier_eq_zero (q := q) (r := r)
  rw [map_natCast]
  exact fun h => ha ((ZMod.natCast_eq_zero_iff a r).mp h)

/-- Unit frequencies for signed integers are detected by the absolute-value gcd. -/
theorem isUnit_intCast_iff_natAbs_coprime (m : ℤ) (r : ℕ) :
    IsUnit (m : ZMod r) ↔ Nat.Coprime m.natAbs r := by
  cases m with
  | ofNat n => simpa using ZMod.isUnit_iff_coprime n r
  | negSucc n =>
      have hc : ((Int.negSucc n : ℤ) : ZMod r) = -((n + 1 : ℕ) : ZMod r) := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      rw [hc, IsUnit.neg_iff]
      exact ZMod.isUnit_iff_coprime (n + 1) r

/-- Signed-frequency support, as used in all Poisson sign octants and at zero. -/
theorem completeSum_int_eq_zero_of_not_coprime {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m₁ m₂ m₃ : ℤ) (hm : ¬ Nat.Coprime m₁.natAbs r) :
    completeSum χ (m₁ : ZMod (q * r)) m₂ m₃ = 0 := by
  apply completeSum_eq_zero_of_not_isUnit
  simpa only [map_intCast, isUnit_intCast_iff_natAbs_coprime] using hm

end DirichletWeylBound.CompleteCharacterSum
