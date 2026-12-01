module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSum
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CompleteCharacterSumEvaluation

open Complex CompleteCharacterSum

/-- Every fiber of reduction from modulus `q*r` to modulus `q` has exactly `r` elements. -/
theorem card_modulus_fiber {q r : ℕ} [NeZero q] [NeZero r] (y : ZMod q) :
    Fintype.card {x : ZMod (q * r) // toModulus q r x = y} = r := by
  classical
  have hsur : Function.Surjective (toModulus q r) :=
    ZMod.castHom_surjective (dvd_mul_right q r)
  have he (b : ZMod q) :
      Fintype.card {x : ZMod (q * r) // toModulus q r x = b} =
      Fintype.card {x : ZMod (q * r) // toModulus q r x = y} :=
    Fintype.card_congr (AddMonoidHom.fiberEquivOfSurjective
      (f := (toModulus q r).toAddMonoidHom) hsur b y)
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (toModulus q r))
  rw [Fintype.card_sigma] at hc
  simp_rw [he] at hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card] at hc
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) hc

/-- Summing a function pulled back from modulus `q` multiplies its sum by `r`. -/
theorem sum_modulus_pullback {q r : ℕ} [NeZero q] [NeZero r] (f : ZMod q → ℂ) :
    (∑ x : ZMod (q * r), f (toModulus q r x)) = (r : ℂ) * ∑ x : ZMod q, f x := by
  classical
  have h := Fintype.sum_fiberwise' (toModulus q r) f
  simp only [Finset.sum_const, Finset.card_univ, card_modulus_fiber, nsmul_eq_mul] at h
  exact h.symm.trans (Finset.mul_sum _ _ _).symm

/-- Positive standard phases descend after multiplying their argument by the complementary modulus. -/
theorem stdAddChar_complement_mul {q r : ℕ} [NeZero q] [NeZero r]
    (a : ZMod (q * r)) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * a) = ZMod.stdAddChar (toModulus q r a) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  rw [map_intCast]
  have hr : (r : ZMod (q * r)) = ((r : ℤ) : ZMod (q * r)) := by simp
  rw [hr, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [hqC, hrC]

/-- Exact Fourier reduction on supported frequencies, for an arbitrary induced function. -/
theorem inducedFourier_complement_mul {q r : ℕ} [NeZero q] [NeZero r]
    (f : ZMod q → ℂ) (a : ZMod (q * r)) :
    inducedFourier f ((r : ZMod (q * r)) * a) =
      (r : ℂ) * ∑ x : ZMod q, f x * ZMod.stdAddChar (toModulus q r a * x) := by
  unfold inducedFourier
  have he (x : ZMod (q * r)) :
      ZMod.stdAddChar (((r : ZMod (q * r)) * a) * x) =
        ZMod.stdAddChar (toModulus q r a * toModulus q r x) := by
    rw [mul_assoc, stdAddChar_complement_mul, map_mul]
  simp_rw [he]
  exact sum_modulus_pullback (fun x => f x * ZMod.stdAddChar (toModulus q r a * x))

/-- The primitive Gauss identity in the positive-phase convention of the Annals sum. -/
theorem primitive_positive_fourier {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (a : ZMod q) :
    (∑ x : ZMod q, χ x * ZMod.stdAddChar (a * x)) =
      gaussSum χ ZMod.stdAddChar * χ⁻¹ a := by
  have h := hχ.fourierTransform_eq_inv_mul_gaussSum (-a)
  simpa only [ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul, mul_comm] using h

/-- Exact supported-frequency evaluation for primitive characters of any composite modulus. -/
theorem inducedFourier_eq_gaussSum {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (a : ZMod (q * r)) :
    inducedFourier χ ((r : ZMod (q * r)) * a) =
      (r : ℂ) * gaussSum χ ZMod.stdAddChar * χ⁻¹ (toModulus q r a) := by
  rw [inducedFourier_complement_mul, primitive_positive_fourier χ hχ, mul_assoc]

/-- The same evaluation with an explicit supported-frequency equation. -/
theorem inducedFourier_eq_gaussSum_of_frequency {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (k a : ZMod (q * r))
    (hk : k = (r : ZMod (q * r)) * a) :
    inducedFourier χ k = (r : ℂ) * gaussSum χ ZMod.stdAddChar * χ⁻¹ (toModulus q r a) := by
  rw [hk]
  exact inducedFourier_eq_gaussSum χ hχ a

/-- A supported residue has the canonical quotient by the complementary modulus. -/
theorem frequency_eq_complement_mul_quotient {q r : ℕ} [NeZero q] [NeZero r]
    (k : ZMod (q * r)) (hk : toComplement q r k = 0) :
    k = (r : ZMod (q * r)) * ((k.val / r : ℕ) : ZMod (q * r)) := by
  have hc : toComplement q r k = (k.val : ZMod r) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k]
    exact map_natCast _ _
  have hd : r ∣ k.val := (ZMod.natCast_eq_zero_iff k.val r).mp (hc.symm.trans hk)
  symm
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]

/-- The explicit Gauss coefficient, including the exact zero-frequency-support condition. -/
def gaussCoefficient {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (k : ZMod (q * r)) : ℂ :=
  if toComplement q r k = 0 then
    (r : ℂ) * gaussSum χ ZMod.stdAddChar * χ⁻¹ ((k.val / r : ℕ) : ZMod q)
  else 0

/-- Complete evaluation of the induced Fourier sum at every residue frequency. -/
theorem inducedFourier_eq_gaussCoefficient {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (k : ZMod (q * r)) :
    inducedFourier χ k = gaussCoefficient χ k := by
  unfold gaussCoefficient
  by_cases hk : toComplement q r k = 0
  · rw [ite_eq_left hk]
    simpa only [map_natCast] using
      inducedFourier_eq_gaussSum_of_frequency χ hχ k ((k.val / r : ℕ) : ZMod (q * r))
        (frequency_eq_complement_mul_quotient k hk)
  · rw [ite_eq_right hk]
    exact inducedFourier_eq_zero χ k hk

/-- Actual complete-sum consumer: the first-variable Fourier sum is replaced by its evaluated Gauss coefficient. -/
theorem completeSum_eq_gauss_reduction {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m₁ m₂ m₃ : ZMod (q * r)) :
    completeSum χ m₁ m₂ m₃ = (((q * r : ℕ) : ℂ) ^ (3 : ℕ))⁻¹ *
      ∑ y : (ZMod (q * r))ˣ, ∑ x₂ : ZMod (q * r), ∑ x₃ : ZMod (q * r),
        (starRingEnd ℂ (χ (toModulus q r (x₂ * x₃))) *
          χ (toModulus q r (y : ZMod (q * r))) ^ 2 *
          ZMod.stdAddChar (m₂ * x₂ + m₃ * x₃ + x₂ * x₃ * (↑(y⁻¹) : ZMod (q * r)))) *
          gaussCoefficient χ (m₁ + (y : ZMod (q * r))) := by
  rw [completeSum_eq_partial_fourier]
  simp_rw [inducedFourier_eq_gaussCoefficient χ hχ]

end DirichletWeylBound.CompleteCharacterSumEvaluation
