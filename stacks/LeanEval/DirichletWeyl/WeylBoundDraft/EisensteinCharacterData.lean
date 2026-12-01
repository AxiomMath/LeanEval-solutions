module

public import LeanEval.DirichletWeyl.WeylBoundDraft.Arithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.Conjugation

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.EisensteinCharacterData

open Complex

variable {q : ℕ}

/-- Primitive inducing character of the selected Eisenstein constituent. -/
noncomputable def inducingCharacter (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (χ ^ 2).conductor := (χ ^ 2).primitiveCharacter

theorem inducing_isPrimitive (χ : DirichletCharacter ℂ q) :
    (inducingCharacter χ).IsPrimitive := (χ ^ 2).primitiveCharacter_isPrimitive

theorem inducing_conductor_dvd (χ : DirichletCharacter ℂ q) :
    (χ ^ 2).conductor ∣ q := (χ ^ 2).conductor_dvd_level

theorem inducing_conductor_ne_zero [NeZero q] (χ : DirichletCharacter ℂ q) :
    (χ ^ 2).conductor ≠ 0 := (χ ^ 2).conductor_ne_zero

theorem inducing_conductor_cubefree (χ : DirichletCharacter ℂ q) (hq : q.IsCubeFree') :
    (χ ^ 2).conductor.IsCubeFree' := hq.of_dvd (inducing_conductor_dvd χ)

theorem inducing_changeLevel (χ : DirichletCharacter ℂ q) :
    DirichletCharacter.changeLevel (inducing_conductor_dvd χ) (inducingCharacter χ) = χ ^ 2 :=
  (χ ^ 2).changeLevel_primitiveCharacter

theorem square_even (χ : DirichletCharacter ℂ q) : (χ ^ 2).Even := by
  change (χ ^ 2) (-1) = 1
  rw [MulChar.pow_apply' χ (by decide)]
  rw [← map_pow]
  simp

theorem inducing_even (χ : DirichletCharacter ℂ q) : (inducingCharacter χ).Even := by
  change (χ ^ 2).primitiveCharacter (-1) = 1
  have hh := (χ ^ 2).primitiveCharacter_apply_of_isCoprime (a := (-1 : ℤ)) ⟨-1, 0, by ring⟩
  norm_num only [Int.cast_neg, Int.cast_one] at hh
  rw [hh]
  exact square_even χ

/-- The second Dirichlet twist is the inverse character, including nonunit values. -/
theorem selected_twist_eq_inverse (χ : DirichletCharacter ℂ q) :
    χ * (DirichletCharacter.changeLevel (inducing_conductor_dvd χ) (inducingCharacter χ))⁻¹ =
      χ⁻¹ := by
  rw [inducing_changeLevel]
  simp [pow_two, mul_inv_rev, ← mul_assoc]

theorem selected_twist_isPrimitive (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    (χ * (DirichletCharacter.changeLevel (inducing_conductor_dvd χ) (inducingCharacter χ))⁻¹).IsPrimitive := by
  rw [selected_twist_eq_inverse]
  exact hχ.inv

theorem inducing_conductor_quadratic [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) :
    (χ ^ 2).conductor = 1 := by rw [hχ, DirichletCharacter.conductor_one]

/-- The product of the two selected GL₁ factors at the center is a nonnegative norm square.
This does not assert the as-yet unproved automorphic Eisenstein factorization. -/
theorem selected_L_product [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    χ.LFunction (1 / 2 + I * t) *
      (χ * (DirichletCharacter.changeLevel (inducing_conductor_dvd χ) (inducingCharacter χ))⁻¹).LFunction
        (1 / 2 - I * t) = (‖χ.LFunction (1 / 2 + I * t)‖ ^ 2 : ℝ) := by
  rw [selected_twist_eq_inverse]
  have hs : (1 / 2 - I * (t : ℂ) : ℂ) ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
  rw [LFunction_inv_eq_conj χ hs]
  have he : starRingEnd ℂ (1 / 2 - I * (t : ℂ)) = 1 / 2 + I * t := by
    simp [map_ofNat]
  rw [he, Complex.mul_conj]
  simp [Complex.sq_norm]

end DirichletWeylBound.EisensteinCharacterData
