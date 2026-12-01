module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.InducingPairData

open Complex

/-- Algebraic inducing data for an actual scalar component, with level and parity retained. -/
def Admissible {q : ℕ} (χ ψ : DirichletCharacter ℂ q) : Prop :=
  ∃ μ ν : DirichletCharacter ℂ q, μ*ν=χ^2 ∧ ψ=μ*ν⁻¹ ∧
    μ.conductor*ν.conductor ∣ q ∧ μ.Even ∧ ν.Even

/-- Squares of Dirichlet characters are even at every level. -/
theorem square_even {q : ℕ} (χ : DirichletCharacter ℂ q) : (χ^2).Even := by
  change (χ^2) (-1) = 1
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ) ≠ 0), ← map_pow, neg_one_sq, map_one]

/-- The principal character is even at every level. -/
theorem one_even (q : ℕ) : (1 : DirichletCharacter ℂ q).Even :=
  MulChar.one_apply isUnit_one.neg

/-- Either extreme local character ratio supplies valid even inducing data. -/
theorem of_alternatives {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (h : ψ=(χ⁻¹)^2 ∨ ψ=((χ⁻¹)^2)⁻¹) : Admissible χ ψ := by
  rcases h with rfl | rfl
  · refine ⟨1,χ^2, by simp, ?_, ?_, one_even q, square_even χ⟩
    · simp only [one_mul, inv_pow]
    · simpa only [DirichletCharacter.conductor_one, one_mul] using (χ^2).conductor_dvd_level
  · refine ⟨χ^2,1, by simp, ?_, ?_, square_even χ, one_even q⟩
    · simp only [inv_one, mul_one, inv_pow, inv_inv]
    · simpa only [DirichletCharacter.conductor_one, mul_one] using (χ^2).conductor_dvd_level

end DirichletWeylBound.InducingPairData
