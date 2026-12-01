module
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GL2GammaUncompletion
open Complex
variable {q : ℕ}

/-- The entire inverse Dirichlet gamma factor, including both parity choices. -/
theorem differentiable_inverse_gamma (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (fun s : ℂ => (χ.gammaFactor s)⁻¹) := by
  classical
  by_cases hχ : χ.Even
  · simpa only [DirichletCharacter.gammaFactor,ite_eq_left hχ] using Complex.differentiable_Gammaℝ_inv
  · simpa only [DirichletCharacter.gammaFactor,ite_eq_right hχ,Function.comp_def,id_eq] using
      Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)

/-- Genuine inverse-gamma uncompletion of a scalar entire Mellin completion. -/
def uncomplete (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (q:ℂ)^(-s)*(χ.gammaFactor (s+I*t))⁻¹*(χ.gammaFactor (s-I*t))⁻¹*Λ s

/-- Uncompletion is entire, including the zeros of the inverse Gamma factors. -/
theorem differentiable [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {Λ : ℂ → ℂ}
    (hΛ : Differentiable ℂ Λ) : Differentiable ℂ (uncomplete χ t Λ) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  unfold uncomplete
  exact (((differentiable_neg.const_cpow (Or.inl hq)).mul
    ((differentiable_inverse_gamma χ).comp (differentiable_id.add_const (I*t)))).mul
    ((differentiable_inverse_gamma χ).comp (differentiable_id.sub_const (I*t)))).mul hΛ

/-- A vanishing actual completion forces the actual uncompleted value to vanish. -/
theorem zero_of_completed_zero (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ : ℂ → ℂ) (s : ℂ)
    (h : Λ s=0) : uncomplete χ t Λ s=0 := by simp only [uncomplete,h,mul_zero]

/-- A true negative functional equation forces the uncompleted central value to vanish. -/
theorem central_zero (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ : ℂ → ℂ)
    (hFE : ∀ s : ℂ, Λ (1-s)= -Λ s) : uncomplete χ t Λ (1/2)=0 := by
  apply zero_of_completed_zero χ t Λ
  have hh := hFE (1/2)
  norm_num only [show (1-(1/2:ℂ))=1/2 by ring] at hh
  linear_combination (1/2:ℂ)*hh

end DirichletWeylBound.GL2GammaUncompletion
