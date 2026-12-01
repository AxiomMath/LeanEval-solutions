module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralLocalized
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshMixedStationary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex
namespace DirichletWeylBound.CoshSpectralFull
open CoshSpectralLocalized CoshLocalizedPlus CoshNonstationaryTail PlusFullStationary CoshMixedStationary

/-- Exact arbitrary-order expansion of the original transform, with its distinct spectral tail. -/
theorem transform_expansion {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    CoupledPlusInterior.transform χ T y₁ y₂ x =
      main χ N 0 0 T y₁ y₂ x + remainder χ N 0 0 T y₁ y₂ x +
        complementaryTail χ T y₁ y₂ x := by
  rw [transform_eq_localized_add_tail χ hT hy₁ hy₂ hx,remainder]
  ring

/-- Exact finite expansion of every normalized mixed derivative of the actual transform. -/
theorem mixed_transform_expansion {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
      (fun y₂ => iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂ =
      main χ N l m T y₁ y₂ x + remainder χ N l m T y₁ y₂ x +
        normalizedTail χ l m T y₁ y₂ x := by
  rw [normalized_transform_deriv χ l m hT hy₁ hy₂ hx,
    normalizedFull_eq_localized_add_tail χ l m hT hy₁ hy₂ x,remainder]
  ring

/-- The expansion order and complementary-tail integration-by-parts order are independent. -/
theorem exists_mixed_remainder_bound (N K l m : ℕ) :
    ∃ C D : ℝ, 0<C ∧ 0<D ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1≤T → 0<y₁ → 0<y₂ → 0<x →
      ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
        (fun y₂ => iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂ -
        main χ N l m T y₁ y₂ x‖ ≤
        C*T^(2*N+4)*x^(-1/2-(N : ℝ))+D*T^(K+2)*x^(-(K : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := CoshSpectralLocalized.exists_remainder_bound N l m
  obtain ⟨D,hD,hDb⟩ := exists_normalizedTail_bound K l m
  refine ⟨C,D,hC,hD,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  rw [mixed_transform_expansion χ N l m hT hy₁ hy₂ hx,
    show main χ N l m T y₁ y₂ x+remainder χ N l m T y₁ y₂ x+
      normalizedTail χ l m T y₁ y₂ x-main χ N l m T y₁ y₂ x=
      remainder χ N l m T y₁ y₂ x+normalizedTail χ l m T y₁ y₂ x by ring]
  exact (norm_add_le _ _).trans (add_le_add (hCb χ T y₁ y₂ x hT hy₁ hy₂ hx)
    (hDb χ T y₁ y₂ x hT hy₁ hy₂ hx))

theorem exists_transform_remainder_bound (N K : ℕ) :
    ∃ C D : ℝ, 0<C ∧ 0<D ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1≤T → 0<y₁ → 0<y₂ → 0<x →
      ‖CoupledPlusInterior.transform χ T y₁ y₂ x-main χ N 0 0 T y₁ y₂ x‖ ≤
        C*T^(2*N+4)*x^(-1/2-(N : ℝ))+D*T^(K+2)*x^(-(K : ℝ)) := by
  simpa only [pow_zero,one_mul,iteratedDeriv_zero] using exists_mixed_remainder_bound N K 0 0

end DirichletWeylBound.CoshSpectralFull
