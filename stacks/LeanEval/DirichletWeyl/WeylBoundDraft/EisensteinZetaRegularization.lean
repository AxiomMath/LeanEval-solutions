module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinZetaRegularization

/-- The entire regularization of the specific zeta factor occurring in the scattering term. -/
def shiftedZeta (s : ℂ) : ℂ := riemannZeta₁ (2*s-1)/2

theorem differentiable_shiftedZeta : Differentiable ℂ shiftedZeta := by
  intro s
  exact ((differentiable_riemannZeta₁ (2*s-1)).comp s
    (((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).sub_const 1)).div_const 2

/-- The normalization has a factor one half because the zeta argument is 2s-1. -/
theorem shiftedZeta_eq {s : ℂ} (hs : s ≠ 1) :
    shiftedZeta s = (s-1)*riemannZeta (2*s-1) := by
  have hz : 2*s-1 ≠ 1 := by intro h; apply hs; linear_combination h/2
  have hn : 2*s-1-1 ≠ 0 := sub_ne_zero.mpr hz
  rw [riemannZeta_eq_inv_sub_mul hz,shiftedZeta]
  field_simp
  ring

@[simp] theorem shiftedZeta_one : shiftedZeta 1 = 1/2 := by
  norm_num [shiftedZeta]

end DirichletWeylBound.EisensteinZetaRegularization
