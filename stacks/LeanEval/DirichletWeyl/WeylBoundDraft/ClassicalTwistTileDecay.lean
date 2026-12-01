module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistCuspDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ClassicalTwistTileDecay
open Matrix Matrix.SpecialLinearGroup UpperHalfPlane MeasureTheory
open CompactQuotientL2 EffectiveNebentypus CuspTailEnergy CuspScaling CuspWidthArithmetic
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

lemma slice_point (F : ℍ→ℂ) (σ : SL(2,ℤ)) (z : ℍ) :
    slice (q:=q) F σ z.im z.re=F (scaling q σ • z) := by
  unfold slice
  congr 2
  have he : (⟨z.re,z.im⟩:ℂ)=(z:ℂ) := by apply Complex.ext <;> rfl
  rw [he,ofComplex_apply_of_im_pos z.im_pos]

/-- Actual width-normalized cusp decay converted to the original integral modular tile. -/
lemma norm_exp_decay (χ : DirichletCharacter ℂ q)
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (σ : SL(2,ℤ)) :
    ∃C : ℝ,0<C ∧ ∀z : ℍ,(width (q*q) σ:ℝ)≤z.im →
      ‖OriginalGaussTwist.function χ u lam he (σ • z)‖≤
        C*Real.exp (-(Real.pi/(4*(width (q*q) σ:ℝ)))*z.im) := by
  obtain ⟨C,hC,h⟩ := ClassicalTwistCuspDecay.norm_exp_decay χ u lam he hc σ
  refine ⟨C,hC,?_⟩
  intro z hz
  let w : ℍ := mapGL ℝ ((dilation (q*q) σ)⁻¹) • z
  have hw : w.im=z.im/(width (q*q) σ:ℝ) := CuspCompactCore.dilation_inverse_im σ z
  have hp : 0<(width (q*q) σ:ℝ) := by exact_mod_cast width_pos (q*q) σ
  have hw1 : 1≤w.im := by rw [hw]; exact (le_div_iff₀ hp).mpr (by simpa using hz)
  have hs : scaling (q*q) σ • w=σ • z := by
    dsimp [w,scaling]
    rw [map_inv,mul_smul,smul_inv_smul]
    rfl
  have hh := h w.re w.im hw1
  rw [slice_point,hs,hw] at hh
  convert hh using 1
  congr 2
  ring

lemma decay_rate_pos (σ : SL(2,ℤ)) : 0<Real.pi/(4*(width (q*q) σ:ℝ)) := by
  have hp : 0<(width (q*q) σ:ℝ) := by exact_mod_cast width_pos (q*q) σ
  positivity

end DirichletWeylBound.ClassicalTwistTileDecay
