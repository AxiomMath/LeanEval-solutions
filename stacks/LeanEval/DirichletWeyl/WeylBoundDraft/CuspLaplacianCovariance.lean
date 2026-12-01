module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspLaplacianCovariance
open Complex UpperHalfPlane CompactEuclideanGreen CompactQuotientGreen
open ConformalLaplacian CuspScaling

/-- Literal covariance under every positive-determinant real Möbius transformation. -/
theorem hypLap_comp_smul (f : ℂ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (z : ℍ)
    (hf : ContDiffAt ℝ 2 f (g • z : ℍ)) :
    hypLap (f ∘ (fun w => (g • ofComplex w : ℍ))) z = hypLap f (g • z : ℍ) := by
  let m : ℂ → ℂ := fun w => ↑(g • ofComplex w)
  have hm : ContDiffAt ℂ 2 m z := (analyticAt_smul hg z).contDiffAt
  have hz : m z = (g • z : ℍ) := by simp [m]
  rw [hypLap, lap_comp (hz ▸ hf) hm, deriv_smul hg z]
  rw [hypLap, RCLike.real_smul_eq_coe_mul]
  have hs := MobiusGradient.scale_height g z
  rw [← mul_assoc, hz]
  congr 1
  change (z.im : ℂ)^2 * ((‖(g.val.det : ℂ) / denom g z ^ 2‖^2 : ℝ) : ℂ) =
    ((g • z).im : ℂ)^2
  exact_mod_cast hs

/-- The coordinate version requires C² only near the genuine image point. -/
theorem hypLap_smul (F : ℍ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (z : ℍ)
    (hF : ContDiffAt ℝ 2 (coord F) (g • z : ℍ)) :
    hypLap (coord (fun w => F (g • w))) z = hypLap (coord F) (g • z : ℍ) := by
  have he : coord (fun w => F (g • w)) =
      coord F ∘ (fun w => (g • ofComplex w : ℍ)) := by
    ext w
    simp [coord]
  rw [he]
  exact hypLap_comp_smul (coord F) g hg z hF

/-- In particular this is covariance for the genuine width-normalized rational cusp map. -/
theorem hypLap_scaling {q : ℕ} [NeZero q] (F : ℍ → ℂ)
    (σ : KloostermanCosets.SL2) (z : ℍ)
    (hF : ContDiffAt ℝ 2 (coord F) (scaling q σ • z : ℍ)) :
    hypLap (coord (fun w => F (scaling q σ • w))) z =
      hypLap (coord F) (scaling q σ • z : ℍ) := by
  apply hypLap_smul F _ _ z hF
  change 0 < ((scaling q σ).det : ℝ)
  rw [scaling_det]
  norm_num

end DirichletWeylBound.CuspLaplacianCovariance
