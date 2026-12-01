module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlaneHyperbolicAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexPlaneLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspLaplacianCovariance

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SmoothCuspUnscale
open Complex UpperHalfPlane MeasureTheory CompactQuotientGreen ComplexPlaneLaplacian
open scoped ContDiff

/-- Pull a genuine plane function back through an invertible upper-half-plane action. -/
def unscale (g : GL (Fin 2) ℝ) (S : ℝ × ℝ → ℂ) (z : ℍ) : ℂ :=
  S ((g⁻¹ • z).re,(g⁻¹ • z).im)

/-- Scaling back is literally the original plane function on H. -/
theorem unscale_smul (g : GL (Fin 2) ℝ) (S : ℝ × ℝ → ℂ) (z : ℍ) :
    unscale g S (g • z) = onH S z := by simp [unscale,onH]

/-- Smoothness survives the actual positive-determinant inverse Möbius map. -/
theorem contDiffOn_coord (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det)
    {S : ℝ × ℝ → ℂ} (hS : ContDiffOn ℝ ∞ S {p : ℝ × ℝ | 0 < p.2}) :
    ContDiffOn ℝ ∞ (coord (unscale g S)) CompactPoincareSeries.upper := by
  have hi : 0 < (g⁻¹).val.det := by
    change 0 < ((g⁻¹).det : ℝ)
    have hg' : 0 < (g.det : ℝ) := hg
    simpa only [map_inv,Units.val_inv_eq_inv_val] using inv_pos.mpr hg'
  intro w hw
  let z : ℍ := ⟨w,hw⟩
  have hm : ContDiffAt ℝ ∞ (fun w : ℂ => ((g⁻¹ • ofComplex w : ℍ) : ℂ)) w :=
    ((analyticAt_smul hi z).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hf := hS.contDiffAt
    (EisensteinSpatialDerivatives.isOpen_upper.mem_nhds
      (show ((g⁻¹ • z).re,(g⁻¹ • z).im) ∈ EisensteinSpatialDerivatives.upper from (g⁻¹ • z).im_pos))
  have hf' : ContDiffAt ℝ ∞ S
      ((g⁻¹ • ofComplex w).re,(g⁻¹ • ofComplex w).im) := by
    simpa only [ofComplex_apply_of_im_pos hw] using hf
  have hh := hf'.comp w (Complex.equivRealProdCLM.contDiff.contDiffAt.comp w hm)
  exact hh.contDiffWithinAt

/-- The inverse-scaled function is continuous everywhere on H. -/
theorem continuous (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det)
    {S : ℝ × ℝ → ℂ} (hS : ContDiffOn ℝ ∞ S {p : ℝ × ℝ | 0 < p.2}) :
    Continuous (unscale g S) :=
  continuous_of_coord (contDiffOn_coord g hg hS).continuousOn

/-- Literal classical eigenvalue equation transfers through the genuine inverse cusp map. -/
theorem Delta_unscale (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det)
    {S : ℝ × ℝ → ℂ} (hS : ContDiffOn ℝ ∞ S {p : ℝ × ℝ | 0 < p.2}) (z : ℍ) :
    Delta (unscale g S) z =
      EisensteinLaplacian.hyperbolicLaplacian S ((g⁻¹ • z).re,(g⁻¹ • z).im) := by
  have hs : (fun w => unscale g S (g • w)) = onH S := funext (unscale_smul g S)
  have hc := CuspLaplacianCovariance.hypLap_smul (unscale g S) g hg (g⁻¹ • z)
    (((contDiffOn_coord g hg hS).of_le (by simp)).contDiffAt
      (CompactEuclideanGreen.upper_open.mem_nhds (g • (g⁻¹ • z)).im_pos))
  rw [hs] at hc
  simp only [smul_inv_smul] at hc
  exact hc.symm.trans (Delta_onH (hS.of_le (by simp)) (g⁻¹ • z))

end DirichletWeylBound.SmoothCuspUnscale
