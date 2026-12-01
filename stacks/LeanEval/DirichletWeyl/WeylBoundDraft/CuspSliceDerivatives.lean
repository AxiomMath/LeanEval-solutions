module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspGradientCovariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspSliceDerivatives
open Complex CompactEuclideanGreen CompactQuotientGreen CompactPoincareSeries
open CuspScaling CuspTailEnergy CuspGradientCovariance
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- Smoothness is transported through the actual width-normalized Möbius map. -/
theorem smooth_pull (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) upper) (σ : KloostermanCosets.SL2) :
    ContDiffOn ℝ ∞ (coord (fun z => F (scaling q σ • z))) upper := by
  intro w hw
  let z : UpperHalfPlane := ⟨w, hw⟩
  have hp : 0 < (scaling q σ).val.det := by
    change 0 < ((scaling q σ).det : ℝ)
    rw [scaling_det]
    norm_num
  have hm : ContDiffAt ℝ ∞ (fun w : ℂ => ((scaling q σ • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) w :=
    ((UpperHalfPlane.analyticAt_smul hp z).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hf := hF.contDiffAt (upper_open.mem_nhds (scaling q σ • z).im_pos)
  have he : coord (fun z => F (scaling q σ • z)) =
      coord F ∘ (fun w : ℂ => ((scaling q σ • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) := by
    ext w
    simp [coord]
  rw [he]
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.comp w _ hm
  simpa [z, UpperHalfPlane.ofComplex_apply_of_im_pos hw] using hf

/-- Horizontal differentiation is the actual first coordinate directional derivative. -/
theorem deriv_horizontal (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) upper) (σ : KloostermanCosets.SL2)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    deriv (slice (q := q) F σ y) x =
      D (coord (fun z => F (scaling q σ • z))) 1 (⟨x,y⟩ : ℂ) := by
  let f := coord (fun z => F (scaling q σ • z))
  have hf : DifferentiableAt ℝ f (⟨x,y⟩ : ℂ) :=
    ((smooth_pull F hF σ).contDiffAt (upper_open.mem_nhds hy)).differentiableAt (by simp)
  have hh : HasDerivAt (fun t : ℝ => (⟨t,y⟩ : ℂ)) 1 x := by
    convert Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I) using 1 <;>
      first | rfl | (funext t; apply Complex.ext <;> simp)
  exact (hf.hasFDerivAt.comp_hasDerivAt x hh).deriv

/-- Every genuine positive horizontal slice is smooth. -/
theorem smooth_slice (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) upper) (σ : KloostermanCosets.SL2)
    {y : ℝ} (hy : 0 < y) : ContDiff ℝ ∞ (slice (q := q) F σ y) := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (⟨x,y⟩ : ℂ)) := by
    convert Complex.ofRealCLM.contDiff.add (contDiff_const (c := (y : ℂ) * I)) using 1
    funext x
    apply Complex.ext <;> simp
  exact (smooth_pull F hF σ).comp_contDiff hc (fun x => hy)

end DirichletWeylBound.CuspSliceDerivatives
