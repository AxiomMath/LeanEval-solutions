module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierLogLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex MeasureTheory
open scoped FourierTransform ContDiff
namespace DirichletWeylBound.ScalarSchwartzOperator
open FourierLogLaplacian (D D_apply fourier_D)

abbrev H := Lp ℂ 2 (volume : Measure ℝ)
abbrev CompactTest := {f : SchwartzMap ℝ ℂ // HasCompactSupport (f : ℝ → ℂ)}

def ofFunction (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : CompactTest :=
  ⟨hc.toSchwartzMap hf,hc⟩

def lap (c : ℝ) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ := -D (D f)+(c : ℂ) • f

def image (c : ℝ) (f : CompactTest) : H := (lap c f.val).toLp 2 volume

lemma D_eq_deriv (f : SchwartzMap ℝ ℂ) : (D f : ℝ → ℂ)=deriv f := funext (D_apply f)

lemma lap_apply (c : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    lap c f x = -deriv (deriv f) x+(c : ℂ)*f x := by
  simp only [lap,add_apply,neg_apply,smul_apply,smul_eq_mul,
    D_apply,D_eq_deriv]

lemma toLp_lap (c : ℝ) (f : SchwartzMap ℝ ℂ) :
    (lap c f).toLp 2 volume=-(D (D f)).toLp 2 volume+(c : ℂ) • f.toLp 2 volume := by
  change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (-D (D f)+(c : ℂ) • f)=_
  rw [map_add,map_neg,map_smul]
  rfl

lemma fourier_lap (c : ℝ) (f : SchwartzMap ℝ ℂ) (t : ℝ) :
    (𝓕 (lap c f)) t=((c : ℂ)+(2*(Real.pi : ℂ)*(t : ℂ))^2)*(𝓕 f) t := by
  have he : 𝓕 (lap c f)=-(𝓕 (D (D f)))+(c : ℂ) • (𝓕 f) := by
    exact (SchwartzMap.fourierTransformCLM ℂ).map_add _ _ |>.trans (by
      simp only [map_neg,map_smul,SchwartzMap.fourierTransformCLM_apply])
  rw [he]
  simp only [add_apply,neg_apply,smul_apply,smul_eq_mul,fourier_D]
  calc
    _ = (c : ℂ)*(𝓕 f) t-4*(Real.pi : ℂ)^2*(t : ℂ)^2*I^2*(𝓕 f) t := by ring
    _ = _ := by rw [I_sq]; ring

end DirichletWeylBound.ScalarSchwartzOperator
