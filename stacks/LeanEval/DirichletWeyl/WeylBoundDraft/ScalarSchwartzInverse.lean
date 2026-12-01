module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarSchwartzOperator
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarSchwartzReciprocal

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex FourierTransform
open scoped FourierTransform
namespace DirichletWeylBound.ScalarSchwartzInverse
open ScalarSchwartzOperator ScalarSchwartzReciprocal

def inverse (c : ℝ) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun t => (weight c t : ℂ)) (𝓕 f))

lemma fourier_inverse {c : ℝ} (hc : 0<c) (f : SchwartzMap ℝ ℂ) (t : ℝ) :
    (𝓕 (inverse c f)) t=(weight c t : ℂ)*(𝓕 f) t := by
  rw [inverse,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (temperate_complex_weight hc),smul_eq_mul]

/-- Exact inversion of the positive scalar differential operator on genuine Schwartz functions. -/
theorem lap_inverse {c : ℝ} (hc : 0<c) (f : SchwartzMap ℝ ℂ) : lap c (inverse c f)=f := by
  have he : 𝓕 (lap c (inverse c f))=𝓕 f := by
    ext t
    rw [fourier_lap,fourier_inverse hc]
    have hm : ((c : ℂ)+(2*(Real.pi : ℂ)*(t : ℂ))^2)*(weight c t : ℂ)=1 := by
      have h := congrArg Complex.ofReal (weight_mul hc t)
      push_cast at h
      simpa only [mul_comm] using h
    rw [←mul_assoc,hm,one_mul]
  have h := congrArg (fun g : SchwartzMap ℝ ℂ => 𝓕⁻ g) he
  simpa only [fourierInv_fourier_eq] using h

lemma surjective_lap {c : ℝ} (hc : 0<c) : Function.Surjective (lap c) :=
  fun f => ⟨inverse c f,lap_inverse hc f⟩

end DirichletWeylBound.ScalarSchwartzInverse
