module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreODEProfiles
public import Mathlib.Analysis.Calculus.Deriv.Star

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LegendreODEInitialUniqueness
open Complex
open scoped ContDiff

/-- The literal second-order angular equation, with real spectral parameter. -/
def Equation (L : ℝ) (f : ℝ→ℂ) : Prop :=
  ∀s : ℝ,((1+s^2:ℝ):ℂ)*deriv (deriv f) s+(2*s:ℂ)*deriv f s+(L:ℂ)*f s=0

lemma deriv_sub_function {f g : ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    deriv (fun s=>f s-g s)=fun s=>deriv f s-deriv g s :=
  funext (fun s=>deriv_sub (hf.differentiable (by simp) s) (hg.differentiable (by simp) s))

lemma sub {L : ℝ} {f g : ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfo : Equation L f) (hgo : Equation L g) : Equation L (fun s=>f s-g s) := by
  intro s
  rw [deriv_sub_function hf hg,
    deriv_sub_function (contDiff_infty_iff_deriv.mp hf).2 (contDiff_infty_iff_deriv.mp hg).2]
  linear_combination hfo s-hgo s

lemma deriv_scale {f : ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) :
    deriv (fun s=>c*f s)=fun s=>c*deriv f s :=
  funext (fun s=>((hf.differentiable (by simp) s).hasDerivAt.const_mul c).deriv)

lemma scale {L : ℝ} {f : ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (hfo : Equation L f) (c : ℂ) :
    Equation L (fun s=>c*f s) := by
  intro s
  rw [deriv_scale hf c,deriv_scale (contDiff_infty_iff_deriv.mp hf).2 c]
  linear_combination c*hfo s

lemma reflect {L : ℝ} {f : ℝ→ℂ} (hfo : Equation L f) : Equation L (fun s=>f (-s)) := by
  have hd : deriv (fun s=>f (-s))=fun s=> -deriv f (-s) := funext (fun s=>deriv_comp_neg f s)
  intro s
  simp only [hd,deriv.fun_neg,deriv_comp_neg,neg_neg]
  have H := hfo (-s)
  simpa only [neg_sq,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg] using H

lemma conjugate {L : ℝ} {f : ℝ→ℂ} (hfo : Equation L f) : Equation L (fun s=>star (f s)) := by
  intro s
  simp only [deriv.star']
  simpa using congrArg star (hfo s)

/-- Global uniqueness follows from the genuine angular Gronwall theorem. -/
lemma eq_of_initial {L : ℝ} {f g : ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfo : Equation L f) (hgo : Equation L g) (h0 : f 0=g 0) (h1 : deriv f 0=deriv g 0) :
    f=g := by
  have H := LegendreODEGrowth.eq_zero_of_initial_zero (hf.sub hg) L (sub hf hg hfo hgo)
    (by rw [h0,sub_self]) (by rw [deriv_sub_function hf hg];exact sub_eq_zero.mpr h1)
  funext s
  exact sub_eq_zero.mp (congrFun H s)

/-- Every actual smooth angular solution is the canonical solution with its own initial data. -/
lemma eq_profile {L : ℝ} {f : ℝ→ℂ} (hf : ContDiff ℝ ∞ f) (hfo : Equation L f) :
    f=LegendreODEProfiles.profile L (f 0) (deriv f 0) :=
  eq_of_initial hf (LegendreODEProfiles.smooth _ _ _) hfo (LegendreODEProfiles.ode _ _ _)
    (LegendreODEProfiles.initial _ _ _).1.symm (LegendreODEProfiles.initial _ _ _).2.symm

end DirichletWeylBound.LegendreODEInitialUniqueness
