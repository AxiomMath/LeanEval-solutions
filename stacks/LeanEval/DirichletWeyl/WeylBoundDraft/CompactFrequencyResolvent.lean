module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AngularBaseMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSmoothL2Density
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzFrequencyReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarSchwartzOperator

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactFrequencyResolvent
open Complex MeasureTheory CompactSmoothL2Tests AllCuspCompactFrequency
open SchwartzAngularEnergy ScalarSchwartzOperator SchwartzFrequencyReflection
open AngularBaseMultiplier
open scoped FourierTransform

lemma transform_injective : Function.Injective transform := by
  intro g h he
  have hf : 𝓕 g=𝓕 h := by
    ext t
    have hh := congrFun he (t*(2*Real.pi))
    simpa only [transform,mul_div_cancel_right₀ _ (by positivity : (2*Real.pi:ℝ)≠0)] using hh
  have hh := congrArg (fun f : SchwartzMap ℝ ℂ=>𝓕⁻ f) hf
  simpa only [FourierTransform.fourierInv_fourier_eq] using hh

lemma transform_lap (c : ℝ) (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    transform (lap c g) t=((c:ℂ)+(t:ℂ)^2)*transform g t := by
  rw [transform,fourier_lap]
  unfold transform
  push_cast
  field_simp

lemma reflect_lap (c : ℝ) (g : SchwartzMap ℝ ℂ) :
    reflect (lap c g)=lap c (reflect g) := by
  apply transform_injective
  funext t
  rw [transform_reflect,transform_lap,transform_lap,transform_reflect,ofReal_neg,neg_sq]

/-- Actual inverse-resolvent weighting of a genuine compact smooth frequency amplitude. -/
def compact (g : space) : space :=
  ⟨fun t=>weight t*g.val t,⟨smooth_weight.mul (smooth g),(CompactSmoothL2Tests.compact g).mul_left⟩⟩

lemma compact_apply (g : space) (t : ℝ) : (compact g).val t=weight t*g.val t := rfl

def positive (g : positiveSpace) : positiveSpace := ⟨compact g.val,by
  intro t ht
  change weight t*g.val.val t=0
  rw [g.property t ht,mul_zero]⟩

lemma positive_data (g : positiveSpace) :
    AngularBaseMultiplier.operator (PositiveSmoothL2Density.data g)=
      PositiveSmoothL2Density.data (positive g) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [AngularBaseMultiplier.operator_ae (PositiveSmoothL2Density.data g),
    PositiveSmoothL2Density.data_ae g,PositiveSmoothL2Density.data_ae (positive g)] with t ht hg hh
  rw [ht,hg,hh]
  rfl

lemma lap_seed (g : space) : lap (5/4) (seed (compact g))=seed g := by
  apply transform_injective
  funext t
  rw [transform_lap,transform_seed,transform_seed,compact_apply,weight]
  have hn : ((5/4:ℝ)+t^2:ℝ)≠0 := ne_of_gt (denominator_pos t)
  have hnC : (5/4:ℂ)+(t:ℂ)^2≠0 := by
    have hc := Complex.ofReal_ne_zero.mpr hn
    push_cast at hc
    exact hc
  push_cast
  rw [←mul_assoc,mul_inv_cancel₀ hnC,one_mul]

end DirichletWeylBound.CompactFrequencyResolvent
