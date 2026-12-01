module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveHalfLineFold
open MeasureTheory Set

/-- Exact folding of an integrable full-real function, without an evenness assumption. -/
lemma integral_fold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (hf : Integrable f) :
    (∫ t : ℝ,f t)=∫ t in Ioi (0:ℝ),f t+f (-t) := by
  have hn := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at hn
  have h := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hf
  rw [compl_Ioi,←hn,←integral_add hf.integrableOn hf.comp_neg.integrableOn] at h
  exact h.symm

/-- A literal positive-supported full-real density has the corresponding half-line integral. -/
lemma supported_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ→E) (hz : ∀ t,t≤0→f t=0) :
    (∫ t : ℝ,f t)=∫ t in Ioi (0:ℝ),f t := by
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [] with t ht
  exact hz t (le_of_not_gt ht)

/-- A full-minus-selected residual folds the selected term from both halves. -/
lemma residual_fold (F G : ℝ→ℂ) (c : ℂ) (hF : Integrable F) (hG : Integrable G)
    (hzero : ∀ t,t≤0→F t=0) :
    (∫ t : ℝ,F t-c*G t)=∫ t in Ioi (0:ℝ),F t-c*(G t+G (-t)) := by
  have hi : Integrable (fun t=>c*(G t+G (-t))) := (hG.add hG.comp_neg).const_mul c
  rw [integral_sub hF (hG.const_mul c),integral_const_mul,
    supported_integral F hzero,integral_fold G hG,
    integral_sub hF.integrableOn hi.integrableOn,integral_const_mul]

end DirichletWeylBound.PositiveHalfLineFold
