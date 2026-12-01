module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicL2Unitary
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LogarithmicL2Tests
open MeasureTheory Set LogarithmicL2Functions
open scoped ContDiff

lemma continuous_lift {f : ℝ → ℂ} (hf : Continuous f) : Continuous (lift f) := by
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_id.div_const 2))).mul (hf.comp Real.continuous_exp)

lemma contDiff_lift {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lift f) := by
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
    (contDiff_id.div_const 2))).mul (hf.comp Real.contDiff_exp)

/-- Positive compact support becomes literal bounded logarithmic support. -/
lemma support_lift {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Icc a b) :
    Function.support (lift f) ⊆ Icc (Real.log a) (Real.log b) := by
  intro r hr
  have he : f (Real.exp r) ≠ 0 := by
    intro hz
    exact hr (by simp [lift, hz])
  have hb := hs he
  constructor
  · simpa using Real.log_le_log ha hb.1
  · simpa using Real.log_le_log (Real.exp_pos r) hb.2

lemma compact_lift (f : PositiveComplexL2Tests.space) : HasCompactSupport (lift f.val) := by
  apply HasCompactSupport.intro isCompact_Icc
  intro r hr
  by_contra hn
  exact hr (support_lift (PositiveComplexL2Tests.lower_pos f)
    (PositiveComplexL2Tests.support_bounds f) hn)

/-- The normalized lift of an original compact test is its actual logarithmic L² class. -/
lemma class_eq (f : PositiveComplexL2Tests.space) :
    LogarithmicL2Unitary.equiv (PositiveComplexL2Tests.toLp f) =
      ((continuous_lift (PositiveComplexL2Tests.continuous f)).memLp_of_hasCompactSupport
        (compact_lift f) (p := 2)).toLp (lift f.val) := by
  rw [LogarithmicL2Unitary.equiv_test]

end DirichletWeylBound.LogarithmicL2Tests
