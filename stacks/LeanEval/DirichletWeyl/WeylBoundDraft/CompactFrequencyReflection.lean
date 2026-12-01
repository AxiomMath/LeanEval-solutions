module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactFrequencySeedIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzFrequencyReflection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactFrequencyReflection
open Complex MeasureTheory CompactSmoothL2Tests

/-- Reflection of the original compact angular amplitude. -/
def reflect (a : space) : space :=
  ⟨fun t=>a.val (-t), (smooth a).comp contDiff_neg,
    (compact a).comp_homeomorph (Homeomorph.neg ℝ)⟩

lemma seed_reflect (a : space) : AllCuspCompactFrequency.seed (reflect a)=
    SchwartzFrequencyReflection.reflect (AllCuspCompactFrequency.seed a) := by
  ext u
  rw [SchwartzFrequencyReflection.reflect_apply,CompactFrequencySeedIntegral.seed_eq,
    CompactFrequencySeedIntegral.seed_eq]
  congr 1
  calc
    _=∫v : ℝ,a.val v*Complex.exp (Complex.I*(-v)*u) := by
      rw [←integral_neg_eq_self (fun v : ℝ=>a.val v*Complex.exp (Complex.I*(-v)*u))]
      simp only [Complex.ofReal_neg,neg_neg,reflect]
    _=_ := by
      apply integral_congr_ae
      filter_upwards [] with v
      congr 2
      push_cast
      ring

end DirichletWeylBound.CompactFrequencyReflection
