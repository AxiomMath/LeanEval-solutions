module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogSchwartzSeed
open Real MeasureTheory Set
open scoped SchwartzMap

/-- The original seed associated to a logarithmic profile. -/
def seed (F : ℝ → ℂ) (y : ℝ) : ℂ := (sqrt y : ℂ) * F (log y)

lemma measurable {F : ℝ→ℂ} (hF : Measurable F) : Measurable (seed F) := by
  unfold seed
  exact (Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable).mul
    (hF.comp Real.measurable_log)

lemma continuousOn {F : ℝ→ℂ} (hF : Continuous F) : ContinuousOn (seed F) (Ioi 0) := by
  apply (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn.mul
  exact hF.comp_continuousOn (Real.continuousOn_log.mono (by intro y hy; exact ne_of_gt hy))

/-- Every Schwartz function supplies each polynomial envelope, with no decay premise. -/
lemma polynomial_envelope (F : 𝓢(ℝ,ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀r : ℝ, (1+|r|)^k * ‖F r‖≤C := by
  let C : ℝ := 2^k * (Finset.Iic (k,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F
  have h (r : ℝ) : (1+|r|)^k * ‖F r‖≤C := by
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(k,0)) le_rfl le_rfl F r
  refine ⟨C,?_,h⟩
  exact le_trans (by positivity) (h 0)

end DirichletWeylBound.LogSchwartzSeed
