module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPositiveTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveWeakInterval

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimitiveWeakEquation
open Set MeasureTheory CompactPositiveTest PositivePrimitive
open scoped ContDiff

theorem derivative_good {φ : ℝ → ℝ} (hφ : Good φ) : Good (deriv φ) :=
  ⟨by simpa using hφ.1.deriv', hφ.2.1.deriv, tsupport_deriv_subset.trans hφ.2.2⟩

/-- Every actual positive compact test fits a positive interval containing the common anchor one. -/
theorem exists_interval_anchor {φ : ℝ → ℝ} (hφ : Good φ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ (1:ℝ) ∈ uIcc a b ∧ tsupport φ ⊆ Ioo a b := by
  obtain ⟨a,b,ha,hab,hs⟩ := CompactPositiveTest.exists_interval hφ
  refine ⟨min a (1/2),max b 2,lt_min ha (by norm_num),?_,?_,?_⟩
  · linarith [min_le_right a (1/2:ℝ),le_max_right b (2:ℝ)]
  · rw [uIcc_of_le (by linarith [min_le_right a (1/2:ℝ),le_max_right b (2:ℝ)])]
    exact ⟨by linarith [min_le_right a (1/2:ℝ)],by linarith [le_max_right b (2:ℝ)]⟩
  · exact hs.trans (fun x hx => ⟨lt_of_le_of_lt (min_le_left _ _) hx.1,
      lt_of_lt_of_le hx.2 (le_max_left _ _)⟩)

/-- The literal primitive of a locally integrable complex function has the expected weak derivative. -/
theorem first {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Good φ) :
    (∫ x, deriv φ x • primitive g x) = -(∫ x, φ x • g x) := by
  obtain ⟨a,b,ha,hab,h1,hs⟩ := exists_interval_anchor hφ
  have hb : 0 < b := lt_trans ha hab
  have hL : Function.support (fun x => deriv φ x • primitive g x) ⊆ Ioc a b := by
    intro x hx
    apply Ioo_subset_Ioc_self (hs (tsupport_deriv_subset (subset_tsupport (deriv φ) ?_)))
    intro h
    exact hx (by simp [h])
  have hR : Function.support (fun x => φ x • g x) ⊆ Ioc a b := by
    intro x hx
    apply Ioo_subset_Ioc_self (hs (subset_tsupport φ ?_))
    intro h
    exact hx (by simp [h])
  have h := PrimitiveWeakInterval.complex_ibp hab h1 (intervalIntegrable hg ha hb) hφ.1 hs
  change (∫ x in a..b, deriv φ x • primitive g x) = -(∫ x in a..b, φ x • g x) at h
  rw [intervalIntegral.integral_eq_integral_of_support_subset hL,
    intervalIntegral.integral_eq_integral_of_support_subset hR] at h
  exact h

/-- Genuine second weak derivative of the literal double primitive, with no regularity premise. -/
theorem second {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Good φ) :
    (∫ x, deriv (deriv φ) x • primitive (primitive g) x) = ∫ x, φ x • g x := by
  rw [first (PositivePrimitive.locallyIntegrableOn hg) (derivative_good hφ), first hg hφ, neg_neg]

end DirichletWeylBound.PrimitiveWeakEquation
