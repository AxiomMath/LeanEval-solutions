module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicL2Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LogarithmicInverseTests
open MeasureTheory Set Filter LogarithmicL2Functions
open scoped ContDiff Topology

/-- The inverse logarithmic test, extended by zero off the positive axis. -/
def unlift (g : ℝ → ℂ) (y : ℝ) : ℂ := if 0 < y then lower g y else 0

lemma unlift_pos (g : ℝ → ℂ) {y : ℝ} (hy : 0 < y) : unlift g y = lower g y := by
  simp only [unlift, ite_eq_left hy]

lemma unlift_ae (g : ℝ → ℂ) : unlift g =ᵐ[volume.restrict (Ioi 0)] lower g := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact unlift_pos g hy

lemma lift_unlift (g : ℝ → ℂ) : lift (unlift g) = g := by
  funext r
  change (Real.exp (r/2):ℂ) * unlift g (Real.exp r) = _
  rw [unlift_pos g (Real.exp_pos r)]
  exact lift_lower g r

lemma support_unlift {g : ℝ → ℂ} {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) :
    Function.support (unlift g) ⊆ Icc (Real.exp a) (Real.exp b) := by
  intro y hy
  have hp : 0 < y := by
    by_contra hn
    exact hy (by simp [unlift, hn])
  have hg : g (Real.log y) ≠ 0 := by
    intro hz
    exact hy (by simp [unlift, hp, lower, hz])
  have hb := hs hg
  exact ⟨by simpa [Real.exp_log hp] using Real.exp_le_exp.mpr hb.1,
    by simpa [Real.exp_log hp] using Real.exp_le_exp.mpr hb.2⟩

lemma unlift_zero_below {g : ℝ → ℂ} {a b y : ℝ}
    (hs : Function.support g ⊆ Icc a b) (hy : y < Real.exp a) : unlift g y = 0 := by
  by_contra hn
  exact (not_le.mpr hy) (support_unlift hs hn).1

lemma continuous_unlift {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : Continuous (unlift g) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y < Real.exp a
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hy] with z hz
    exact unlift_zero_below hs hz
  · have hp : 0 < y := (Real.exp_pos a).trans_le (le_of_not_gt hy)
    have hlog := Real.continuousAt_log hp.ne'
    have hw : ContinuousAt (fun z : ℝ => ((z ^ (-1/2:ℝ):ℝ):ℂ)) y :=
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_id.rpow_const (Or.inl hp.ne'))
    apply (hw.mul (hg.continuousAt.comp hlog)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hp] with z hz
    exact unlift_pos g hz

lemma contDiff_unlift {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : ContDiff ℝ ∞ (unlift g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y < Real.exp a
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hy] with z hz
    exact unlift_zero_below hs hz
  · have hp : 0 < y := (Real.exp_pos a).trans_le (le_of_not_gt hy)
    have hlog : ContDiffAt ℝ ∞ Real.log y := Real.contDiffAt_log.mpr hp.ne'
    have hw : ContDiffAt ℝ ∞ (fun z : ℝ => ((z ^ (-1/2:ℝ):ℝ):ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y
        (contDiffAt_id.rpow_const_of_ne hp.ne')
    apply (hw.mul (hg.contDiffAt.comp y hlog)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hp] with z hz
    exact unlift_pos g hz

/-- Every continuous compact logarithmic test gives an actual original positive test. -/
def ofLog (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : PositiveComplexL2Tests.space :=
  PositiveComplexL2Tests.ofBounds (unlift g) (continuous_unlift hg hs)
    (Real.exp_pos a) (support_unlift hs)

lemma inverse_class (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) (hm : MemLp g 2 volume) :
    LogarithmicL2Unitary.equiv.symm (hm.toLp g) = PositiveComplexL2Tests.toLp (ofLog g hg hs) := by
  apply Lp.ext
  exact ((LogarithmicL2Unitary.equiv_symm_ae _).trans (ae_lower hm.coeFn_toLp)).trans
    ((PositiveComplexL2Tests.toLp_ae (ofLog g hg hs)).trans (unlift_ae g)).symm

end DirichletWeylBound.LogarithmicInverseTests
