module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicInverseTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveTestSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LogarithmicTestProfiles
open MeasureTheory Set LogarithmicL2Functions LogarithmicInverseTests
open scoped ContDiff

/-- Remove the extra height factor in the original density-cancelled test. -/
def weighted (g : ℝ → ℝ) (r : ℝ) : ℂ := (Real.exp (-r):ℂ)*(g r:ℂ)

def seed (g : ℝ → ℝ) (y : ℝ) : ℝ := (unlift (weighted g) y).re

lemma weighted_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (weighted g) :=
  (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_id.neg)).mul
    (Complex.ofRealCLM.contDiff.comp hg)

lemma weighted_support {g : ℝ → ℝ} {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    Function.support (weighted g) ⊆ Icc a b := by
  intro r hr
  apply hs
  intro hz
  exact hr (by simp [weighted, hz])

lemma seed_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : ContDiff ℝ ∞ (seed g) :=
  Complex.reCLM.contDiff.comp (contDiff_unlift (weighted_smooth hg) (weighted_support hs))

lemma seed_support {g : ℝ → ℝ} {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    Function.support (seed g) ⊆ Icc (Real.exp a) (Real.exp b) := by
  intro y hy
  apply support_unlift (weighted_support hs)
  intro hz
  exact hy (by simp [seed, hz])

/-- A real smooth compact logarithmic test supplies an actual original positive-height test. -/
def test (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) : PositiveTestSpace.space :=
  ⟨seed g, seed_smooth hg hs,
    HasCompactSupport.intro isCompact_Icc (fun y hy => by
      by_contra hn
      exact hy (seed_support hs hn)), fun y hy =>
    (Real.exp_pos a).trans_le ((closure_minimal (seed_support hs) isClosed_Icc) hy).1⟩

/-- The construction cancels both genuine half-density and original extra height factor. -/
lemma lift_height_seed (g : ℝ → ℝ) :
    lift (fun y : ℝ => (y:ℂ)*(seed g y:ℂ)) = fun r => (g r:ℂ) := by
  funext r
  simp only [lift, seed, unlift_pos _ (Real.exp_pos r), lower, weighted,
    Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos r), Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  change (Real.exp (r/2):ℂ) * ((Real.exp r:ℂ) *
    ((Real.exp (r*(-1/2)) * (Real.exp (-r) * g r):ℝ):ℂ)) = (g r:ℂ)
  simp only [Complex.ofReal_mul]
  have hw : Real.exp (r/2) * Real.exp r * Real.exp (r*(-1/2)) * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have he : r / 2 + r + r * (-1 / 2) + -r = 0 := by ring
    simp [he]
  have hwc := congrArg (fun x : ℝ => (x:ℂ)) hw
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at hwc
  calc
    _ = ((Real.exp (r/2):ℂ)*(Real.exp r:ℂ)*(Real.exp (r*(-1/2)):ℂ)*
        (Real.exp (-r):ℂ)) * (g r:ℂ) := by ring
    _ = _ := by rw [hwc, one_mul]

lemma compact_bounds {F : Type*} [Zero F] {g : ℝ → F} (hc : HasCompactSupport g) :
    ∃ a b : ℝ, Function.support g ⊆ Icc a b := by
  obtain ⟨a, ha⟩ := hc.isCompact.bddBelow
  obtain ⟨b, hb⟩ := hc.isCompact.bddAbove
  exact ⟨a,b,fun y hy => ⟨ha (subset_tsupport g hy), hb (subset_tsupport g hy)⟩⟩

end DirichletWeylBound.LogarithmicTestProfiles
