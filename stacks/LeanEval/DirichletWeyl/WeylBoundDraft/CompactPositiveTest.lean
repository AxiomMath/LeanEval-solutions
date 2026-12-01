module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import LeanEval.DirichletWeyl.WeylBoundDraft.WeakInterval

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactPositiveTest
open Set MeasureTheory
open scoped Topology ContDiff

/-- Real smooth test functions compactly supported at strictly positive heights. -/
@[expose] def Good (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi (0:ℝ)

/-- A positive compact test has support strictly inside a finite positive interval. -/
theorem exists_interval {f : ℝ → ℝ} (hf : Good f) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport f ⊆ Ioo a b := by
  rcases (tsupport f).eq_empty_or_nonempty with he | hn
  · exact ⟨1, 2, by norm_num, by norm_num, by simp [he]⟩
  obtain ⟨l, hl, hlow⟩ := hf.2.1.isCompact.exists_isLeast hn
  obtain ⟨u, hu, hupp⟩ := hf.2.1.isCompact.exists_isGreatest hn
  have hlp : 0 < l := hf.2.2 hl
  refine ⟨l/2, u+1, by linarith, by linarith [hlow hu], ?_⟩
  intro x hx
  exact ⟨by linarith [hlow hx], by linarith [hupp hx]⟩

/-- The compact primitive retains strict positive support. -/
theorem exists_primitive {f : ℝ → ℝ} (hf : Good f) (hi : ∫ x, f x = 0) :
    ∃ g : ℝ → ℝ, Good g ∧ ∀ x, deriv g x = f x := by
  obtain ⟨a,b,ha,hab,hs⟩ := exists_interval hf
  obtain ⟨g,hg,hgc,hgs,hgd⟩ := WeakInterval.exists_antideriv_of_zero_integral
    hab hf.1 hf.2.1 hs hi
  exact ⟨g, ⟨hg,hgc,fun x hx => lt_trans ha (hgs hx).1⟩, hgd⟩

/-- Division by a power of height is globally smooth for these compact tests. -/
theorem div_pow_good {f : ℝ → ℝ} (hf : Good f) (n : ℕ) :
    Good (fun x => f x / x^n) := by
  have hs : tsupport (fun x => f x / x^n) ⊆ tsupport f := by
    simpa only [div_eq_mul_inv] using
      (tsupport_mul_subset_left (f := f) (g := fun x => (x^n)⁻¹))
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),
    hf.2.1.isCompact.of_isClosed_subset isClosed_closure hs, hs.trans hf.2.2⟩
  by_cases hx : x = 0
  · subst x
    have h0 : (0:ℝ) ∉ tsupport f := fun h => (lt_irrefl (0:ℝ)) (show (0:ℝ) < 0 from hf.2.2 h)
    have he : f =ᶠ[𝓝 (0:ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp h0
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    simp [hx]
  · exact hf.1.contDiffAt.div (contDiffAt_id.pow n) (pow_ne_zero n hx)

/-- Multiplication by a polynomial height weight preserves compact positive tests. -/
theorem pow_mul_good {f : ℝ → ℝ} (hf : Good f) (n : ℕ) :
    Good (fun x => x^n * f x) := by
  exact ⟨(contDiff_id.pow n).mul hf.1, hf.2.1.mul_left,
    tsupport_mul_subset_right.trans hf.2.2⟩

end DirichletWeylBound.CompactPositiveTest
