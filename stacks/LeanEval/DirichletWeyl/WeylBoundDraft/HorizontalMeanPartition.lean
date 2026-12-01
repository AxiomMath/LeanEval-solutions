module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HorizontalMeanPartition
open MeasureTheory Filter
open scoped Topology ContDiff

/-- A concrete smooth horizontal partition supported on two adjacent unit intervals. -/
def cutoff (x : ℝ) : ℝ := Real.smoothTransition x - Real.smoothTransition (x-1)

theorem smooth_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem cutoff_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : cutoff x = 0 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos hx,
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem cutoff_eq_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) : cutoff x = 0 := by
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem support_cutoff : tsupport cutoff ⊆ Set.Icc (0:ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change cutoff x ≠ 0 at hx
  constructor
  · by_contra hn
    exact hx (cutoff_eq_zero_of_nonpos (le_of_not_ge hn))
  · by_contra hn
    exact hx (cutoff_eq_zero_of_two_le (le_of_not_ge hn))

theorem compact_cutoff : HasCompactSupport cutoff :=
  isCompact_Icc.of_isClosed_subset isClosed_closure support_cutoff

/-- Exact sum-one identity on the entire closed unit interval. -/
theorem cutoff_add_one {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    cutoff x + cutoff (x+1) = 1 := by
  simp only [cutoff]
  rw [Real.smoothTransition.zero_of_nonpos (x := x-1) (by linarith [hx.2]),
    Real.smoothTransition.one_of_one_le (x := x+1) (by linarith [hx.1])]
  rw [show x+1-1=x by ring]
  ring

/-- The same partition cancels the horizontal second derivative on the open unit interval. -/
theorem second_add_one {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    deriv (deriv cutoff) x + deriv (deriv cutoff) (x+1) = 0 := by
  have he : (fun t => cutoff t + cutoff (t+1)) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact cutoff_add_one ⟨ht.1.le,ht.2.le⟩
  have hd (t : ℝ) : HasDerivAt cutoff (deriv cutoff t) t :=
    (smooth_cutoff.differentiable (by simp) t).hasDerivAt
  have hdd (t : ℝ) : HasDerivAt (deriv cutoff) (deriv (deriv cutoff) t) t :=
    ((smooth_cutoff.of_le (by simp) : ContDiff ℝ 2 cutoff).differentiable_deriv_two t).hasDerivAt
  have h1 : deriv (fun t => cutoff t + cutoff (t+1)) =
      fun t => deriv cutoff t + deriv cutoff (t+1) := by
    funext t
    simpa only [mul_one, Pi.add_def, Function.comp_def, id_eq] using ((hd t).add ((hd (t+1)).comp t ((hasDerivAt_id t).add_const 1))).deriv
  have h2 := he.deriv.deriv.eq_of_nhds
  rw [h1] at h2
  have h3 := ((hdd x).add ((hdd (x+1)).comp x ((hasDerivAt_id x).add_const 1))).deriv
  have hzero : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := funext (fun t => deriv_const t 1)
  rw [hzero, deriv_const] at h2
  simpa only [one_mul, mul_one] using h3.symm.trans h2

end DirichletWeylBound.HorizontalMeanPartition
