module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Termwise twice differentiation of a series on an open set
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit

/-- A series of `C²` functions on a preconnected open set, with summable bounds on the function and its
first two derivatives, is `C²` there and its second derivative is bounded by the sum of the bounds. -/
theorem contDiffAt_two_tsum {ι : Type*} (f : ι → ℂ → ℂ) {s : Set ℂ} (hs : IsOpen s)
    (hconn : IsPreconnected s) (hf : ∀ n, ContDiffOn ℝ 2 (f n) s) {u0 u1 u2 : ι → ℝ}
    (hu0 : Summable u0) (hu1 : Summable u1) (hu2 : Summable u2)
    (h0 : ∀ n, ∀ ζ ∈ s, ‖f n ζ‖ ≤ u0 n)
    (h1 : ∀ n, ∀ ζ ∈ s, ‖fderiv ℝ (f n) ζ‖ ≤ u1 n)
    (h2 : ∀ n, ∀ ζ ∈ s, ‖fderiv ℝ (fderiv ℝ (f n)) ζ‖ ≤ u2 n) {w : ℂ} (hw : w ∈ s) :
    ContDiffAt ℝ 2 (fun ζ => ∑' n, f n ζ) w ∧
      ‖fderiv ℝ (fderiv ℝ (fun ζ => ∑' n, f n ζ)) w‖ ≤ ∑' n, u2 n := by
  have hca : ∀ n, ∀ x ∈ s, ContDiffAt ℝ 2 (f n) x := fun n x hx =>
    (hf n).contDiffAt (hs.mem_nhds hx)
  have hc1 : ∀ n, ∀ x ∈ s, ContDiffAt ℝ 1 (fderiv ℝ (f n)) x := fun n x hx =>
    (hca n x hx).fderiv_right (m := 1) (by norm_num)
  have hd1 : ∀ n, ∀ x ∈ s, HasFDerivAt (f n) (fderiv ℝ (f n) x) x := fun n x hx =>
    ((hca n x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : ∀ n, ∀ x ∈ s, HasFDerivAt (fderiv ℝ (f n)) (fderiv ℝ (fderiv ℝ (f n)) x) x :=
    fun n x hx => ((hc1 n x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hc0 : ∀ n, ∀ x ∈ s, ContinuousAt (fderiv ℝ (fderiv ℝ (f n))) x := fun n x hx =>
    ((hc1 n x hx).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hs0 : Summable fun n => f n w := Summable.of_norm_bounded hu0 (fun n => h0 n w hw)
  have hs1 : Summable fun n => fderiv ℝ (f n) w :=
    Summable.of_norm_bounded hu1 (fun n => h1 n w hw)
  have hG : ∀ x ∈ s, HasFDerivAt (fun ζ => ∑' n, f n ζ) (∑' n, fderiv ℝ (f n) x) x :=
    fun x hx => hasFDerivAt_tsum_of_isPreconnected hu1 hs hconn hd1 h1 hw hs0 hx
  have hH : ∀ x ∈ s, HasFDerivAt (fun ζ => ∑' n, fderiv ℝ (f n) ζ)
      (∑' n, fderiv ℝ (fderiv ℝ (f n)) x) x :=
    fun x hx => hasFDerivAt_tsum_of_isPreconnected hu2 hs hconn hd2 h2 hw hs1 hx
  have hcont : ContinuousOn (fun ζ => ∑' n, fderiv ℝ (fderiv ℝ (f n)) ζ) s :=
    continuousOn_tsum (fun n x hx => (hc0 n x hx).continuousWithinAt) hu2 h2
  refine ⟨?_, ?_⟩
  · show ContDiffAt ℝ ((1 : ℕ) + 1) _ _
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun ζ => ∑' n, fderiv ℝ (f n) ζ, ⟨s, hs.mem_nhds hw, hG⟩, ?_⟩
    show ContDiffAt ℝ ((0 : ℕ) + 1) _ _
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun ζ => ∑' n, fderiv ℝ (fderiv ℝ (f n)) ζ, ⟨s, hs.mem_nhds hw, hH⟩, ?_⟩
    exact contDiffAt_zero.mpr ⟨s, hs.mem_nhds hw, hcont⟩
  · have hev : fderiv ℝ (fun ζ => ∑' n, f n ζ) =ᶠ[nhds w]
        fun ζ => ∑' n, fderiv ℝ (f n) ζ := by
      filter_upwards [hs.mem_nhds hw] with x hx using (hG x hx).fderiv
    rw [hev.fderiv_eq, (hH w hw).fderiv]
    exact tsum_of_norm_bounded hu2.hasSum (fun n => h2 n w hw)

end DirichletWeylBound.POS.CuspSplit
