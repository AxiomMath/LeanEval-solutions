module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace DirichletWeylBound.SchwartzL2Dominated

/-- Pointwise dominated convergence gives convergence of the genuine Schwartz L² classes. -/
theorem tendsto_toLp (f : ℕ → SchwartzMap ℝ ℂ) (g : SchwartzMap ℝ ℂ)
    (A : ℝ → ℝ) (hA : MemLp A 2 volume)
    (hb : ∀ n x, ‖f n x‖≤A x)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 (g.toLp 2 volume)) := by
  have hi : Integrable (fun x => (A x+‖g x‖)^2) volume :=
    (hA.add (g.memLp 2 volume).norm).integrable_sq
  have hbound : ∀ n, ∀ᵐ x ∂volume, ‖‖f n x-g x‖^2‖≤(A x+‖g x‖)^2 := by
    intro n
    exact ae_of_all volume (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le (f n x) (g x)).trans (by linarith [hb n x])) 2)
  have hpoint : ∀ᵐ x ∂volume, Tendsto (fun n => ‖f n x-g x‖^2) atTop (𝓝 (0 : ℝ)) :=
    ae_of_all volume (fun x => by
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ)≠0)] using
        ((ht x).sub (tendsto_const_nhds (x := g x))).norm.pow 2)
  have hd : Tendsto (fun n => ∫ x : ℝ, ‖f n x-g x‖^2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun n x => ‖f n x-g x‖^2) (f := fun _ : ℝ => (0 : ℝ))
      (fun x => (A x+‖g x‖)^2)
      (fun n => ((f n).continuous.sub g.continuous).norm.pow 2 |>.aestronglyMeasurable)
      hi hbound hpoint
  have he (n : ℕ) : ‖(f n).toLp 2 volume-g.toLp 2 volume‖^2 =
      ∫ x : ℝ, ‖f n x-g x‖^2 := by
    rw [← L2MassControl.integral_sq_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((f n).toLp 2 volume) (g.toLp 2 volume),
      (f n).coeFn_toLp 2 volume,g.coeFn_toLp 2 volume] with x hx hf hg
    simp only [hx,Pi.sub_apply,hf,hg]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [← he] at hd
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hd.sqrt

end DirichletWeylBound.SchwartzL2Dominated
