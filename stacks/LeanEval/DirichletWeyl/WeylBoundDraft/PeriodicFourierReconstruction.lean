module
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitIntervalFourier

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicFourierReconstruction
open MeasureTheory CuspFourierPhase

/-- A continuous periodic function equals its absolutely convergent literal Fourier series. -/
theorem hasSum {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (hs : Summable (UnitIntervalFourier.coeff f)) (x : ℝ) :
    HasSum (fun n : ℤ => UnitIntervalFourier.coeff f n*phase n x) (f x) := by
  let : Fact ((0:ℝ)<1) := ⟨by norm_num⟩
  let g : C(AddCircle (1:ℝ),ℂ) := ⟨hp.lift,continuous_coinduced_dom.mpr hf⟩
  have hg (n : ℤ) : fourierCoeff g n=UnitIntervalFourier.coeff f n := by
    rw [UnitIntervalFourier.coeff_eq_fourierCoeffOn,fourierCoeffOn_eq_integral,
      fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [g,ContinuousMap.coe_mk,Function.Periodic.lift_coe,zero_add,sub_zero]
    simp only [fourier_coe_apply,sub_zero]
  have hsum : Summable (fourierCoeff g) := by
    have he : fourierCoeff g = UnitIntervalFourier.coeff f := funext hg
    rw [he]; exact hs
  have hgx : g (x : AddCircle (1:ℝ))=f x := Function.Periodic.lift_coe hp x
  simpa only [hg,smul_eq_mul,← UnitIntervalFourier.phase_eq_fourier,hgx] using
    has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (1:ℝ))

/-- Actual Fourier uniqueness for continuous periodic functions, including the all-zero branch. -/
theorem eq_zero {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (hz : ∀ n : ℤ, UnitIntervalFourier.coeff f n=0) : f=0 := by
  have hs : Summable (UnitIntervalFourier.coeff f) := by simp only [funext hz]; exact summable_zero
  funext x
  have h := (hasSum hf hp hs x).tsum_eq
  simpa only [hz,zero_mul,tsum_zero,Pi.zero_apply] using h.symm

end DirichletWeylBound.PeriodicFourierReconstruction
