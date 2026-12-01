module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitIntervalFourier

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicReflection
open MeasureTheory CuspFourierPhase

/-- Reflection preserves genuine integrability for a periodic unit-interval function. -/
lemma integrable {f : ℝ → ℂ} (hp : Function.Periodic f 1)
    (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) :
    IntegrableOn (fun x => f (-x)) (Set.Ico (0:ℝ) 1) := by
  have hi : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).mpr hf
  have hh := (IntervalIntegrable.iff_comp_neg (f := f) (a := 0) (b := -1)).mp
    (hp.intervalIntegrable₀ (by norm_num) hi 0 (-1))
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
  simpa only [neg_zero,neg_neg] using hh

/-- The true periodic unit-interval integral is reflection invariant. -/
lemma integral {f : ℝ → ℂ} (hp : Function.Periodic f 1) :
    (∫ x in Set.Ico (0:ℝ) 1, f (-x)) = ∫ x in Set.Ico (0:ℝ) 1, f x := by
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),intervalIntegral.integral_comp_neg]
  simpa using hp.intervalIntegral_add_eq (-1) 0

lemma phase_neg_argument (n : ℤ) (x : ℝ) : phase n (-x)=phase (-n) x := by
  simp [phase,frequency,mul_neg,neg_mul]

/-- The actual negative-phase Fourier coefficient changes index under reflection. -/
lemma coeff {f : ℝ → ℂ} (hp : Function.Periodic f 1) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x => f (-x)) n=UnitIntervalFourier.coeff f (-n) := by
  have hh := integral ((periodic n).mul hp)
  simpa only [UnitIntervalFourier.coeff,Pi.mul_apply,phase_neg_argument,neg_neg] using hh

end DirichletWeylBound.PeriodicReflection
