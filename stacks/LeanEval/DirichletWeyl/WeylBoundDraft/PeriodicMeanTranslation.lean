module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicMeanTranslation
open MeasureTheory

/-- A genuine period-one complex function retains integrability under arbitrary horizontal shifts. -/
theorem integrable {f : ℝ → ℂ} (hp : Function.Periodic f 1)
    (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) (a : ℝ) :
    IntegrableOn (fun x => f (x+a)) (Set.Ico (0:ℝ) 1) := by
  have hi : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).mpr hf
  have hh := (hp.intervalIntegrable₀ (by norm_num) hi a (1+a)).comp_add_right a
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
  simpa only [sub_self,add_sub_cancel_right] using hh

/-- The actual unit-interval mean of a periodic complex function is translation invariant. -/
theorem integral {f : ℝ → ℂ} (hp : Function.Periodic f 1) (a : ℝ) :
    (∫ x in Set.Ico (0:ℝ) 1, f (x+a)) = ∫ x in Set.Ico (0:ℝ) 1, f x := by
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add,add_comm 1 a] using hp.intervalIntegral_add_eq a 0

end DirichletWeylBound.PeriodicMeanTranslation
