module
import LeanEval.DirichletWeyl.WeylBoundDraft.QuasiPeriodicZeroMean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AffinePeriodicZeroMean
open MeasureTheory

/-- A positive dilation preserves AE assertions on the actual positive real axis. -/
theorem ae_mul {P : ℝ → Prop} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), P y) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), P (a*y) := by
  have hm : MeasureTheory.QuasiMeasurePreserving (fun y : ℝ => a*y)
      (volume.restrict (Set.Ioi (0:ℝ))) (volume.restrict (Set.Ioi (0:ℝ))) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').restrict (fun y hy => mul_pos ha hy)
  exact hm.ae h

/-- Affine pullback by a nonzero real scale preserves local interval integrability. -/
theorem intervalIntegrable {f : ℝ → ℂ} (hi : ∀ u v, IntervalIntegrable f volume u v)
    {a : ℝ} (ha : a ≠ 0) (b u v : ℝ) :
    IntervalIntegrable (fun x => f (a*x+b)) volume u v := by
  have hh := ((hi (a*u+b) (a*v+b)).comp_add_right b).comp_mul_left (c := a)
  simpa only [add_sub_cancel_right,mul_div_cancel_left₀ _ ha] using hh

/-- A positive rational slope turns a positive integer period k into period B*k. -/
theorem periodic {f : ℝ → ℂ} {k A B : ℕ} (hB : 0 < B)
    (hp : Function.Periodic f (k:ℝ)) (b : ℝ) :
    Function.Periodic (fun x => f ((A:ℝ)/B*x+b)) ((B*k:ℕ):ℝ) := by
  have hB0 : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  intro x
  have he : (A:ℝ)/B*(x+((B*k:ℕ):ℝ))+b = ((A:ℝ)/B*x+b)+(A:ℝ)*k := by
    push_cast
    field_simp
    ring
  change f _ = f _
  rw [he]
  simpa only [nsmul_eq_mul] using hp.nsmul A ((A:ℝ)/B*x+b)

/-- True affine change of variables preserves zero mean over the actual new common period. -/
theorem integral_zero {f : ℝ → ℂ} {k A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hp : Function.Periodic f (k:ℝ)) (hi : ∀ u v, IntervalIntegrable f volume u v)
    (hz : (∫ x in (0:ℝ)..(k:ℝ), f x) = 0) (b : ℝ) :
    (∫ x in (0:ℝ)..((B*k:ℕ):ℝ), f ((A:ℝ)/B*x+b)) = 0 := by
  have hB0 : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have ha : (A:ℝ)/(B:ℝ) ≠ 0 := div_ne_zero (by exact_mod_cast hA.ne') hB0
  rw [intervalIntegral.integral_comp_mul_add _ ha]
  have he : (A:ℝ)/B*((B*k:ℕ):ℝ)+b = b+(A:ℝ)*k := by
    push_cast
    field_simp
    ring
  rw [mul_zero,zero_add,he,QuasiPeriodicZeroMean.integral_nat_mul_zero hp hi hz,smul_zero]

end DirichletWeylBound.AffinePeriodicZeroMean
