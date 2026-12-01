module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.QuasiPeriodicZeroMean
open MeasureTheory

/-- Iterating the genuine unit-shift multiplier. -/
theorem add_nat {f : ℝ → ℂ} {μ : ℂ} (hq : ∀ x, f (x+1) = μ*f x) (n : ℕ) (x : ℝ) :
    f (x+n) = μ^n*f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,← add_assoc,hq,ih,pow_succ',mul_assoc]

/-- A finite-order unit-shift multiplier gives a genuine integer period. -/
theorem periodic {f : ℝ → ℂ} {μ : ℂ} (hq : ∀ x, f (x+1) = μ*f x)
    (k : ℕ) (hk : μ^k = 1) : Function.Periodic f (k:ℝ) := by
  intro x
  simpa only [hk,one_mul] using add_nat hq k x

/-- Unit norm of the true multiplier makes the norm genuinely period one. -/
theorem periodic_norm {f : ℝ → ℂ} {μ : ℂ} (hq : ∀ x, f (x+1) = μ*f x)
    (hμ : ‖μ‖ = 1) : Function.Periodic (fun x => ‖f x‖) 1 := by
  intro x
  change ‖f (x+1)‖ = ‖f x‖
  rw [hq,norm_mul,hμ,one_mul]

/-- Unit-period L1 and genuine unitary quasiperiodicity imply L1 on every finite interval. -/
theorem intervalIntegrable {f : ℝ → ℂ} {μ : ℂ} (hq : ∀ x, f (x+1) = μ*f x)
    (hμ : ‖μ‖ = 1) (hf : Measurable f) (hi : IntegrableOn f (Set.Ico (0:ℝ) 1))
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  have h0 : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).mpr hi
  apply (IntervalIntegrable.intervalIntegrable_norm_iff hf.aestronglyMeasurable).mp
  exact (periodic_norm hq hμ).intervalIntegrable₀ (by norm_num) h0.norm a b

/-- Nontrivial finite-order multipliers force the mean over their actual full period to vanish. -/
theorem nontrivial_integral_zero {f : ℝ → ℂ} {μ : ℂ}
    (hq : ∀ x, f (x+1) = μ*f x) (hμ : μ ≠ 1) (k : ℕ) (hk : μ^k = 1) :
    (∫ x in (0:ℝ)..(k:ℝ), f x) = 0 := by
  have hp := periodic hq k hk
  have hh : μ * (∫ x in (0:ℝ)..(k:ℝ), f x) = ∫ x in (0:ℝ)..(k:ℝ), f x := by
    calc
      _ = ∫ x in (0:ℝ)..(k:ℝ), f (x+1) := by simp_rw [hq]; rw [intervalIntegral.integral_const_mul]
      _ = ∫ x in (1:ℝ)..(k:ℝ)+1, f x := by rw [intervalIntegral.integral_comp_add_right]; simp
      _ = ∫ x in (0:ℝ)..(k:ℝ), f x := by
        simpa only [zero_add,add_comm 1 (k:ℝ)] using hp.intervalIntegral_add_eq 1 0
  have hz : (μ-1)*(∫ x in (0:ℝ)..(k:ℝ), f x) = 0 := by rw [sub_mul,one_mul,hh,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hμ)

/-- Every translate of every positive integral multiple of a genuine zero-mean period has mean zero. -/
theorem integral_nat_mul_zero {f : ℝ → ℂ} {T : ℝ} (hp : Function.Periodic f T)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (hz : (∫ x in (0:ℝ)..T, f x) = 0)
    (n : ℕ) (a : ℝ) : (∫ x in a..a+n*T, f x) = 0 := by
  have hh := hp.intervalIntegral_add_zsmul_eq (n:ℤ) a hi
  rw [hp.intervalIntegral_add_eq a 0] at hh
  simpa only [zero_add,hz,smul_zero,Int.cast_natCast,zsmul_eq_mul] using hh

end DirichletWeylBound.QuasiPeriodicZeroMean
