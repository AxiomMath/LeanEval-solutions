module
import LeanEval.DirichletWeyl.WeylBoundDraft.QuasiPeriodicZeroMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FinitePeriodicZeroMean
open MeasureTheory

/-- A finite weighted sum of integer-period zero-mean functions has zero mean over a positive common period. -/
theorem exists_common {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ) (c : ι → ℂ)
    (h : ∀ i, ∃ k : ℕ, 0 < k ∧ Function.Periodic (f i) (k:ℝ) ∧
      (∀ a b, IntervalIntegrable (f i) volume a b) ∧ (∫ x in (0:ℝ)..(k:ℝ), f i x) = 0) :
    ∃ N : ℕ, 0 < N ∧ (∀ a b, IntervalIntegrable (fun x => ∑ i, c i*f i x) volume a b) ∧
      (∫ x in (0:ℝ)..(N:ℝ), ∑ i, c i*f i x) = 0 := by
  classical
  choose k hk hp hi hz using h
  let N : ℕ := ∏ i, k i
  have hN : 0 < N := Finset.prod_pos (fun i _ => hk i)
  refine ⟨N,hN,fun a b => ?_,?_⟩
  · have := IntervalIntegrable.sum Finset.univ (fun i _ => (hi i a b).const_mul (c i))
    have e : (fun x => ∑ i, c i*f i x) = ∑ i, fun x => c i * f i x := by
      funext x
      simp only [Finset.sum_apply]
    rw [e]
    exact this
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i 0 N).const_mul (c i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [intervalIntegral.integral_const_mul]
  have hd : k i ∣ N := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
  obtain ⟨m,hm⟩ := hd
  have he : (N:ℝ) = 0+(m:ℝ)*(k i:ℝ) := by rw [hm]; push_cast; ring
  rw [he,QuasiPeriodicZeroMean.integral_nat_mul_zero (hp i) (hi i) (hz i),mul_zero]

/-- A genuinely period-one sum with zero mean over a positive integer period has zero unit mean. -/
theorem unit_mean {f : ℝ → ℂ} (hp : Function.Periodic f 1)
    (hi : ∀ a b, IntervalIntegrable f volume a b) {N : ℕ} (hN : 0 < N)
    (hz : (∫ x in (0:ℝ)..(N:ℝ), f x) = 0) : (∫ x in (0:ℝ)..1, f x) = 0 := by
  have hh := hp.intervalIntegral_add_zsmul_eq (N:ℤ) 0 hi
  have he : (N:ℂ)*(∫ x in (0:ℝ)..1, f x) = 0 := by
    simpa only [zero_add,mul_one,Int.cast_natCast,zsmul_eq_mul,hz] using hh.symm
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hN.ne')

/-- The integrable unit mean of a finite weighted sum vanishes when its actual automorphy gives period one. -/
theorem weighted_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ) (c : ι → ℂ)
    (h : ∀ i, ∃ k : ℕ, 0 < k ∧ Function.Periodic (f i) (k:ℝ) ∧
      (∀ a b, IntervalIntegrable (f i) volume a b) ∧ (∫ x in (0:ℝ)..(k:ℝ), f i x) = 0)
    (hp : Function.Periodic (fun x => ∑ i, c i*f i x) 1) :
    IntegrableOn (fun x => ∑ i, c i*f i x) (Set.Ico (0:ℝ) 1) ∧
      (∫ x in Set.Ico (0:ℝ) 1, ∑ i, c i*f i x) = 0 := by
  obtain ⟨N,hN,hi,hz⟩ := exists_common f c h
  refine ⟨(intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).mp (hi 0 1),?_⟩
  have hh := unit_mean hp hi hN hz
  rwa [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← integral_Ico_eq_integral_Ioc] at hh

end DirichletWeylBound.FinitePeriodicZeroMean
