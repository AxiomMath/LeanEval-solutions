module

public import Mathlib.NumberTheory.LSeries.Convolution

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.DivisorConvolutionPower
open Complex

/-- Exact redistribution of two complex-power shifts in the existing Dirichlet convolution. -/
theorem common_power (f g : ℕ → ℂ) (v w : ℂ) (n : ℕ) :
    LSeries.convolution (fun n => f n * (n : ℂ)^v) (fun n => g n * (n : ℂ)^w) n =
      (n : ℂ)^v * LSeries.convolution f (fun n => g n * (n : ℂ)^(w-v)) n := by
  rw [LSeries.convolution_def, LSeries.convolution_def]
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hy : (p.2 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).ne'
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  have he : (p.2 : ℂ)^v * (p.2 : ℂ)^(w-v) = (p.2 : ℂ)^w := by
    rw [← cpow_add _ _ hy]
    congr 1
    ring
  calc
    _ = f p.1 * g p.2 * (p.1 : ℂ)^v * (p.2 : ℂ)^w := by ring
    _ = f p.1 * g p.2 * (p.1 : ℂ)^v * ((p.2 : ℂ)^v * (p.2 : ℂ)^(w-v)) := by rw [he]
    _ = _ := by ring
end DirichletWeylBound.DivisorConvolutionPower
