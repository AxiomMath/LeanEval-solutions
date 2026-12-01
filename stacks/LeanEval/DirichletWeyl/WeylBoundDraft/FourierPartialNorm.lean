module
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Order.Filter.AtTopBot.Interval

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FourierPartialNorm
open Finset Filter RCLike
open scoped Topology

/-- Exact Pythagoras for a finite orthonormal Fourier projection. -/
theorem error_sq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (x : E) (s : Finset ι) :
    ‖x - ∑ i ∈ s, inner ℂ (v i) x • v i‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 := by
  have h₂ : (∑ i ∈ s, ∑ j ∈ s,
      inner ℂ (v i) x * inner ℂ x (v j) * inner ℂ (v j) (v i)) =
      ∑ k ∈ s, inner ℂ (v k) x * inner ℂ x (v k) := hv.inner_left_right_finset
  have h₃ : ∀ z : ℂ, re (z * (starRingEnd ℂ) z) = ‖z‖ ^ 2 := by
    intro z
    simp only [mul_conj]
    norm_cast
  rw [@norm_sub_sq ℂ, sub_add]
  simp only [@InnerProductSpace.norm_sq_eq_re_inner ℂ E, inner_sum, sum_inner]
  simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
    add_sub_cancel_right, sub_right_inj]
  simp only [map_sum, ← inner_conj_symm x, ← h₃]

/-- Every finite Fourier projection error is dominated by the original squared norm. -/
theorem error_sq_le {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (x : E) (s : Finset ι) :
    ‖x - ∑ i ∈ s, inner ℂ (v i) x • v i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [error_sq hv]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Symmetric integer intervals exhaust the unordered summation filter. -/
theorem symmetric_tendsto :
    Tendsto (fun N : ℕ => Finset.Icc (-(N:ℤ)) (N:ℤ)) atTop atTop := by
  exact tendsto_Icc_neg_atTop_atTop.comp tendsto_natCast_atTop_atTop

/-- Unconditional sums converge along the actual symmetric integer partial sums. -/
theorem symmetric_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {a : ℤ → E} {x : E} (h : HasSum a x) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), a n) atTop (𝓝 x) :=
  h.comp symmetric_tendsto

end DirichletWeylBound.FourierPartialNorm
