module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.DyadicPartition

open Set
open scoped ContDiff

/-- Smooth decreasing cutoff: one up to one, zero from two onward. -/
def cutoff (x : ℝ) : ℝ := Real.smoothTransition (2-x)

def window (x : ℝ) : ℝ := cutoff x - cutoff (2*x)

def piece (n : ℕ) (x : ℝ) : ℝ := window (x/(2 : ℝ)^n)

theorem cutoff_one {x : ℝ} (hx : x ≤ 1) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_zero {x : ℝ} (hx : 2 ≤ x) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem window_zero_left {x : ℝ} (hx : x ≤ 1/2) : window x = 0 := by
  rw [window, cutoff_one (by linarith), cutoff_one (by linarith), sub_self]

theorem window_zero_right {x : ℝ} (hx : 2 ≤ x) : window x = 0 := by
  rw [window, cutoff_zero hx, cutoff_zero (by linarith), sub_self]

theorem window_nonneg (x : ℝ) : 0 ≤ window x := by
  by_cases hx : x ≤ 1/2
  · rw [window_zero_left hx]
  · unfold window cutoff
    exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem window_le_one (x : ℝ) : window x ≤ 1 := by
  unfold window cutoff
  linarith [Real.smoothTransition.le_one (2-x), Real.smoothTransition.nonneg (2-2*x)]

theorem contDiff_window : ContDiff ℝ ∞ window := by
  unfold window cutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem support_window : Function.support window ⊆ Icc (1/2) 2 := by
  intro x hx
  constructor
  · by_contra h; exact hx (window_zero_left (le_of_not_ge h))
  · by_contra h; exact hx (window_zero_right (le_of_not_ge h))

theorem hasCompactSupport_window : HasCompactSupport window :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_window

theorem contDiff_piece (n : ℕ) : ContDiff ℝ ∞ (piece n) :=
  contDiff_window.comp (by fun_prop)

theorem piece_nonneg (n : ℕ) (x : ℝ) : 0 ≤ piece n x := window_nonneg _

/-- Each scale is localized to a fixed-width dyadic annulus. -/
theorem piece_support (n : ℕ) (x : ℝ) (hx : piece n x ≠ 0) :
    (2 : ℝ)^n/2 ≤ x ∧ x ≤ 2*(2 : ℝ)^n := by
  have h := support_window (show x/(2 : ℝ)^n ∈ Function.support window from hx)
  have hp : (0 : ℝ) < 2^n := by positivity
  constructor
  · have := (le_div_iff₀ hp).mp h.1; linarith
  · exact (div_le_iff₀ hp).mp h.2

theorem piece_eq_difference (n : ℕ) (x : ℝ) :
    piece n x = cutoff (2*x/(2 : ℝ)^(n+1)) - cutoff (2*x/(2 : ℝ)^n) := by
  have he : 2*x/(2 : ℝ)^(n+1) = x/(2 : ℝ)^n := by rw [pow_succ]; field_simp
  rw [he, piece, window]
  congr 2
  ring

/-- Exact finite telescoping, prior to passing to the sum over scales. -/
theorem sum_range_piece (N : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.range N, piece n x = cutoff (2*x/(2 : ℝ)^N) - cutoff (2*x) := by
  simp_rw [piece_eq_difference]
  simpa using Finset.sum_range_sub (fun n => cutoff (2*x/(2 : ℝ)^n)) N

theorem piece_zero_of_scale (n : ℕ) (x : ℝ) (hx : 2*x ≤ (2 : ℝ)^n) : piece n x = 0 := by
  apply window_zero_left
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^n)).mpr
  linarith

/-- Only finitely many nonnegative dyadic scales contribute at any fixed x. -/
theorem finite_support_piece (x : ℝ) : (Function.support (fun n => piece n x)).Finite := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (2*x) (by norm_num : (1 : ℝ) < 2)
  apply (Finset.finite_toSet (Finset.range N)).subset
  intro n hn
  by_contra h
  have hNn : N ≤ n := by simpa using h
  exact hn (piece_zero_of_scale n x (hN.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hNn)))

theorem summable_piece (x : ℝ) : Summable (fun n => piece n x) :=
  summable_of_hasFiniteSupport (finite_support_piece x)

/-- Genuine smooth dyadic partition of unity on every positive integer's range. -/
theorem tsum_piece {x : ℝ} (hx : 1 ≤ x) : ∑' n : ℕ, piece n x = 1 := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (2*x) (by norm_num : (1 : ℝ) < 2)
  have he : (∑' n : ℕ, piece n x) = ∑ n ∈ Finset.range N, piece n x := by
    apply tsum_eq_sum
    intro n hn
    have hNn : N ≤ n := by simpa using hn
    exact piece_zero_of_scale n x (hN.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hNn))
  rw [he, sum_range_piece, cutoff_zero (x := 2*x) (by linarith), sub_zero]
  exact cutoff_one ((div_le_one (by positivity : (0 : ℝ) < 2^N)).mpr hN.le)

end DirichletWeylBound.DyadicPartition
