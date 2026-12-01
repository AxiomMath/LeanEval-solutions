module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# NS-e (V3c): the analytic contradiction

`1 + 2 ε Re(u^k) → 0` with `ε ∈ {0,1}`, `|u| = 1` is impossible.
-/

@[expose] public section

open Filter Topology

namespace DirichletWeylBound.CharSum.NoStableLine

theorem re_pow_three_mul {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    (u ^ (3 * k)).re = 4 * (u ^ k).re ^ 3 - 3 * (u ^ k).re := by
  have hw : ‖u ^ k‖ = 1 := by rw [norm_pow, hu, one_pow]
  have h2 : (u ^ k).re * (u ^ k).re + (u ^ k).im * (u ^ k).im = 1 := by
    have := Complex.sq_norm (u ^ k)
    rw [hw, Complex.normSq_apply] at this
    linarith
  have e : u ^ (3 * k) = (u ^ k) ^ 3 := by rw [mul_comm, pow_mul]
  rw [e]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  linear_combination (-3 * (u ^ k).re) * h2

/-- **(NS-e)** `1 + 2 ε Re(u^k)` cannot decay geometrically. -/
theorem false_of_decay (ε u : ℂ) (hε : ε = 0 ∨ ε = 1) (hu : ‖u‖ = 1) (C c : ℝ) (hc0 : 0 ≤ c)
    (hc : c < 1) (h : ∀ k : ℕ, 1 ≤ k → |1 + 2 * (ε * u ^ k).re| ≤ C * c ^ k) : False := by
  have ht : Tendsto (fun k : ℕ => C * c ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).const_mul C
  have hg : Tendsto (fun k : ℕ => 1 + 2 * (ε * u ^ k).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop 1] with k hk
    simpa [Real.norm_eq_abs] using h k hk
  rcases hε with rfl | rfl
  · simp only [zero_mul, Complex.zero_re, mul_zero, add_zero] at hg
    have := tendsto_nhds_unique hg tendsto_const_nhds
    norm_num at this
  · simp only [one_mul] at hg
    have ha : Tendsto (fun k : ℕ => (u ^ k).re) atTop (𝓝 (-1 / 2)) := by
      have := (hg.sub_const 1).div_const 2
      have e : (fun k : ℕ => ((1 + 2 * (u ^ k).re) - 1) / 2) = fun k => (u ^ k).re := by
        ext k; ring
      simpa [e] using this
    have ha3 : Tendsto (fun k : ℕ => (u ^ (3 * k)).re) atTop (𝓝 (-1 / 2)) :=
      ha.comp (tendsto_atTop_mono (fun k => show k ≤ 3 * k by omega) tendsto_id)
    have hb : Tendsto (fun k : ℕ => (u ^ (3 * k)).re) atTop (𝓝 (4 * (-1 / 2) ^ 3 - 3 * (-1 /
        2))) := by
      simp_rw [re_pow_three_mul hu]
      exact ((ha.pow 3).const_mul 4).sub (ha.const_mul 3)
    have := tendsto_nhds_unique ha3 hb
    norm_num at this

end DirichletWeylBound.CharSum.NoStableLine
