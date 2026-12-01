module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LogSpacing

/-- A logarithmic gap controls the ordinary gap on a bounded positive interval. -/
theorem sub_le_mul_log_sub {x y M : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyM : y ≤ M) :
    y - x ≤ M * (Real.log y - Real.log x) := by
  have hy : 0 < y := hx.trans_le hxy
  have hlog : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hx hxy)
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hmul := mul_le_mul_of_nonneg_right h hy.le
  have hdiv : x / y * y = x := div_mul_cancel₀ x hy.ne'
  have hsmall : y - x ≤ y * (Real.log y - Real.log x) := by nlinarith
  exact hsmall.trans (mul_le_mul_of_nonneg_right hyM hlog)

/-- Reciprocal logarithmic spacing, including the zero diagonal. -/
theorem reciprocal_log_gap_le {x y M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxM : x ≤ M) (hyM : y ≤ M) :
    1 / |Real.log x - Real.log y| ≤ M / |x - y| := by
  by_cases hxy : x = y
  · subst y; simp
  have hgap : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hloggap : 0 < |Real.log x - Real.log y| := by
    apply abs_pos.mpr
    intro he
    exact hxy (Real.log_injOn_pos hx hy (sub_eq_zero.mp he))
  apply (div_le_div_iff₀ hloggap hgap).mpr
  rcases le_total x y with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx hle))]
    nlinarith [sub_le_mul_log_sub hx hle hyM]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hle))]
    simpa using sub_le_mul_log_sub hy hle hxM

theorem harmonic_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) ≤ 1 + Real.log (N : ℝ) := by
  have hsum : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  rw [hsum]
  exact harmonic_le_one_add_log N

/-- Each side of the integer reciprocal-distance row injects into one harmonic sum. -/
theorem reciprocal_distance_row_le (N m : ℕ) (hm : m ∈ Finset.Icc 1 N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |(m : ℝ) - n|) ≤
      2 * (1 + Real.log (N : ℝ)) := by
  have hlo : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n < m),
      (1 : ℝ) / |(m : ℝ) - n|) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k := by
    apply Finset.sum_le_sum_of_injOn (fun n => m - n)
    · intro a ha b hb hab
      dsimp only at hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hn' := Finset.mem_filter.mp hn
      have hm' := Finset.mem_Icc.mp hm
      simp only [Finset.mem_Icc]
      omega
    · intro n hn
      have hnm := (Finset.mem_filter.mp hn).2
      rw [Nat.cast_sub (by omega : n ≤ m), abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (m : ℤ) - n by omega))]
    · intro k hk _
      positivity
  have hhi : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n < m),
      (1 : ℝ) / |(m : ℝ) - n|) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k := by
    have heq : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n < m),
        (1 : ℝ) / |(m : ℝ) - n|) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => m < n), (1 : ℝ) / |(m : ℝ) - n| := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hmn : m = n
      · subst n; simp
      · have hiff : (¬n < m) ↔ m < n := by omega
        simp only [hiff]
    rw [heq]
    apply Finset.sum_le_sum_of_injOn (fun n => n - m)
    · intro a ha b hb hab
      dsimp only at hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hn' := Finset.mem_filter.mp hn
      have hnN := Finset.mem_Icc.mp hn'.1
      simp only [Finset.mem_Icc]
      omega
    · intro n hn
      have hmn := (Finset.mem_filter.mp hn).2
      rw [Nat.cast_sub (by omega : m ≤ n), abs_of_nonpos (by exact_mod_cast (show (m : ℤ) - n ≤ 0 by omega))]
      simp
    · intro k hk _
      positivity
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n < m)]
  nlinarith [harmonic_sum_le N]

/-- Uniform logarithmic-frequency reciprocal row bound. -/
theorem reciprocal_log_row_le (N m : ℕ) (hm : m ∈ Finset.Icc 1 N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |Real.log (m : ℝ) - Real.log (n : ℝ)|) ≤
      2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hm' := Finset.mem_Icc.mp hm
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) / |(m : ℝ) - n| := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      exact reciprocal_log_gap_le (by exact_mod_cast hm'.1) (by exact_mod_cast hn'.1)
        (by exact_mod_cast hm'.2) (by exact_mod_cast hn'.2)
    _ = (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |(m : ℝ) - n| := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ (N : ℝ) * (2 * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (reciprocal_distance_row_le N m hm) (Nat.cast_nonneg _)
    _ = _ := by ring

end DirichletWeylBound.LogSpacing
