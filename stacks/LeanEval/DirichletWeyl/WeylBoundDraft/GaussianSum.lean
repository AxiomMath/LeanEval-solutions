module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

/-- A Gaussian with a unit-width displacement absorbs any nonnegative real power.
The remaining exponential is centered at any point within one of the original center. -/
theorem gaussian_polynomial_le_geometric (a x t m : ℝ) (ha : 0 ≤ a)
    (hm : |m - t| ≤ 1) :
    Real.exp (-((|x - t| - 1) ^ 2)) * (1 + |x|) ^ a ≤
      Real.exp (4 + 2 * a + (a + 1) ^ 2 / 2) * Real.exp (-|x - m|) *
        (1 + |t|) ^ a := by
  let u := |x - m|
  let v := |x - t|
  have hu : 0 ≤ u := abs_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have ht : 0 ≤ |t| := abs_nonneg _
  have hum : u ≤ v + 1 := by
    have h := abs_sub_le x t m
    rw [abs_sub_comm t m] at h
    dsimp [u, v]
    linarith
  have hsq : u ^ 2 / 2 ≤ (v - 1) ^ 2 + 4 := by
    have hs := mul_self_le_mul_self hu hum
    nlinarith [sq_nonneg (v - 3)]
  have hxm : |x| ≤ u + |m| := by
    simpa only [sub_zero] using abs_sub_le x m 0
  have hmt : |m| ≤ 1 + |t| := by
    have h := abs_sub_le m t 0
    simp only [sub_zero] at h
    linarith
  have hweight : 1 + |x| ≤ (2 + u) * (1 + |t|) := by
    nlinarith [mul_nonneg hu ht]
  have hp : (2 + u) ^ a ≤ Real.exp ((2 + u) * a) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 2 + u)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) ha)
  have he : -((v - 1) ^ 2) + (2 + u) * a ≤
      (4 + 2 * a + (a + 1) ^ 2 / 2) + -u := by
    nlinarith [sq_nonneg (u - (a + 1))]
  calc
    Real.exp (-((|x - t| - 1) ^ 2)) * (1 + |x|) ^ a ≤
        Real.exp (-((v - 1) ^ 2)) * (((2 + u) * (1 + |t|)) ^ a) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hweight ha)
        (Real.exp_nonneg _)
    _ = Real.exp (-((v - 1) ^ 2)) * (2 + u) ^ a * (1 + |t|) ^ a := by
      rw [Real.mul_rpow (by linarith : 0 ≤ 2 + u) (by positivity), mul_assoc]
    _ ≤ Real.exp (-((v - 1) ^ 2)) * Real.exp ((2 + u) * a) *
        (1 + |t|) ^ a :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)) (Real.rpow_nonneg (by positivity) _)
    _ = Real.exp (-((v - 1) ^ 2) + (2 + u) * a) * (1 + |t|) ^ a := by
      rw [Real.exp_add]
    _ ≤ Real.exp ((4 + 2 * a + (a + 1) ^ 2 / 2) + -u) * (1 + |t|) ^ a :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (Real.rpow_nonneg (by positivity) _)
    _ = Real.exp (4 + 2 * a + (a + 1) ^ 2 / 2) * Real.exp (-|x - m|) *
        (1 + |t|) ^ a := by rw [Real.exp_add]

/-- A two-sided exponentially decaying sequence is summable. -/
theorem summable_exp_neg_abs_int : Summable (fun n : ℤ => Real.exp (-|(n : ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using Real.summable_exp_neg_nat

/-- Integer shifts preserve summability of the geometric envelope. -/
theorem summable_exp_neg_abs_int_sub (m : ℤ) :
    Summable (fun n : ℤ => Real.exp (-|((n : ℝ) - (m : ℝ))|)) := by
  have h := (Equiv.subRight m).summable_iff.mpr summable_exp_neg_abs_int
  simpa only [Function.comp_def, Equiv.subRight_apply, Int.cast_sub] using h

/-- Integer shifts preserve the total mass of the geometric envelope. -/
theorem tsum_exp_neg_abs_int_sub (m : ℤ) :
    (∑' n : ℤ, Real.exp (-|((n : ℝ) - (m : ℝ))|)) =
      ∑' n : ℤ, Real.exp (-|(n : ℝ)|) := by
  simpa only [Equiv.subRight_apply, Int.cast_sub] using
    (Equiv.subRight m).tsum_eq (fun n : ℤ => Real.exp (-|(n : ℝ)|))

/-- Gaussian lattice moments grow at most polynomially in a real shift, uniformly in that shift. -/
theorem gaussian_lattice_moment_bound (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      Summable (fun n : ℤ => Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) *
        (1 + |(n : ℝ)|) ^ a) ∧
      (∑' n : ℤ, Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) * (1 + |(n : ℝ)|) ^ a) ≤
        C * (1 + |t|) ^ a := by
  let D := Real.exp (4 + 2 * a + (a + 1) ^ 2 / 2)
  let S := ∑' n : ℤ, Real.exp (-|(n : ℝ)|)
  refine ⟨D * S, mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _), ?_⟩
  intro t
  let m : ℤ := ⌊t⌋
  have hm : |(m : ℝ) - t| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> dsimp [m] <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
  have hnonneg : ∀ n : ℤ, 0 ≤ Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) *
      (1 + |(n : ℝ)|) ^ a := by
    intro n
    positivity
  have hbound : ∀ n : ℤ, Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) *
      (1 + |(n : ℝ)|) ^ a ≤ D * Real.exp (-|((n : ℝ) - (m : ℝ))|) *
        (1 + |t|) ^ a := fun n => gaussian_polynomial_le_geometric a n t m ha hm
  have hsum : Summable (fun n : ℤ => D * Real.exp (-|((n : ℝ) - (m : ℝ))|) *
      (1 + |t|) ^ a) :=
    ((summable_exp_neg_abs_int_sub m).mul_left D).mul_right _
  have hF := Summable.of_nonneg_of_le hnonneg hbound hsum
  refine ⟨hF, ?_⟩
  calc
    (∑' n : ℤ, Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) * (1 + |(n : ℝ)|) ^ a) ≤
        ∑' n : ℤ, D * Real.exp (-|((n : ℝ) - (m : ℝ))|) * (1 + |t|) ^ a :=
      hF.tsum_le_tsum hbound hsum
    _ = D * S * (1 + |t|) ^ a := by
      rw [tsum_mul_right, tsum_mul_left, tsum_exp_neg_abs_int_sub]

/-- The displaced lattice kernel controls every Gaussian value in the corresponding unit interval,
including the intervals meeting the Gaussian center. -/
theorem gaussian_le_displaced_kernel_of_mem_unit_interval (n u t : ℝ)
    (hnu : n ≤ u) (hun : u ≤ n + 1) :
    Real.exp (-((u - t) ^ 2)) ≤
      Real.exp 1 * Real.exp (-((|n - t| - 1) ^ 2)) := by
  have hnuabs : |n - u| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  have htri : |n - t| ≤ |u - t| + 1 := by
    have h := abs_sub_le n u t
    linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hv : 1 ≤ |n - t|
  · have hs := mul_self_le_mul_self (sub_nonneg.mpr hv)
      (show |n - t| - 1 ≤ |u - t| by linarith)
    nlinarith [sq_abs (u - t)]
  · have hs := mul_self_le_mul_self
      (show 0 ≤ 1 - |n - t| by linarith)
      (show 1 - |n - t| ≤ 1 by linarith [abs_nonneg (n - t)])
    nlinarith [sq_nonneg (u - t)]

/-- The usual Gaussian lattice moment also obeys the same uniform polynomial growth bound. -/
theorem gaussian_lattice_moment_bound_simple (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      Summable (fun n : ℤ => Real.exp (-(((n : ℝ) - t) ^ 2)) *
        (1 + |(n : ℝ)|) ^ a) ∧
      (∑' n : ℤ, Real.exp (-(((n : ℝ) - t) ^ 2)) * (1 + |(n : ℝ)|) ^ a) ≤
        C * (1 + |t|) ^ a := by
  obtain ⟨C, hC, hbound⟩ := gaussian_lattice_moment_bound a ha
  refine ⟨Real.exp 1 * C, mul_nonneg (Real.exp_nonneg _) hC, ?_⟩
  intro t
  obtain ⟨hs, ht⟩ := hbound t
  have hpoint : ∀ n : ℤ,
      Real.exp (-(((n : ℝ) - t) ^ 2)) * (1 + |(n : ℝ)|) ^ a ≤
        Real.exp 1 * (Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) *
          (1 + |(n : ℝ)|) ^ a) := by
    intro n
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    exact gaussian_le_displaced_kernel_of_mem_unit_interval n n t le_rfl (by linarith)
  have hsum := Summable.of_nonneg_of_le (fun n => by positivity) hpoint (hs.mul_left (Real.exp 1))
  refine ⟨hsum, ?_⟩
  calc
    (∑' n : ℤ, Real.exp (-(((n : ℝ) - t) ^ 2)) * (1 + |(n : ℝ)|) ^ a) ≤
        ∑' n : ℤ, Real.exp 1 * (Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) *
          (1 + |(n : ℝ)|) ^ a) := hsum.tsum_le_tsum hpoint (hs.mul_left _)
    _ = Real.exp 1 * (∑' n : ℤ, Real.exp (-((|(n : ℝ) - t| - 1) ^ 2)) *
        (1 + |(n : ℝ)|) ^ a) := tsum_mul_left
    _ ≤ Real.exp 1 * (C * (1 + |t|) ^ a) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
    _ = (Real.exp 1 * C) * (1 + |t|) ^ a := (mul_assoc _ _ _).symm

end DirichletWeylBound
