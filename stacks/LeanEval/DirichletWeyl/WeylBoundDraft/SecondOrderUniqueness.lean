module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SecondOrderUniqueness
open Set

/-- Classical uniqueness proved by Grönwall on a compact segment of the positive half-line. -/
theorem zero {Y : ℝ} {V u u₁ : ℝ → ℂ} (hV : ContinuousOn V (Ioi Y))
    (hu : ∀ x > Y, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x > Y, HasDerivAt u₁ (V x * u x) x)
    {b : ℝ} (hb : Y < b) (h0 : u b = 0) (h1 : u₁ b = 0) :
    ∀ y > Y, u y = 0 ∧ u₁ y = 0 := by
  intro y hy
  have hs : uIcc b y ⊆ Ioi Y := fun x hx => lt_of_lt_of_le (lt_min hb hy) hx.1
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hV.mono hs)
  let z : ℝ → ℝ := fun t => b + t * (y-b)
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ uIcc b y := by
    rw [mem_uIcc]
    by_cases hby : b ≤ y
    · left
      constructor <;> dsimp [z] <;> nlinarith [ht.1, ht.2]
    · right
      constructor <;> dsimp [z] <;> nlinarith [ht.1, ht.2]
  let p : ℝ → ℂ × ℂ := fun t => (u (z t), u₁ (z t))
  let p₁ : ℝ → ℂ × ℂ := fun t => (y-b) • (u₁ (z t), V (z t) * u (z t))
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt p (p₁ t) t := by
    have hzt : HasDerivAt z (y-b) t := by
      change HasDerivAt (fun t => b+t*(y-b)) (y-b) t
      simpa only [one_mul, id_eq] using ((hasDerivAt_id t).mul_const (y-b)).const_add b
    exact ((hu _ (hs (hz t ht))).prodMk (hu₁ _ (hs (hz t ht)))).scomp t hzt
  have hc : ContinuousOn p (Icc (0:ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hbd (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖p₁ t‖ ≤ (|y-b| * max 1 M) * ‖p t‖ := by
    have hM1 : 1 ≤ max 1 M := le_max_left _ _
    have hM0 : 0 ≤ max 1 M := zero_le_one.trans hM1
    have hMV : ‖V (z t)‖ ≤ max 1 M := (hM _ (hz t (Ico_subset_Icc_self ht))).trans (le_max_right _ _)
    have hN : ‖(u₁ (z t), V (z t) * u (z t))‖ ≤ max 1 M * ‖p t‖ := by
      rw [Prod.norm_def]
      apply max_le
      · calc
          ‖u₁ (z t)‖ ≤ ‖p t‖ := by exact le_max_right _ _
          _ ≤ max 1 M * ‖p t‖ := le_mul_of_one_le_left (norm_nonneg _) hM1
      · rw [norm_mul]
        exact mul_le_mul hMV (le_max_left _ _) (norm_nonneg _) hM0
    calc
      ‖p₁ t‖ = |y-b| * ‖(u₁ (z t), V (z t) * u (z t))‖ := by change ‖(y-b) • _‖ = _; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |y-b| * (max 1 M * ‖p t‖) := mul_le_mul_of_nonneg_left hN (abs_nonneg _)
      _ = _ := by ring
  have he := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show p 0 = 0 by simp [p,z,h0,h1]) hbd 1 (by simp)
  have he0 := congrArg Prod.fst he
  have he1 := congrArg Prod.snd he
  exact ⟨by simpa [p,z] using he0, by simpa [p,z] using he1⟩

/-- Equality of initial value and first derivative forces equality everywhere at positive heights. -/
theorem eq {Y : ℝ} {V u u₁ v v₁ : ℝ → ℂ} (hV : ContinuousOn V (Ioi Y))
    (hu : ∀ x > Y, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x > Y, HasDerivAt u₁ (V x * u x) x)
    (hv : ∀ x > Y, HasDerivAt v (v₁ x) x)
    (hv₁ : ∀ x > Y, HasDerivAt v₁ (V x * v x) x)
    {b : ℝ} (hb : Y < b) (h0 : u b = v b) (h1 : u₁ b = v₁ b) :
    ∀ y > Y, u y = v y ∧ u₁ y = v₁ y := by
  have hd (x : ℝ) (hx : Y < x) :
      HasDerivAt (fun t => u₁ t - v₁ t) (V x * (u x-v x)) x := by
    simpa only [mul_sub, Pi.sub_def] using (hu₁ x hx).sub (hv₁ x hx)
  have h := zero hV (fun x hx => (hu x hx).sub (hv x hx)) hd hb
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1)
  intro y hy
  exact ⟨sub_eq_zero.mp (h y hy).1, sub_eq_zero.mp (h y hy).2⟩

end DirichletWeylBound.SecondOrderUniqueness
