module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SecondOrderWronskian
open Set MeasureTheory

@[expose] def wronskian (u u₁ k k₁ : ℝ → ℂ) (y : ℝ) : ℂ := u₁ y * k y - u y * k₁ y

variable {Y : ℝ} {V u u₁ k k₁ : ℝ → ℂ}
  (hu : ∀ y > Y, HasDerivAt u (u₁ y) y)
  (hu₁ : ∀ y > Y, HasDerivAt u₁ (V y * u y) y)
  (hk : ∀ y > Y, HasDerivAt k (k₁ y) y)
  (hk₁ : ∀ y > Y, HasDerivAt k₁ (V y * k y) y)

include hu hu₁ hk hk₁

theorem hasDerivAt_zero {y : ℝ} (hy : Y < y) :
    HasDerivAt (wronskian u u₁ k k₁) 0 y := by
  have h := ((hu₁ y hy).mul (hk y hy)).sub ((hu y hy).mul (hk₁ y hy))
  convert h using 1 <;> first | rfl | ring

/-- The actual Wronskian of two classical scalar solutions is constant on the connected half-line. -/
theorem constant {x y : ℝ} (hx : Y < x) (hy : Y < y) :
    wronskian u u₁ k k₁ x = wronskian u u₁ k k₁ y := by
  apply IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi (convex_Ioi Y).isPreconnected
    (fun z hz => (hasDerivAt_zero hu hu₁ hk hk₁ hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hasDerivAt_zero hu hu₁ hk hk₁ hz).deriv) hx hy

/-- Genuine reduction of order against a nowhere-zero classical solution, with the original
Wronskian and an ordinary integral of the reciprocal square. -/
theorem reduction (hn : ∀ y > Y, k y ≠ 0) {b y : ℝ} (hb : Y < b) (hy : Y < y) :
    u y = k y * (u b / k b + wronskian u u₁ k k₁ b * ∫ t in b..y, 1 / (k t)^2) := by
  let W := wronskian u u₁ k k₁ b
  have hder (x : ℝ) (hx : Y < x) : HasDerivAt (fun t => u t / k t) (W/(k x)^2) x := by
    have h : HasDerivAt (u/k) (wronskian u u₁ k k₁ x / (k x)^2) x :=
      (hu x hx).div (hk x hx) (hn x hx)
    rw [constant hu hu₁ hk hk₁ hx hb] at h
    simpa only [Pi.div_def] using h
  have hsub : uIcc b y ⊆ Ioi Y := fun _ hx => lt_of_lt_of_le (lt_min hb hy) hx.1
  have hkc : ContinuousOn k (Ioi Y) := fun x hx => (hk x hx).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun x => W/(k x)^2) volume b y :=
    ((continuousOn_const.div (hkc.pow 2) (fun x hx => pow_ne_zero 2 (hn x hx))).mono hsub).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hder x (hsub hx)) hi
  have hfun : (fun x => W/(k x)^2) = (fun x => W * (1/(k x)^2)) := by funext x; ring
  rw [hfun, intervalIntegral.integral_const_mul] at he
  calc
    u y = k y * (u y / k y) := by field_simp [hn y hy]
    _ = k y * (u b / k b + W * ∫ t in b..y, 1/(k t)^2) := by rw [he]; ring
    _ = _ := rfl

end DirichletWeylBound.SecondOrderWronskian
