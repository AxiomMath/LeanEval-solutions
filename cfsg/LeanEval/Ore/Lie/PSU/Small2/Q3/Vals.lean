module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.PL
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Cyc

/-!
Values of `ev` on the coded elements, and `cubic` as `toPoly`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open Polynomial

variable {K : Type*} [Field K] [CharP K 3] (θ : K) (hθ : θ ^ 2 = θ + 1)

theorem ev_omega : F9.ev θ hθ (fe 3) = θ := by
  rw [F9.ev_apply]
  have : (fe 3 : F9).re = 0 := by decide
  have h2 : (fe 3 : F9).im = 1 := by decide
  rw [this, h2]; simp

theorem ev_fe2 : F9.ev θ hθ (fe 2) = -1 := by
  have : fe 2 = -1 := by decide
  rw [this, map_neg, map_one]

theorem ev_fe1 : F9.ev θ hθ (fe 1) = 1 := by
  have : fe 1 = 1 := by decide
  rw [this, map_one]

theorem ev_fe5 : F9.ev θ hθ (fe 5) = θ - 1 := by
  have : fe 5 = fe 3 - 1 := by decide
  rw [this, map_sub, map_one, ev_omega]

theorem ev_fe6 : F9.ev θ hθ (fe 6) = -θ := by
  have : fe 6 = -fe 3 := by decide
  rw [this, map_neg, ev_omega]

theorem ev_fe7 : F9.ev θ hθ (fe 7) = 1 - θ := by
  have : fe 7 = 1 - fe 3 := by decide
  rw [this, map_sub, map_one, ev_omega]

theorem cubic_toPoly (a b c : F9) :
    cubic (F9.ev θ hθ a) (F9.ev θ hθ b) (F9.ev θ hθ c) = toPoly θ hθ [a, b, c, fe 1] := by
  simp only [toPoly_cons, toPoly_nil, ev_fe1, cubic]
  simp only [map_one, C_1, mul_zero, add_zero]
  ring

theorem toPoly_lin (c : F9) : toPoly θ hθ [c, fe 1] = X + C (F9.ev θ hθ c) := by
  simp only [toPoly_cons, toPoly_nil, ev_fe1]
  simp only [map_one, C_1, mul_zero, add_zero]
  ring

include hθ in
theorem sigma_theta {σ : K →+* K} (hσq : ∀ x, σ x = x ^ 3) : σ θ = 1 - θ := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  rw [hσq]
  linear_combination (θ + 1) * hθ + θ * h3

end CFSG.LeanEval.Ore.SUn.Small2.Q3
