module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.GL2NaturalScaleDecay

lemma height_le_scaled {T : ℝ} (hT : 1 ≤ T) (t : ℝ) :
    1 + |t| ≤ T * (1 + |t| / T) := by
  have hT0 : T ≠ 0 := by linarith
  rw [mul_add, mul_one, mul_div_cancel₀ _ hT0]
  linarith

lemma scale_trade (r A : ℕ) {T y : ℝ} (hT : 1 ≤ T) (hy : 0 < y) (t : ℝ) :
    (1 + y / T^r)^A ≤ (1 + y / (1 + |t|)^r)^A * (1 + |t| / T)^(r*A) := by
  have hT0 : 0 < T := by linarith
  have hH : 0 < 1 + |t| := by positivity
  have hs : 1 ≤ (1 + |t| / T)^r := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hh : (1 + |t|)^r ≤ T^r * (1 + |t| / T)^r := by
    simpa only [mul_pow] using pow_le_pow_left₀ hH.le (height_le_scaled hT t) r
  have hd : y / T^r ≤ y / (1 + |t|)^r * (1 + |t| / T)^r := by
    apply (div_le_iff₀ (pow_pos hT0 r)).mpr
    calc
      y = y / (1 + |t|)^r * (1 + |t|)^r := by field_simp
      _ ≤ y / (1 + |t|)^r * (T^r * (1 + |t| / T)^r) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ((1 + y / (1 + |t|)^r) * (1 + |t| / T)^r)^A := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    _ = _ := by rw [mul_pow, ← pow_mul]

end DirichletWeylBound.GL2NaturalScaleDecay
