module

public import Mathlib

/-!
# Unip3: the exponent pattern of the diagonal elements
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

/-- Exponent pattern: odd-distance positions get different exponents, and the pattern is
(anti)symmetric under `x ↦ n-1-x`. -/
@[expose] def epat (n x : ℕ) : ℤ :=
  if n % 2 = 0 then (if x % 2 = 0 then 1 else 0)
  else if (x + (n - 1) / 2) % 2 = 1 then (if x < (n - 1) / 2 then 1 else -1) else 0

theorem epat_rev (n x : ℕ) (hx : x < n) :
    epat n x + epat n (n - 1 - x) = if n % 2 = 0 then 1 else 0 := by
  unfold epat
  split_ifs <;> omega

theorem epat_odd (n x y : ℕ) (hxy : x < y) (hy : y < n) (hodd : (y - x) % 2 = 1) :
    epat n x - epat n y = 1 ∨ epat n x - epat n y = -1 := by
  unfold epat
  split_ifs <;> omega

end NikolovSegal.Quasisimple.LargeField.A
