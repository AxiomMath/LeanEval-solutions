module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.NormNum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CharacterModFour

open Complex

/-- The units modulo four are exactly the two signs. -/
theorem units_eq (u : (ZMod 4)ˣ) : u = 1 ∨ u = -1 := by
  have h : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by decide
  exact h u

/-- Every character modulo four has square one; the p=2 middle stratum cannot use odd-p² primitivity. -/
theorem square_eq_one (χ : DirichletCharacter ℂ 4) : χ^2 = 1 := by
  apply MulChar.ext
  intro u
  have hu : (u : ZMod 4)^2 = 1 := by
    rcases units_eq u with rfl | rfl <;> norm_num
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ) ≠ 0), ← map_pow, hu, map_one,
    MulChar.one_apply u.isUnit]

/-- The only even character modulo four is principal. -/
theorem even_eq_one (χ : DirichletCharacter ℂ 4) (hχ : χ.Even) : χ = 1 := by
  apply MulChar.ext
  intro u
  rw [MulChar.one_apply u.isUnit]
  rcases units_eq u with rfl | rfl
  · exact map_one χ
  · exact hχ

end DirichletWeylBound.CharacterModFour
