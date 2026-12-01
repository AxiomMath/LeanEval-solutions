module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RootNumber
public import LeanEval.DirichletWeyl.WeylBoundDraft.Conjugation

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex

theorem gammaFactor_ne_zero_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Gammaℝ_ne_zero_of_re_pos hs
  · apply Gammaℝ_ne_zero_of_re_pos
    simpa only [add_re, one_re] using add_pos hs zero_lt_one

theorem completedLFunction_eq_mul_gammaFactor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    χ.completedLFunction s = χ.LFunction s * χ.gammaFactor s := by
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  exact ((eq_div_iff (gammaFactor_ne_zero_of_re_pos χ hs)).mp
    (χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0))).symm

/-- The exact functional-equation ratio in the open critical strip. -/
theorem norm_LFunction_one_sub {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ‖χ.LFunction (1 - s)‖ =
      (q : ℝ) ^ (s.re - 1 / 2) *
        (‖χ⁻¹.gammaFactor s‖ / ‖χ.gammaFactor (1 - s)‖) * ‖χ⁻¹.LFunction s‖ := by
  have hs10 : 0 < (1 - s).re := by simpa using sub_pos.mpr hs1
  have hne : 1 - s ≠ 0 := by
    intro h
    simp [h] at hs10
  rw [χ.LFunction_eq_completed_div_gammaFactor (1 - s) (Or.inl hne),
    hχ.completedLFunction_one_sub,
    completedLFunction_eq_mul_gammaFactor χ⁻¹ hs0,
    norm_div, norm_mul, norm_mul, norm_mul, norm_rootNumber χ hχ,
    Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
  norm_num
  ring

end DirichletWeylBound
