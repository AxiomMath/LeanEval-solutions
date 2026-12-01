module

public import LeanEval.DirichletWeyl.WeylBoundDraft.Reflection

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex
local notation "conj" => starRingEnd ℂ

theorem gammaReal_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  unfold Gammaℝ
  rw [map_mul, ← Gamma_conj]
  congr 1
  · simpa only [map_neg, map_div₀, map_ofNat, conj_conj, conj_ofReal] using
      (Complex.conj_cpow (Real.pi : ℂ) (-conj s / 2)
        (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm))
  · simp only [map_div₀, map_ofNat]

theorem even_inv_iff {q : ℕ} (χ : DirichletCharacter ℂ q) : χ⁻¹.Even ↔ χ.Even := by
  change χ⁻¹ (-1) = 1 ↔ χ (-1) = 1
  rw [MulChar.inv_apply_eq_inv', inv_eq_one]

theorem gammaFactor_inv {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    χ⁻¹.gammaFactor s = χ.gammaFactor s := by
  classical
  simp only [DirichletCharacter.gammaFactor, even_inv_iff]

theorem gammaFactor_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    χ.gammaFactor (conj s) = conj (χ.gammaFactor s) := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact gammaReal_conj s
  · simpa using gammaReal_conj (s + 1)

/-- Norm reflection written for the same character at the same imaginary height. -/
theorem norm_LFunction_reflected {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (x u : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    ‖χ.LFunction ((1 / 2 - x : ℝ) + I * u)‖ =
      (q : ℝ) ^ x *
        (‖χ.gammaFactor ((1 / 2 + x : ℝ) + I * u)‖ /
          ‖χ.gammaFactor ((1 / 2 - x : ℝ) + I * u)‖) *
        ‖χ.LFunction ((1 / 2 + x : ℝ) + I * u)‖ := by
  let s : ℂ := (1 / 2 + x : ℝ) + I * u
  have hs0 : 0 < (conj s).re := by dsimp [s]; norm_num; linarith
  have hs1 : (conj s).re < 1 := by dsimp [s]; norm_num; linarith
  have hsne : conj s ≠ 1 := by
    intro h
    have h' : (conj s).re = 1 := by simpa using congrArg Complex.re h
    linarith
  have hsub : 1 - conj s = ((1 / 2 - x : ℝ) + I * u) := by
    dsimp [s]
    norm_num [map_add, map_div₀, map_mul, map_ofNat]
    ring
  have hre : (conj s).re - 1 / 2 = x := by dsimp [s]; simp
  have hn := norm_LFunction_one_sub χ hχ hs0 hs1
  rw [hsub, hre, gammaFactor_inv, gammaFactor_conj, norm_conj,
    LFunction_inv_eq_conj χ hsne, conj_conj, norm_conj] at hn
  exact hn

end DirichletWeylBound
