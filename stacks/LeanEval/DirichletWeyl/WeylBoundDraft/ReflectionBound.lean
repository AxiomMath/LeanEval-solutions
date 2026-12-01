module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaRatio
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExtractionInputs
public import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

open Complex

namespace DirichletWeylBound

lemma norm_gammaReal_vertical (v u : ℝ) :
    ‖Gammaℝ ((v : ℂ) + I * u)‖ =
      Real.pi ^ (-v / 2) * ‖Complex.Gamma ((v / 2 : ℝ) + I * ((u / 2 : ℝ) : ℂ))‖ := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 1
  · simp
  · congr 2
    push_cast
    ring

lemma exists_gammaFactor_reflection_bound : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (x u : ℝ), 0 ≤ x → x ≤ 1 / 4 →
      ‖χ.gammaFactor ((1 / 2 + x : ℝ) + I * u)‖ ≤
        C * (1 + |u|) ^ (D * x) * ‖χ.gammaFactor ((1 / 2 - x : ℝ) + I * u)‖ := by
  obtain ⟨C, D, hC, hD, hG⟩ := Submission.GammaRatio.exists_uniform_Gamma_ratio
  have hGR (p x u : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) :
      ‖Gammaℝ ((1 / 2 + x + p : ℝ) + I * u)‖ ≤
        C * (1 + |u|) ^ (D * x) * ‖Gammaℝ ((1 / 2 - x + p : ℝ) + I * u)‖ := by
    have ha : (1 / 8 : ℝ) ≤ 1 / 4 - x / 2 + p / 2 := by linarith
    have ha' : 1 / 4 - x / 2 + p / 2 ≤ 1 := by linarith
    have h := hG (1 / 4 - x / 2 + p / 2) x (u / 2) ha ha' hx hx'
    have hup : 1 / 4 - x / 2 + p / 2 + x = (1 / 2 + x + p) / 2 := by ring
    have hdn : 1 / 4 - x / 2 + p / 2 = (1 / 2 - x + p) / 2 := by ring
    rw [hup, hdn] at h
    have he : 0 ≤ D * x := mul_nonneg hD.le hx
    have hheight : 1 + |u / 2| ≤ 1 + |u| := by
      rw [abs_div]
      norm_num
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + |u / 2|) hheight he
    have hpi : Real.pi ^ (-(1 / 2 + x + p) / 2) ≤
        Real.pi ^ (-(1 / 2 - x + p) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    rw [norm_gammaReal_vertical, norm_gammaReal_vertical]
    calc
      _ ≤ Real.pi ^ (-(1 / 2 + x + p) / 2) *
          (C * (1 + |u / 2|) ^ (D * x) *
            ‖Complex.Gamma (((1 / 2 - x + p) / 2 : ℝ) + I * ((u / 2 : ℝ) : ℂ))‖) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg Real.pi_pos.le _)
      _ ≤ Real.pi ^ (-(1 / 2 - x + p) / 2) *
          (C * (1 + |u|) ^ (D * x) *
            ‖Complex.Gamma (((1 / 2 - x + p) / 2 : ℝ) + I * ((u / 2 : ℝ) : ℂ))‖) := by
        apply mul_le_mul hpi
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (norm_nonneg _)
        · positivity
        · positivity
      _ = _ := by ring
  refine ⟨C, D, hC, hD, ?_⟩
  intro q χ x u hx hx'
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · simpa using hGR 0 x u (by norm_num) (by norm_num) hx hx'
  · have harg (v : ℝ) : (v : ℂ) + I * u + 1 = ((v + 1 : ℝ) : ℂ) + I * u := by
      push_cast
      ring
    simp only [harg]
    exact hGR 1 x u (by norm_num) (by norm_num) hx hx'

/-- The uniform reflection bound needed for the pointwise extraction argument. -/
theorem lFunctionReflectionBound : LFunctionReflectionBound := by
  obtain ⟨C, D, hC, hD, hgamma⟩ := exists_gammaFactor_reflection_bound
  refine ⟨C, max 1 D, hC, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro q _ χ hχ x u hx hx'
  have hden : 0 < ‖χ.gammaFactor ((1 / 2 - x : ℝ) + I * u)‖ := by
    apply norm_pos_iff.mpr (gammaFactor_ne_zero_of_re_pos χ ?_)
    norm_num
    linarith
  have hg := (div_le_iff₀ hden).2 (hgamma q χ x u hx hx')
  have hH : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqx : (q : ℝ) ^ x ≤ (q : ℝ) ^ (max 1 D * x) := by
    apply Real.rpow_le_rpow_of_exponent_le hq
    have h := mul_le_mul_of_nonneg_right (le_max_left 1 D) hx
    simpa using h
  have hHx : (1 + |u|) ^ (D * x) ≤ (1 + |u|) ^ (max 1 D * x) :=
    Real.rpow_le_rpow_of_exponent_le hH (mul_le_mul_of_nonneg_right (le_max_right 1 D) hx)
  rw [norm_LFunction_reflected χ hχ x u hx hx']
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (q : ℝ) ^ (max 1 D * x) * (C * (1 + |u|) ^ (max 1 D * x)) := by
      apply mul_le_mul hqx (hg.trans (mul_le_mul_of_nonneg_left hHx hC.le))
      · positivity
      · positivity
    _ = C * ((q : ℝ) * (1 + |u|)) ^ (max 1 D * x) := by
      rw [Real.mul_rpow (Nat.cast_nonneg q) (by positivity)]
      ring

end DirichletWeylBound
