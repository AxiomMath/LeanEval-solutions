module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaFactorShift

set_option maxSynthPendingDepth 3

@[expose] public section

open Complex Set

namespace DirichletWeylBound.GammaFactorNegativeShift

lemma exp_ratio_factor_le_one {a δ : ℝ} (ha : (1 / 8 : ℝ) ≤ a)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (t : ℝ) :
    Real.exp (δ / a + δ * Submission.GammaRatio.logFactor t a / 2) ≤
      (8 * Real.exp 8) * (1 + |t|) ^ δ := by
  have ha0 : 0 < a := by linarith
  have hH : 0 < 1 + |t| := by positivity
  have hda : δ / a ≤ 8 := (div_le_iff₀ ha0).2 (by linarith)
  have hsq : (1 / 8 : ℝ) ^ 2 ≤ a ^ 2 := (sq_le_sq₀ (by positivity) ha0.le).2 ha
  have hprod := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
  have ht : t ^ 2 / a ^ 2 ≤ 64 * t ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha0)).2
    nlinarith
  have hb : 1 + t ^ 2 / a ^ 2 ≤ (8 * (1 + |t|)) ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have hlog : Submission.GammaRatio.logFactor t a ≤ 2 * Real.log (8 * (1 + |t|)) := by
    have h := Real.log_le_log (by positivity : 0 < 1 + t ^ 2 / a ^ 2) hb
    rw [Real.log_pow] at h
    exact h
  have he : δ / a + δ * Submission.GammaRatio.logFactor t a / 2 ≤
      8 + Real.log (8 * (1 + |t|)) * δ := by
    have hm := mul_le_mul_of_nonneg_left hlog hδ
    nlinarith
  calc
    _ ≤ Real.exp (8 + Real.log (8 * (1 + |t|)) * δ) := Real.exp_le_exp.mpr he
    _ = Real.exp 8 * (8 * (1 + |t|)) ^ δ := by
      rw [Real.exp_add, Real.rpow_def_of_pos (by positivity)]
    _ = Real.exp 8 * (8 ^ δ * (1 + |t|) ^ δ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hH.le]
    _ ≤ Real.exp 8 * (8 * (1 + |t|) ^ δ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hH.le _)
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
        (show δ ≤ 1 by linarith)
      simpa using h
    _ = _ := by ring

theorem exists_Gamma_shift_one : ∃ C : ℝ, 0 < C ∧
    ∀ a δ t : ℝ, (1 / 8 : ℝ) ≤ a → a ≤ 1 → 0 ≤ δ → δ ≤ 1 →
      ‖Gamma (((a + δ : ℝ) : ℂ) + I * t)‖ ≤
        C * (1 + |t|) ^ δ * ‖Gamma ((a : ℂ) + I * t)‖ := by
  obtain ⟨K, hK, hKbound⟩ := Submission.GammaRatio.real_Gamma_ratio_compact
  refine ⟨8 * Real.exp 8 * K, by positivity, ?_⟩
  intro a δ t ha ha' hδ hδ'
  have ha0 : 0 < a := by linarith
  have hGa : 0 < ‖Gamma (a : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha0))
  have hk := hKbound a (a + δ) ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩
  have he := exp_ratio_factor_le_one ha hδ hδ' t
  have hg := Submission.GammaRatio.Gamma_ratio_le ha0 hδ t
  apply le_of_mul_le_mul_right _ hGa
  calc
    _ ≤ Real.exp (δ / a + δ * Submission.GammaRatio.logFactor t a / 2) *
        ‖Gamma ((a + δ : ℝ) : ℂ)‖ * ‖Gamma ((a : ℂ) + I * t)‖ := hg
    _ ≤ ((8 * Real.exp 8) * (1 + |t|) ^ δ) *
        (K * ‖Gamma (a : ℂ)‖) * ‖Gamma ((a : ℂ) + I * t)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul he hk (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem exists_Gamma_negative_shift : ∃ C : ℝ, 0 < C ∧
    ∀ a δ t : ℝ, (1 / 4 : ℝ) ≤ a → a ≤ 3 / 4 → 0 ≤ δ → δ ≤ 1 / 8 →
      ‖Gamma (((a - δ : ℝ) : ℂ) + I * t)‖ ≤
        C * (1 + |t|) ^ (-δ) * ‖Gamma ((a : ℂ) + I * t)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_shift_one
  refine ⟨16 * C, by positivity, ?_⟩
  intro a δ t ha ha' hδ hδ'
  have hlow : (1 / 8 : ℝ) ≤ a - δ := by linarith
  have hz : ((a - δ : ℝ) : ℂ) + I * t ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp at hr
    linarith
  have hrec := Complex.Gamma_add_one _ hz
  have harg : (((a - δ : ℝ) : ℂ) + I * t) + 1 =
      (((a + (1 - δ) : ℝ) : ℂ) + I * t) := by push_cast; ring
  rw [harg] at hrec
  have h := hbound a (1 - δ) t (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hrec, norm_mul] at h
  have hre : a - δ ≤ ‖((a - δ : ℝ) : ℂ) + I * t‖ := by
    simpa using Complex.re_le_norm (((a - δ : ℝ) : ℂ) + I * t)
  have him : |t| ≤ ‖((a - δ : ℝ) : ℂ) + I * t‖ := by
    simpa using Complex.abs_im_le_norm (((a - δ : ℝ) : ℂ) + I * t)
  have hn : (1 + |t|) ≤ 16 * ‖((a - δ : ℝ) : ℂ) + I * t‖ := by linarith
  have hH : 0 < 1 + |t| := by positivity
  have hp : (1 + |t|) ^ (1 - δ) = (1 + |t|) ^ (-δ) * (1 + |t|) := by
    rw [show 1 - δ = -δ + 1 by ring, Real.rpow_add hH, Real.rpow_one]
  rw [hp] at h
  apply le_of_mul_le_mul_right (a := 1 + |t|) _ hH
  calc
    _ ≤ ‖Gamma (((a - δ : ℝ) : ℂ) + I * t)‖ *
        (16 * ‖((a - δ : ℝ) : ℂ) + I * t‖) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = 16 * (‖((a - δ : ℝ) : ℂ) + I * t‖ *
        ‖Gamma (((a - δ : ℝ) : ℂ) + I * t)‖) := by ring
    _ ≤ 16 * (C * ((1 + |t|) ^ (-δ) * (1 + |t|)) *
        ‖Gamma ((a : ℂ) + I * t)‖) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

lemma height_half_negative {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (t : ℝ) :
    (1 + |t / 2|) ^ (-δ) ≤ 2 * (1 + |t|) ^ (-δ) := by
  have hh : (1 + |t|) / 2 ≤ 1 + |t / 2| := by rw [abs_div]; norm_num; linarith
  calc
    _ ≤ ((1 + |t|) / 2) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hh (by linarith)
    _ = (1 + |t|) ^ (-δ) * (2 : ℝ) ^ δ := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) δ]
      simp [div_eq_mul_inv]
    _ ≤ (1 + |t|) ^ (-δ) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ'
    _ = _ := by ring

theorem exists_GammaReal_negative_shift : ∃ C : ℝ, 0 < C ∧
    ∀ x δ t : ℝ, (1 / 2 : ℝ) ≤ x → x ≤ 3 / 2 → 0 ≤ δ → δ ≤ 1 / 4 →
      ‖Gammaℝ (((x - δ : ℝ) : ℂ) + I * t)‖ ≤
        C * (1 + |t|) ^ (-δ / 2) * ‖Gammaℝ ((x : ℂ) + I * t)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_negative_shift
  refine ⟨2 * Real.pi * C, by positivity, ?_⟩
  intro x δ t hx hx' hδ hδ'
  have h := hbound (x / 2) (δ / 2) (t / 2) (by linarith) (by linarith)
    (by positivity) (by linarith)
  have hsum : x / 2 - δ / 2 = (x - δ) / 2 := by ring
  rw [hsum, ← neg_div] at h
  have hpi : Real.pi ^ (-(x - δ) / 2) ≤ Real.pi * Real.pi ^ (-x / 2) := by
    rw [show -(x - δ) / 2 = δ / 2 + (-x / 2) by ring, Real.rpow_add Real.pi_pos]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi) (show δ / 2 ≤ 1 by linarith)
  have hh := height_half_negative (δ := δ / 2) (by positivity) (by linarith) t
  rw [← neg_div] at hh
  rw [GammaFactorShift.norm_GammaReal, GammaFactorShift.norm_GammaReal]
  calc
    _ ≤ (Real.pi * Real.pi ^ (-x / 2)) *
        (C * (1 + |t / 2|) ^ (-δ / 2) * ‖Gamma (((x / 2 : ℝ) : ℂ) + I * (t / 2 : ℝ))‖) :=
      mul_le_mul hpi h (norm_nonneg _) (by positivity)
    _ ≤ (Real.pi * Real.pi ^ (-x / 2)) *
        (C * (2 * (1 + |t|) ^ (-δ / 2)) * ‖Gamma (((x / 2 : ℝ) : ℂ) + I * (t / 2 : ℝ))‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) (norm_nonneg _)
    _ = _ := by ring

/-- Uniform negative horizontal shifts, followed by vertical translation on the pole-free half-plane. -/
theorem exists_gammaFactor_negative_shift : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (δ t v : ℝ), 0 ≤ δ → δ ≤ 1 / 4 →
      ‖χ.gammaFactor (1 / 2 + I * t - (δ : ℂ) + I * v)‖ ≤
        C * (1 + |t|) ^ (-δ / 2) * Real.exp (6 * |v|) *
          ‖χ.gammaFactor (1 / 2 + I * t)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_GammaReal_negative_shift
  refine ⟨C, hC, ?_⟩
  intro q χ δ t v hδ hδ'
  have hb := GammaFactorShift.parityBase_bounds χ
  have h := hbound (GammaFactorShift.parityBase χ) δ t hb.1 hb.2 hδ hδ'
  have hv := GammaFactorShift.GammaReal_vertical_shift
    (x := GammaFactorShift.parityBase χ - δ) (by linarith) t v
  have hid : χ.gammaFactor (1 / 2 + I * t) =
      Gammaℝ ((GammaFactorShift.parityBase χ : ℂ) + I * t) := by
    simpa using GammaFactorShift.gammaFactor_eq_GammaReal χ 0 t
  have harg : (1 / 2 + I * t - (δ : ℂ) + I * v) =
      (((1 / 2 + (-δ) : ℝ) : ℂ) + I * ((t + v : ℝ) : ℂ)) := by push_cast; ring
  rw [harg, GammaFactorShift.gammaFactor_eq_GammaReal, hid]
  change ‖Gammaℝ (((GammaFactorShift.parityBase χ - δ : ℝ) : ℂ) + I * ((t + v : ℝ) : ℂ))‖ ≤ _
  calc
    _ ≤ Real.exp (6 * |v|) *
        ‖Gammaℝ (((GammaFactorShift.parityBase χ - δ : ℝ) : ℂ) + I * t)‖ := hv
    _ ≤ Real.exp (6 * |v|) * (C * (1 + |t|) ^ (-δ / 2) *
        ‖Gammaℝ ((GammaFactorShift.parityBase χ : ℂ) + I * t)‖) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by ring

end DirichletWeylBound.GammaFactorNegativeShift
