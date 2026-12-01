module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaFactorNegativeShift

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2InteriorGamma

open Complex MeasureTheory Set Filter Metric
open scoped Topology

lemma real_Gamma_ratio_compact (a0 M : ℝ) (ha0 : 0 < a0) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ a b : ℝ, a ∈ Icc a0 M → b ∈ Icc a0 M →
      ‖Complex.Gamma (b : ℂ)‖ ≤ K * ‖Complex.Gamma (a : ℂ)‖ := by
  have hg : ContinuousOn Real.Gamma (Ioi 0) := by
    intro x hx
    change 0 < x at hx
    apply (Real.differentiableAt_Gamma ?_).continuousAt.continuousWithinAt
    intro n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma p.1)
      (Icc a0 M ×ˢ Icc a0 M) := by
    apply hg.comp continuous_fst.continuousOn
    intro p hp
    change 0 < p.1
    linarith [hp.1.1]
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma p.2)
      (Icc a0 M ×ˢ Icc a0 M) := by
    apply hg.comp continuous_snd.continuousOn
    intro p hp
    change 0 < p.2
    linarith [hp.2.1]
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma p.1 / Real.Gamma p.2)
      (Icc a0 M ×ˢ Icc a0 M) := by
    apply hnum.div hden
    intro p hp
    exact (Real.Gamma_pos_of_pos (by linarith [hp.2.1])).ne'
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro a b ha hb
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have hGa := Real.Gamma_pos_of_pos ha0
  have hGb := Real.Gamma_pos_of_pos hb0
  have hk := (hK (b, a) ⟨hb, ha⟩).trans (le_max_right 1 K)
  dsimp only at hk
  rw [Real.norm_eq_abs, abs_of_pos (div_pos hGb hGa), div_le_iff₀ hGa] at hk
  simpa [Complex.Gamma_ofReal, Real.norm_eq_abs, abs_of_pos hGa, abs_of_pos hGb] using hk

/-- A small positive real Gamma shift, uniformly on any compact positive strip. -/
lemma exp_ratio_factor_le {a0 a d : ℝ} (ha0 : 0 < a0) (ha : a0 ≤ a)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (t : ℝ) :
    Real.exp (d/a + d*Submission.GammaRatio.logFactor t a/2) ≤
      (Real.exp (max 1 a0⁻¹) * max 1 a0⁻¹) * (1+|t|)^d := by
  let U := max 1 a0⁻¹
  have hU : 1 ≤ U := le_max_left _ _
  have hUa : 1 ≤ U*a := by
    calc
      1 = a0⁻¹*a0 := (inv_mul_cancel₀ ha0.ne').symm
      _ ≤ U*a := mul_le_mul (le_max_right _ _) ha ha0.le (by dsimp [U]; positivity)
  have ha' : 0 < a := ha0.trans_le ha
  have hdUa : d/a ≤ U := (div_le_iff₀ ha').mpr (hd'.trans hUa)
  have ht : t^2/a^2 ≤ U^2*t^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha')).mpr
    have hsq : 1 ≤ (U*a)^2 := one_le_pow₀ hUa
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsq)]
  have hb : 1+t^2/a^2 ≤ (U*(1+|t|))^2 := by
    have hU0 : 0 ≤ U := by linarith
    nlinarith [sq_abs t, abs_nonneg t, sq_nonneg (U-1), mul_nonneg (sq_nonneg U) (abs_nonneg t)]
  have hlog : Submission.GammaRatio.logFactor t a ≤ 2*Real.log (U*(1+|t|)) := by
    have h := Real.log_le_log (by positivity : 0 < 1+t^2/a^2) hb
    rw [Real.log_pow] at h
    exact h
  calc
    _ ≤ Real.exp (U+Real.log (U*(1+|t|))*d) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hlog hd
      nlinarith
    _ = Real.exp U * (U^d * (1+|t|)^d) := by
      rw [Real.exp_add, ← Real.rpow_def_of_pos (by positivity : 0 < U*(1+|t|)), Real.mul_rpow (by positivity : 0 ≤ U) (by positivity)]
    _ ≤ Real.exp U * (U * (1+|t|)^d) := by
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le hU hd'
    _ = _ := by dsimp [U]; ring

lemma exists_Gamma_positive_shift (a0 M : ℝ) (ha0 : 0 < a0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a d t : ℝ, a0 ≤ a → a ≤ M → 0 ≤ d → d ≤ 1 →
      ‖Gamma (((a+d : ℝ) : ℂ)+I*t)‖ ≤ C*(1+|t|)^d*‖Gamma ((a : ℂ)+I*t)‖ := by
  obtain ⟨K,hK,hKb⟩ := real_Gamma_ratio_compact a0 (M+1) ha0
  let U := max 1 a0⁻¹
  refine ⟨Real.exp U*U*K, by dsimp [U]; positivity, ?_⟩
  intro a d t ha ha' hd hd'
  have hap : 0 < a := ha0.trans_le ha
  have hGa : 0 < ‖Gamma (a : ℂ)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by simpa using hap))
  have hg := Submission.GammaRatio.Gamma_ratio_le hap hd t
  have he := exp_ratio_factor_le ha0 ha hd hd' t
  have hk := hKb a (a+d) ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩
  apply le_of_mul_le_mul_right _ hGa
  calc
    _ ≤ Real.exp (d/a+d*Submission.GammaRatio.logFactor t a/2)*‖Gamma ((a+d : ℝ) : ℂ)‖*‖Gamma ((a : ℂ)+I*t)‖ := hg
    _ ≤ ((Real.exp U*U)*(1+|t|)^d)*(K*‖Gamma (a : ℂ)‖)*‖Gamma ((a : ℂ)+I*t)‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul he hk (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- Recurrence extends vertical Gamma translation to any fixed positive half-plane. -/
lemma Gamma_vertical_shift {a0 a : ℝ} (ha0 : 0 < a0) (ha : a0 ≤ a) (t v : ℝ) :
    ‖Gamma ((a : ℂ)+I*((t+v : ℝ) : ℂ))‖ ≤
      Real.exp ((12+a0⁻¹)*|v|)*‖Gamma ((a : ℂ)+I*t)‖ := by
  have hap : 0 < a := ha0.trans_le ha
  have hz (u : ℝ) : (a : ℂ)+I*u ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hn : 0 < ‖(a : ℂ)+I*((t+v : ℝ) : ℂ)‖ := norm_pos_iff.mpr (hz (t+v))
  have hlow : a0 ≤ ‖(a : ℂ)+I*((t+v : ℝ) : ℂ)‖ :=
    ha.trans (by simpa using Complex.re_le_norm ((a : ℂ)+I*((t+v : ℝ) : ℂ)))
  have hnorm : ‖(a : ℂ)+I*t‖ ≤ Real.exp (|v|/a0)*‖(a : ℂ)+I*((t+v : ℝ) : ℂ)‖ := by
    have htri : ‖(a : ℂ)+I*t‖ ≤ ‖(a : ℂ)+I*((t+v : ℝ) : ℂ)‖+|v| := by
      calc
        _ = ‖((a : ℂ)+I*((t+v : ℝ) : ℂ))-I*v‖ := by push_cast; congr 1; ring
        _ ≤ ‖(a : ℂ)+I*((t+v : ℝ) : ℂ)‖+‖I*(v : ℂ)‖ := norm_sub_le _ _
        _ = _ := by simp
    have hv : |v| ≤ (|v|/a0)*‖(a : ℂ)+I*((t+v : ℝ) : ℂ)‖ := by
      calc
        _ = (|v|/a0)*a0 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
    calc
      _ ≤ (1+|v|/a0)*‖(a : ℂ)+I*((t+v : ℝ) : ℂ)‖ := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (|v|/a0)]) hn.le
  have h := Submission.GammaVerticalShift.Gamma_vertical_shift (a := a+1) (by linarith) t v
  have he (u : ℝ) : (((a+1 : ℝ) : ℂ)+I*u) = ((a : ℂ)+I*u)+1 := by push_cast; ring
  rw [he (t+v), he t, Gamma_add_one _ (hz (t+v)), Gamma_add_one _ (hz t), norm_mul, norm_mul] at h
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ Real.exp (12*|v|)*(‖(a : ℂ)+I*t‖*‖Gamma ((a : ℂ)+I*t)‖) := h
    _ ≤ Real.exp (12*|v|)*((Real.exp (|v|/a0)*‖(a : ℂ)+I*((t+v : ℝ) : ℂ)‖)*‖Gamma ((a : ℂ)+I*t)‖) := by gcongr
    _ = _ := by rw [show (12+a0⁻¹)*|v| = 12*|v|+|v|/a0 by ring, Real.exp_add]; ring

/-- A negative real shift has the sharp negative height exponent away from Gamma poles. -/
lemma exists_Gamma_negative_shift (a0 M : ℝ) (ha0 : 0 < a0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a d t : ℝ, a0 ≤ a-d → a ≤ M → 0 ≤ d → d ≤ 1 →
      ‖Gamma (((a-d : ℝ) : ℂ)+I*t)‖ ≤ C*(1+|t|)^(-d)*‖Gamma ((a : ℂ)+I*t)‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_Gamma_positive_shift a0 M ha0
  refine ⟨(a0⁻¹+1)*C, by positivity, ?_⟩
  intro a d t ha ha' hd hd'
  have hap : 0 < a-d := ha0.trans_le ha
  have hz : ((a-d : ℝ) : ℂ)+I*t ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hrec := Gamma_add_one _ hz
  have harg : (((a-d : ℝ) : ℂ)+I*t)+1 = (((a+(1-d) : ℝ) : ℂ)+I*t) := by push_cast; ring
  rw [harg] at hrec
  have h := hbound a (1-d) t (by linarith) ha' (by linarith) (by linarith)
  rw [hrec, norm_mul] at h
  have hre : a-d ≤ ‖((a-d : ℝ) : ℂ)+I*t‖ := by simpa using re_le_norm (((a-d : ℝ) : ℂ)+I*t)
  have him : |t| ≤ ‖((a-d : ℝ) : ℂ)+I*t‖ := by simpa using abs_im_le_norm (((a-d : ℝ) : ℂ)+I*t)
  have hn : 1+|t| ≤ (a0⁻¹+1)*‖((a-d : ℝ) : ℂ)+I*t‖ := by
    have h1 : 1 ≤ a0⁻¹*‖((a-d : ℝ) : ℂ)+I*t‖ := by
      calc
        1 = a0⁻¹*a0 := (inv_mul_cancel₀ ha0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (ha.trans hre) (by positivity)
    nlinarith
  have hH : 0 < 1+|t| := by positivity
  have hp : (1+|t|)^(1-d) = (1+|t|)^(-d)*(1+|t|) := by
    rw [show 1-d = -d+1 by ring, Real.rpow_add hH, Real.rpow_one]
  rw [hp] at h
  apply le_of_mul_le_mul_right (a := 1+|t|) _ hH
  calc
    _ ≤ ‖Gamma (((a-d : ℝ) : ℂ)+I*t)‖*((a0⁻¹+1)*‖((a-d : ℝ) : ℂ)+I*t‖) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = (a0⁻¹+1)*(‖((a-d : ℝ) : ℂ)+I*t‖*‖Gamma (((a-d : ℝ) : ℂ)+I*t)‖) := by ring
    _ ≤ (a0⁻¹+1)*(C*((1+|t|)^(-d)*(1+|t|))*‖Gamma ((a : ℂ)+I*t)‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma GammaReal_vertical_shift {x0 x : ℝ} (hx0 : 0 < x0) (hx : x0 ≤ x) (t v : ℝ) :
    ‖Gammaℝ ((x : ℂ)+I*((t+v : ℝ) : ℂ))‖ ≤
      Real.exp ((6+x0⁻¹)*|v|)*‖Gammaℝ ((x : ℂ)+I*t)‖ := by
  rw [GammaFactorShift.norm_GammaReal, GammaFactorShift.norm_GammaReal]
  have h := Gamma_vertical_shift (a0 := x0/2) (by positivity) (by linarith : x0/2 ≤ x/2) (t/2) (v/2)
  rw [show t/2+v/2 = (t+v)/2 by ring] at h
  have he : (12+(x0/2)⁻¹)*|v/2| = (6+x0⁻¹)*|v| := by rw [abs_div]; norm_num; ring
  rw [he] at h
  calc
    _ ≤ Real.pi^(-x/2)*(Real.exp ((6+x0⁻¹)*|v|)*‖Gamma (((x/2 : ℝ) : ℂ)+I*(t/2 : ℝ))‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma exists_GammaReal_negative_shift (x0 M : ℝ) (hx0 : 0 < x0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x d t : ℝ, x0 ≤ x-d → x ≤ M → 0 ≤ d → d ≤ 1 →
      ‖Gammaℝ (((x-d : ℝ) : ℂ)+I*t)‖ ≤ C*(1+|t|)^(-d/2)*‖Gammaℝ ((x : ℂ)+I*t)‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_Gamma_negative_shift (x0/2) (M/2) (by positivity)
  refine ⟨2*Real.pi*C, by positivity, ?_⟩
  intro x d t hx hx' hd hd'
  have h := hbound (x/2) (d/2) (t/2) (by linarith) (by linarith) (by positivity) (by linarith)
  rw [show x/2-d/2 = (x-d)/2 by ring, ← neg_div] at h
  have hpi : Real.pi^(-(x-d)/2) ≤ Real.pi*Real.pi^(-x/2) := by
    rw [show -(x-d)/2 = d/2+(-x/2) by ring, Real.rpow_add Real.pi_pos]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi) (show d/2 ≤ 1 by linarith)
  have hh := GammaFactorNegativeShift.height_half_negative (δ := d/2) (by positivity) (by linarith) t
  rw [← neg_div] at hh
  rw [GammaFactorShift.norm_GammaReal, GammaFactorShift.norm_GammaReal]
  calc
    _ ≤ (Real.pi*Real.pi^(-x/2))*(C*(1+|t/2|)^(-d/2)*‖Gamma (((x/2 : ℝ) : ℂ)+I*(t/2 : ℝ))‖) :=
      mul_le_mul hpi h (norm_nonneg _) (by positivity)
    _ ≤ (Real.pi*Real.pi^(-x/2))*(C*(2*(1+|t|)^(-d/2))*‖Gamma (((x/2 : ℝ) : ℂ)+I*(t/2 : ℝ))‖) := by gcongr
    _ = _ := by ring

lemma exists_GammaReal_integer_shift (M : ℝ) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x t : ℝ, 0 < x → x ≤ M →
      ‖Gammaℝ (((x + 2 * m : ℝ) : ℂ) + I * t)‖ ≤
        C * (1 + |t|) ^ m * ‖Gammaℝ ((x : ℂ) + I * t)‖ := by
  induction m with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intros
      simp
  | succ m ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      refine ⟨C * (2 * (m : ℝ) + |M| + 1), by positivity, ?_⟩
      intro x t hx hx'
      have hx0 : 0 < x + 2 * (m : ℝ) := by positivity
      have hz : ((x + 2 * m : ℝ) : ℂ) + I * t ≠ 0 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_re] at hre
        linarith
      have hrec := Complex.Gammaℝ_add_two hz
      have harg : (((x + 2 * m : ℝ) : ℂ) + I * t) + 2 =
          ((x + 2 * (m + 1 : ℕ) : ℝ) : ℂ) + I * t := by
        push_cast
        ring
      rw [harg] at hrec
      have hnorm : ‖((x + 2 * m : ℝ) : ℂ) + I * t‖ ≤
          (2 * (m : ℝ) + |M| + 1) * (1 + |t|) := by
        calc
          _ ≤ ‖((x + 2 * m : ℝ) : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
          _ = x + 2 * (m : ℝ) + |t| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, norm_mul, norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ _ := by nlinarith [abs_nonneg t, abs_nonneg M, le_abs_self M, Nat.cast_nonneg (α := ℝ) m]
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      calc
        _ = (‖Gammaℝ (((x + 2 * m : ℝ) : ℂ) + I * t)‖ *
            ‖((x + 2 * m : ℝ) : ℂ) + I * t‖) / 2 / Real.pi := by
          rw [hrec, norm_div, norm_div, norm_mul]
          simp [abs_of_pos Real.pi_pos]
        _ ≤ ‖Gammaℝ (((x + 2 * m : ℝ) : ℂ) + I * t)‖ *
            ‖((x + 2 * m : ℝ) : ℂ) + I * t‖ :=
          (div_le_self (by positivity) hpi).trans (div_le_self (by positivity) (by norm_num))
        _ ≤ (C * (1 + |t|) ^ m * ‖Gammaℝ ((x : ℂ) + I * t)‖) *
            ((2 * (m : ℝ) + |M| + 1) * (1 + |t|)) :=
          mul_le_mul (hbound x t hx hx') hnorm (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring

end DirichletWeylBound.GL2InteriorGamma
