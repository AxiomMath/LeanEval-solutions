module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExtractionInputs
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.DiskMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedDisk
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianLocalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExtractionRadius
public import LeanEval.DirichletWeyl.WeylBoundDraft.RightLine
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianIntegrability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PointwiseExtraction

open Complex MeasureTheory Filter Set Metric
open scoped Topology

/-- Reflection and right-hand vertical mass control the mass of a small disk. -/
theorem disk_mass_le_of_reflection {f : ℂ → ℂ} {r M J : ℝ}
    (hr : 0 < r) (_hM : 0 ≤ M)
    (hf : ContinuousOn f {z : ℂ | |z.re| ≤ r})
    (hline : ∀ x : ℝ, 0 ≤ x → x ≤ r →
      Integrable (fun y : ℝ => ‖f ((x : ℂ) + I * y)‖ ^ 2) ∧
      (∫ y : ℝ, ‖f ((x : ℂ) + I * y)‖ ^ 2) ≤ J)
    (hreflect : ∀ x y : ℝ, 0 ≤ x → x ≤ r → |y| ≤ r →
      ‖f (((-x : ℝ) : ℂ) + I * y)‖ ^ 2 ≤ M * ‖f ((x : ℂ) + I * y)‖ ^ 2) :
    (∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2) ≤ 2 * r * max 1 M * J := by
  let F : ℝ × ℝ → ℝ := fun p => ‖f ((p.1 : ℂ) + I * p.2)‖ ^ 2
  have hFc : ContinuousOn F (Icc (-r) r ×ˢ Icc (-r) r) := by
    apply (hf.comp (by fun_prop) ?_).norm.pow
    intro p hp
    simpa using (abs_le.mpr hp.1)
  have hFi : IntegrableOn F (Icc (-r) r ×ˢ Icc (-r) r) :=
    hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hcoord (p : ℝ × ℝ) :
      measurableEquivRealProd.symm p = (p.1 : ℂ) + I * p.2 := by
    apply Complex.ext <;> simp
  have hchange := (volume_preserving_equiv_real_prod.symm
    measurableEquivRealProd).setIntegral_preimage_emb
      measurableEquivRealProd.symm.measurableEmbedding
      (fun z : ℂ => ‖f z‖ ^ 2) (ball (0 : ℂ) r)
  simp_rw [hcoord] at hchange
  have hsubset : (fun p : ℝ × ℝ => (p.1 : ℂ) + I * p.2) ⁻¹' ball (0 : ℂ) r ⊆
      Icc (-r) r ×ˢ Icc (-r) r := by
    intro p hp
    have hn : ‖(p.1 : ℂ) + I * p.2‖ < r := by simpa using hp
    have hre := (abs_re_le_norm ((p.1 : ℂ) + I * p.2)).trans hn.le
    have him := (abs_im_le_norm ((p.1 : ℂ) + I * p.2)).trans hn.le
    exact ⟨abs_le.mp (by simpa using hre), abs_le.mp (by simpa using him)⟩
  have hdisk : (∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2) ≤
      ∫ p in Icc (-r) r ×ˢ Icc (-r) r, F p := by
    rw [← hchange]
    exact setIntegral_mono_set hFi (Eventually.of_forall (fun p => sq_nonneg _))
      (Eventually.of_forall (fun p hp => hsubset (by
        change measurableEquivRealProd.symm p ∈ ball (0 : ℂ) r at hp
        rw [hcoord] at hp
        exact hp)))
  have hrow (x : ℝ) (hx : x ∈ Icc (-r) r) :
      (∫ y in Icc (-r) r, F (x, y)) ≤ max 1 M * J := by
    have hxabs : |x| ≤ r := abs_le.mpr hx
    have hi := (hline |x| (abs_nonneg x) hxabs).1
    have hj := (hline |x| (abs_nonneg x) hxabs).2
    have hc : Continuous (fun y : ℝ => f ((x : ℂ) + I * y)) := by
      apply hf.comp_continuous (by fun_prop)
      intro y
      simpa using hxabs
    have hip : IntegrableOn (fun y : ℝ => F (x, y)) (Icc (-r) r) :=
      (hc.norm.pow 2).continuousOn.integrableOn_Icc
    calc
      (∫ y in Icc (-r) r, F (x, y)) ≤
          ∫ y in Icc (-r) r, max 1 M * ‖f (((|x| : ℝ) : ℂ) + I * y)‖ ^ 2 := by
        apply setIntegral_mono_on hip ((hi.const_mul _).integrableOn) measurableSet_Icc
        intro y hy
        dsimp [F]
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0]
          exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
        · have hh := hreflect (-x) y (by linarith) (by linarith [hx.1])
            (abs_le.mpr hy)
          simp only [neg_neg] at hh
          rw [abs_of_neg hx0]
          exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      _ ≤ ∫ y : ℝ, max 1 M * ‖f (((|x| : ℝ) : ℂ) + I * y)‖ ^ 2 :=
        setIntegral_le_integral (hi.const_mul _)
          (Eventually.of_forall (fun y => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
            (sq_nonneg _)))
      _ ≤ max 1 M * J := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hj (le_trans (by norm_num) (le_max_left _ _))
  calc
    (∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2) ≤
        ∫ p in Icc (-r) r ×ˢ Icc (-r) r, F p := hdisk
    _ = ∫ x in Icc (-r) r, ∫ y in Icc (-r) r, F (x, y) := setIntegral_prod F hFi
    _ ≤ max 1 M * J * volume.real (Icc (-r) r) := by
      apply le_trans (le_abs_self _)
      rw [← Real.norm_eq_abs]
      apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      intro x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun y => sq_nonneg _))]
      exact hrow x hx
    _ = 2 * r * max 1 M * J := by
      rw [Real.volume_real_Icc_of_le (by linarith : -r ≤ r)]
      ring

/-- Gaussian damping converts an exponential vertical bound into strip decay. -/
theorem gaussian_decay_of_exponential {f : ℂ → ℂ} {A B : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 5 / 4 →
      ‖f z‖ ≤ A * Real.exp (B * |z.im|)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℝ, 0 < b ∧
      ∀ z : ℂ, -(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 5 / 4 →
        ‖f z * Complex.exp (z ^ 2)‖ ≤ K * Real.exp (-b * z.im ^ 2) := by
  refine ⟨A * Real.exp (2 + B ^ 2 / 2), by positivity, 1 / 2, by norm_num, ?_⟩
  intro z hz
  have hn : ‖Complex.exp (z ^ 2)‖ = Real.exp (z.re ^ 2 - z.im ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two]
  calc
    ‖f z * Complex.exp (z ^ 2)‖ = ‖f z‖ * Real.exp (z.re ^ 2 - z.im ^ 2) := by
      rw [norm_mul, hn]
    _ ≤ (A * Real.exp (B * |z.im|)) * Real.exp (z.re ^ 2 - z.im ^ 2) :=
      mul_le_mul_of_nonneg_right (hbound z hz) (Real.exp_nonneg _)
    _ = A * Real.exp (B * |z.im| + z.re ^ 2 - z.im ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ A * Real.exp (2 + B ^ 2 / 2 - (1 / 2) * z.im ^ 2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
      have hx : z.re ^ 2 ≤ 2 := by nlinarith [hz.1, hz.2]
      nlinarith [sq_nonneg (|z.im| - B), sq_abs z.im]
    _ = (A * Real.exp (2 + B ^ 2 / 2)) * Real.exp (-(1 / 2) * z.im ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

noncomputable def localizedLFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) : ℂ :=
  weightedLFunction χ (z + I * t) * Complex.exp (z ^ 2)

theorem differentiableOn_localizedLFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    DifferentiableOn ℂ (localizedLFunction χ t) StripL2.wideStrip := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hn : 1 + (z + I * t) ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp only [add_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_self, add_zero, zero_re] at hre
    dsimp [StripL2.wideStrip] at hz
    linarith [hz.1]
  have hw := differentiableAt_weightedLFunction χ hχ hn
  change DifferentiableAt ℂ (fun w : ℂ => weightedLFunction χ (w + I * t) * Complex.exp (w ^ 2)) z
  have ht : DifferentiableAt ℂ (fun w : ℂ => w + I * t) z := by fun_prop
  have he : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w ^ 2)) z := by fun_prop
  exact (hw.comp z ht).mul he

theorem localizedLFunction_gaussian_decay
    (hgrowth : LFunctionVerticalGrowth) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hχ : χ ≠ 1) (t : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ b : ℝ, 0 < b ∧
      ∀ z : ℂ, -(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 5 / 4 →
        ‖localizedLFunction χ t z‖ ≤ A * Real.exp (-b * z.im ^ 2) := by
  obtain ⟨A, B, hA, hB, hb⟩ := hgrowth q χ hp hχ
  apply gaussian_decay_of_exponential (A := A ^ 3 * Real.exp (3 * B * |t|))
    (B := 3 * B) (by positivity)
  intro z hz
  have hzeta : z + I * t = (z.re : ℂ) + I * ((z.im + t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hw : ‖(z + I * t) / (1 + (z + I * t))‖ ≤ 1 := by
    have hh := norm_rational_weight_sq_le_one z.re (z.im + t) (by linarith [hz.1])
    rw [← hzeta] at hh
    nlinarith [norm_nonneg ((z + I * t) / (1 + (z + I * t)))]
  have hl := hb (1 / 2 + (z + I * t)) (by norm_num; linarith [hz.1])
    (by norm_num; linarith [hz.2])
  have him : (1 / 2 + (z + I * t)).im = z.im + t := by simp
  rw [him] at hl
  have hex : Real.exp (B * |z.im + t|) ≤ Real.exp (B * (|z.im| + |t|)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le _ _) hB.le)
  calc
    ‖weightedLFunction χ (z + I * t)‖ =
        ‖(z + I * t) / (1 + (z + I * t))‖ * ‖χ.LFunction (1 / 2 + (z + I * t))‖ ^ 3 := by
      simp only [weightedLFunction, norm_mul, norm_pow]
    _ ≤ ‖χ.LFunction (1 / 2 + (z + I * t))‖ ^ 3 :=
      mul_le_of_le_one_left (by positivity) hw
    _ ≤ (A * Real.exp (B * (|z.im| + |t|))) ^ 3 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (hl.trans (mul_le_mul_of_nonneg_left hex hA.le)) 3
    _ = A ^ 3 * Real.exp (3 * B * |t|) * Real.exp (3 * B * |z.im|) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem localized_norm_sq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t x y : ℝ) :
    ‖localizedLFunction χ t ((x : ℂ) + I * y)‖ ^ 2 =
      ‖((x : ℂ) + I * ((y + t : ℝ) : ℂ)) /
        (1 + ((x : ℂ) + I * ((y + t : ℝ) : ℂ)))‖ ^ 2 *
      ‖χ.LFunction (1 / 2 + ((x : ℂ) + I * ((y + t : ℝ) : ℂ)))‖ ^ 6 *
      Real.exp (2 * x ^ 2 - 2 * y ^ 2) := by
  have hz : (x : ℂ) + I * y + I * t = (x : ℂ) + I * ((y + t : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [localizedLFunction, weightedLFunction, hz, norm_mul, mul_pow,
    norm_pow, gaussian_norm_sq]
  ring

theorem localized_reflection_of_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t x y K : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4)
    (hL : ‖χ.LFunction (1 / 2 + (((-x : ℝ) : ℂ) + I * ((y + t : ℝ) : ℂ)))‖ ≤
      K * ‖χ.LFunction (1 / 2 + ((x : ℂ) + I * ((y + t : ℝ) : ℂ)))‖) :
    ‖localizedLFunction χ t (((-x : ℝ) : ℂ) + I * y)‖ ^ 2 ≤
      ((25 / 9 : ℝ) * K ^ 6) * ‖localizedLFunction χ t ((x : ℂ) + I * y)‖ ^ 2 := by
  rw [localized_norm_sq, localized_norm_sq, neg_sq]
  have hw := rational_weight_reflection x (y + t) hx0 hx1
  have hw' : ‖(((-x : ℝ) : ℂ) + I * ((y + t : ℝ) : ℂ)) /
      (1 + (((-x : ℝ) : ℂ) + I * ((y + t : ℝ) : ℂ)))‖ ^ 2 ≤
      (25 / 9 : ℝ) * ‖((x : ℂ) + I * ((y + t : ℝ) : ℂ)) /
      (1 + ((x : ℂ) + I * ((y + t : ℝ) : ℂ)))‖ ^ 2 := by
    simpa only [norm_div, div_pow] using hw
  have hl := pow_le_pow_left₀ (norm_nonneg _) hL 6
  rw [mul_pow] at hl
  have hm := mul_le_mul hw' hl (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg (2 * x ^ 2 - 2 * y ^ 2))
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_) <;> ring

theorem localized_axis_mass_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    (∫ y : ℝ, ‖localizedLFunction χ t (I * y)‖ ^ 2) ≤ gaussianSixthMoment q χ t := by
  have hnorm (y : ℝ) : ‖localizedLFunction χ t (I * y)‖ ^ 2 =
      Real.exp (-2 * y ^ 2) * weightedSixth q χ (y + t) := by
    have hz : I * (y : ℂ) + I * t = I * ((y + t : ℝ) : ℂ) := by push_cast; ring
    simp only [localizedLFunction, hz, norm_mul, mul_pow, norm_weightedLFunction_axis_sq]
    have hg := gaussian_norm_sq 0 y
    simp only [ofReal_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_sub, mul_pow] at hg
    rw [hg, neg_mul]
    ring
  simp_rw [hnorm]
  have hi := (integrable_gaussian_weightedSixth χ hχ (by norm_num : (0 : ℝ) < 2) t).comp_add_right t
  have hj := (integrable_gaussian_weightedSixth χ hχ (by norm_num : (0 : ℝ) < 1) t).comp_add_right t
  simp only [add_sub_cancel_right, neg_one_mul] at hi hj
  calc
    (∫ y : ℝ, Real.exp (-2 * y ^ 2) * weightedSixth q χ (y + t)) ≤
        ∫ y : ℝ, Real.exp (-y ^ 2) * weightedSixth q χ (y + t) := by
      apply integral_mono hi hj
      intro y
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (weightedSixth_nonneg χ _)
      nlinarith [sq_nonneg y]
    _ = gaussianSixthMoment q χ t := by
      unfold gaussianSixthMoment
      have hh := integral_add_right_eq_self (μ := volume)
        (fun u : ℝ => Real.exp (-(u - t) ^ 2) * weightedSixth q χ u) t
      simpa only [add_sub_cancel_right] using hh

noncomputable def rightBoundaryConstant : ℝ :=
  rightLineMajorant (3 / 2) ^ 6 * Real.exp 2 * ∫ y : ℝ, Real.exp (-2 * y ^ 2)

theorem rightBoundaryConstant_nonneg : 0 ≤ rightBoundaryConstant := by
  unfold rightBoundaryConstant
  exact mul_nonneg (by positivity) (integral_nonneg (fun _ => Real.exp_nonneg _))

theorem localized_right_mass_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hi : Integrable (fun y : ℝ => ‖localizedLFunction χ t (1 + I * y)‖ ^ 2)) :
    (∫ y : ℝ, ‖localizedLFunction χ t (1 + I * y)‖ ^ 2) ≤ rightBoundaryConstant := by
  have hg := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul
    (rightLineMajorant (3 / 2) ^ 6 * Real.exp 2)
  unfold rightBoundaryConstant
  rw [← integral_const_mul]
  apply integral_mono hi hg
  intro y
  have hh := localized_norm_sq χ t 1 y
  simp only [ofReal_one, one_pow, mul_one] at hh
  dsimp only
  rw [hh]
  have hw := norm_rational_weight_sq_le_one 1 (y + t) (by norm_num)
  simp only [ofReal_one] at hw
  have hl := norm_LFunction_le_rightLineMajorant (by norm_num : (1 : ℝ) < 3 / 2)
    χ (s := 1 / 2 + (1 + I * ((y + t : ℝ) : ℂ))) (by norm_num)
  have hl6 := pow_le_pow_left₀ (norm_nonneg _) hl 6
  calc
    _ ≤ rightLineMajorant (3 / 2) ^ 6 * Real.exp (2 - 2 * y ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact (mul_le_of_le_one_left (by positivity) hw).trans hl6
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem localized_axis_mass_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∫ y : ℝ, ‖localizedLFunction χ t (I * y)‖ ^ 2) =
      ∫ u : ℝ, Real.exp (-2 * (u - t) ^ 2) * weightedSixth q χ u := by
  have hn (y : ℝ) : ‖localizedLFunction χ t (I * y)‖ ^ 2 =
      Real.exp (-2 * y ^ 2) * weightedSixth q χ (y + t) := by
    have hz : I * (y : ℂ) + I * t = I * ((y + t : ℝ) : ℂ) := by push_cast; ring
    simp only [localizedLFunction, hz, norm_mul, mul_pow, norm_weightedLFunction_axis_sq]
    have hg := gaussian_norm_sq 0 y
    simp only [ofReal_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_sub, mul_pow] at hg
    rw [hg, neg_mul]
    ring
  simp_rw [hn]
  have hh := integral_add_right_eq_self (μ := volume)
    (fun u : ℝ => Real.exp (-2 * (u - t) ^ 2) * weightedSixth q χ u) t
  simpa only [add_sub_cancel_right] using hh

theorem localized_axis_mass_le_shift {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (a t : ℝ) :
    (∫ y : ℝ, ‖localizedLFunction χ a (I * y)‖ ^ 2) ≤
      Real.exp (2 * (a - t) ^ 2) * gaussianSixthMoment q χ t := by
  rw [localized_axis_mass_eq]
  unfold gaussianSixthMoment
  rw [← integral_const_mul]
  have hi := integrable_gaussian_weightedSixth χ hχ (by norm_num : (0 : ℝ) < 2) a
  have hj := (integrable_gaussian_weightedSixth χ hχ (by norm_num : (0 : ℝ) < 1) t).const_mul
    (Real.exp (2 * (a - t) ^ 2))
  simp only [neg_one_mul] at hj
  apply integral_mono hi hj
  intro u
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (weightedSixth_nonneg χ u)
  nlinarith [sq_nonneg ((u - a) - (a - t))]

theorem localized_disk_mass_le {q : ℕ} [NeZero q]
    (hgrowth : LFunctionVerticalGrowth)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (t r M J : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) (hM : 0 ≤ M)
    (haxis : (∫ y : ℝ, ‖localizedLFunction χ t (I * y)‖ ^ 2) ≤ J)
    (hreflect : ∀ x y : ℝ, 0 ≤ x → x ≤ r → |y| ≤ r →
      ‖localizedLFunction χ t (((-x : ℝ) : ℂ) + I * y)‖ ^ 2 ≤
        M * ‖localizedLFunction χ t ((x : ℂ) + I * y)‖ ^ 2) :
    (∫ z in ball (0 : ℂ) r, ‖localizedLFunction χ t z‖ ^ 2) ≤
      2 * r * max 1 M * (J + rightBoundaryConstant) := by
  have hd := differentiableOn_localizedLFunction χ hχ t
  have hs := StripL2.gaussian_strip_l2 (localizedLFunction χ t) hd
    (localizedLFunction_gaussian_decay hgrowth χ hp hχ t)
  have hb := localized_right_mass_le χ t hs.2.1
  apply disk_mass_le_of_reflection hr0 hM _ _ hreflect
  · apply hd.continuousOn.mono
    intro z hz
    have hz' := abs_le.mp (show |z.re| ≤ r from hz)
    constructor <;> linarith [hz'.1, hz'.2]
  · intro x hx0 hx1
    have hh := hs.2.2 x hx0 (by linarith)
    exact ⟨hh.1, hh.2.trans (add_le_add haxis hb)⟩

noncomputable def reflectionConstant (C D α : ℝ) : ℝ :=
  (25 / 9 : ℝ) * C ^ 6 * Real.exp (3 * D / (8 * α))

theorem reflectionConstant_nonneg (C D α : ℝ) : 0 ≤ reflectionConstant C D α := by
  unfold reflectionConstant
  positivity

theorem localized_uniform_reflection {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {C D α Q : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hα : 0 < α) (hQ : 1 ≤ Q)
    (hreflection : ∀ x u : ℝ, 0 ≤ x → x ≤ 1 / 4 →
      ‖χ.LFunction ((1 / 2 - x : ℝ) + I * u)‖ ≤
        C * ((q : ℝ) * (1 + |u|)) ^ (D * x) *
          ‖χ.LFunction ((1 / 2 + x : ℝ) + I * u)‖)
    (a x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ extractionRadius Q α)
    (hbase : (q : ℝ) * (1 + |y + a|) ≤ Q) :
    ‖localizedLFunction χ a (((-x : ℝ) : ℂ) + I * y)‖ ^ 2 ≤
      reflectionConstant C D α * ‖localizedLFunction χ a ((x : ℂ) + I * y)‖ ^ 2 := by
  have hr := extractionRadius_le hQ hα.le
  have hpow : ((q : ℝ) * (1 + |y + a|)) ^ (D * x) ≤
      Q ^ (D * extractionRadius Q α) :=
    (Real.rpow_le_rpow (by positivity) hbase (mul_nonneg hD hx0)).trans
      (Real.rpow_le_rpow_of_exponent_le hQ (mul_le_mul_of_nonneg_left hx1 hD))
  have hL := hreflection x (y + a) hx0 (by linarith)
  have hm : ((1 / 2 - x : ℝ) : ℂ) + I * ((y + a : ℝ) : ℂ) =
      1 / 2 + (((-x : ℝ) : ℂ) + I * ((y + a : ℝ) : ℂ)) := by push_cast; ring
  have hp : ((1 / 2 + x : ℝ) : ℂ) + I * ((y + a : ℝ) : ℂ) =
      1 / 2 + ((x : ℂ) + I * ((y + a : ℝ) : ℂ)) := by push_cast; ring
  rw [hm, hp] at hL
  have hL' := hL.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hC) (norm_nonneg _))
  have hs := localized_reflection_of_LFunction χ a x y
    (C * Q ^ (D * extractionRadius Q α)) hx0 (by linarith) hL'
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he : (Q ^ (D * extractionRadius Q α)) ^ 6 =
      Q ^ (6 * D * extractionRadius Q α) := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Q)]
    congr 1
    ring
  rw [mul_pow, he]
  unfold reflectionConstant
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (radius_reflection_power_bound hQ hα hD) (by positivity)

noncomputable def diskConstant (C D α : ℝ) : ℝ :=
  2 * max 1 (reflectionConstant C D α) * (Real.exp 2 + rightBoundaryConstant)

theorem diskConstant_nonneg (C D α : ℝ) : 0 ≤ diskConstant C D α := by
  unfold diskConstant
  exact mul_nonneg (by positivity) (add_nonneg (Real.exp_nonneg _) rightBoundaryConstant_nonneg)

theorem localized_disk_mass_uniform {q : ℕ} [NeZero q]
    (hgrowth : LFunctionVerticalGrowth)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    {C D α : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hα : 0 < α)
    (hreflection : ∀ x u : ℝ, 0 ≤ x → x ≤ 1 / 4 →
      ‖χ.LFunction ((1 / 2 - x : ℝ) + I * u)‖ ≤
        C * ((q : ℝ) * (1 + |u|)) ^ (D * x) *
          ‖χ.LFunction ((1 / 2 + x : ℝ) + I * u)‖)
    (a t : ℝ) (ha : |a| ≤ |t|) (hat : |a - t| ≤ 1) :
    (∫ z in ball (0 : ℂ) (extractionRadius ((q : ℝ) * (2 + |t|)) α),
      ‖localizedLFunction χ a z‖ ^ 2) ≤
      diskConstant C D α * extractionRadius ((q : ℝ) * (2 + |t|)) α *
        (1 + gaussianSixthMoment q χ t) := by
  let Q : ℝ := (q : ℝ) * (2 + |t|)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [abs_nonneg t]
  have hr0 := extractionRadius_pos (α := α) hQ
  have hr1 := extractionRadius_le hQ hα.le
  have hG := gaussianSixthMoment_nonneg χ t
  have haxis : (∫ y : ℝ, ‖localizedLFunction χ a (I * y)‖ ^ 2) ≤
      Real.exp 2 * gaussianSixthMoment q χ t := by
    apply (localized_axis_mass_le_shift χ hχ a t).trans
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hG
    have hh := abs_le.mp hat
    nlinarith [hh.1, hh.2]
  have href (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ extractionRadius Q α)
      (hy : |y| ≤ extractionRadius Q α) :
      ‖localizedLFunction χ a (((-x : ℝ) : ℂ) + I * y)‖ ^ 2 ≤
        reflectionConstant C D α * ‖localizedLFunction χ a ((x : ℂ) + I * y)‖ ^ 2 := by
    apply localized_uniform_reflection χ hC hD hα hQ hreflection a x y hx0 hx1
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    have hh := abs_add_le y a
    linarith
  have hm := localized_disk_mass_le hgrowth χ hp hχ a (extractionRadius Q α)
    (reflectionConstant C D α) (Real.exp 2 * gaussianSixthMoment q χ t)
    hr0 (by linarith) (reflectionConstant_nonneg C D α) haxis href
  have hi : Real.exp 2 * gaussianSixthMoment q χ t + rightBoundaryConstant ≤
      (Real.exp 2 + rightBoundaryConstant) * (1 + gaussianSixthMoment q χ t) := by
    nlinarith [Real.exp_nonneg (2 : ℝ),
      mul_nonneg rightBoundaryConstant_nonneg hG]
  apply hm.trans
  have hh := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2 * extractionRadius Q α * max 1 (reflectionConstant C D α) by positivity)
  convert hh using 1
  dsimp [diskConstant, Q]
  ring

theorem diffContOnCl_localized_ball {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    DiffContOnCl ℂ (localizedLFunction χ t) (ball (0 : ℂ) r) := by
  have hd := differentiableOn_localizedLFunction χ hχ t
  have hsub : closedBall (0 : ℂ) r ⊆ StripL2.wideStrip := by
    intro z hz
    have hn : ‖z‖ ≤ r := by simpa using hz
    have hre := abs_le.mp ((abs_re_le_norm z).trans hn)
    constructor <;> linarith [hre.1, hre.2]
  refine ⟨hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  rw [closure_ball _ hr0.ne']
  exact hd.continuousOn.mono hsub

theorem sixth_power_le_of_disk_mass_far {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {t r K V : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) (ht : r / 2 ≤ |t|)
    (harea : (∫ z in ball (0 : ℂ) r, ‖localizedLFunction χ t z‖ ^ 2) ≤ K * r * V) :
    r ^ 3 * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤ (5 / Real.pi) * K * V := by
  have hm := Submission.AnalyticBasics.norm_pow_le_disk_integral hr0
    (diffContOnCl_localized_ball χ hχ t hr0 hr1) 2
  simp only [localizedLFunction, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Complex.exp_zero, mul_one, norm_weightedLFunction_axis_sq] at hm
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have ht2 : r ^ 2 ≤ 4 * t ^ 2 := by
    have hh := mul_self_le_mul_self (by positivity : 0 ≤ r / 2) ht
    nlinarith [sq_abs t]
  have hw : r ^ 2 ≤ 5 * eisensteinWeight t := by
    unfold eisensteinWeight
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hr2 (sq_nonneg t)]
  have hwF := mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg
    (χ.LFunction (1 / 2 + I * t))) 6)
  have hh := mul_le_mul_of_nonneg_left hwF (mul_nonneg Real.pi_pos.le (sq_nonneg r))
  unfold weightedSixth at hm
  change Real.pi * r ^ 2 * (eisensteinWeight t * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6) ≤
    (∫ z in ball (0 : ℂ) r, ‖localizedLFunction χ t z‖ ^ 2) at hm
  have hmain : r * (Real.pi * r ^ 3 * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6) ≤
      r * (5 * K * V) := by nlinarith [harea]
  have hc := (mul_le_mul_iff_right₀ hr0).mp hmain
  have hh' : r ^ 3 * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤ (5 * K * V) / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by nlinarith [hc])
  convert hh' using 1
  ring

theorem diffContOnCl_unweighted_ball {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    DiffContOnCl ℂ (unweightedGaussian χ) (ball (0 : ℂ) r) := by
  have hd : DifferentiableOn ℂ (unweightedGaussian χ) StripL2.wideStrip := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_unweightedGaussian χ hχ
    intro he
    have hre := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at hre
    dsimp [StripL2.wideStrip] at hz
    linarith [hz.1]
  have hsub : closedBall (0 : ℂ) r ⊆ StripL2.wideStrip := by
    intro z hz
    have hn : ‖z‖ ≤ r := by simpa using hz
    have hre := abs_le.mp ((abs_re_le_norm z).trans hn)
    constructor <;> linarith [hre.1, hre.2]
  refine ⟨hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  rw [closure_ball _ hr0.ne']
  exact hd.continuousOn.mono hsub

theorem sixth_power_le_of_disk_mass_near {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {t r K V : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) (ht : |t| ≤ r / 2)
    (harea : (∫ z in ball (0 : ℂ) r, ‖localizedLFunction χ 0 z‖ ^ 2) ≤ K * r * V) :
    r ^ 3 * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
      (256 * Real.exp 2 / Real.pi) * K * V := by
  have ht' : ‖I * (t : ℂ)‖ ≤ r / 2 := by simpa using ht
  have hm := Submission.AnalyticBasics.weighted_disk_evaluation hr0
    (diffContOnCl_unweighted_ball χ hχ hr0 hr1) ht'
  have hid : (∫ z in ball (0 : ℂ) r, ‖z * unweightedGaussian χ z‖ ^ 2) =
      ∫ z in ball (0 : ℂ) r, ‖localizedLFunction χ 0 z‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    simp [mul_unweightedGaussian, localizedLFunction]
  rw [hid] at hm
  have hmass := hm.trans (mul_le_mul_of_nonneg_left harea (by positivity : 0 ≤ 128 / Real.pi))
  have hL := norm_critical_pow_six_le_unweightedGaussian χ t (by linarith : |t| ≤ 1 / 2)
  have hh : r * (r ^ 3 * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6) ≤
      r * ((256 * Real.exp 2 / Real.pi) * K * V) := by
    calc
      _ = r ^ 4 * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 := by ring
      _ ≤ r ^ 4 * ((2 * Real.exp 2) * ‖unweightedGaussian χ (I * t)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (2 * Real.exp 2) * (r ^ 4 * ‖unweightedGaussian χ (I * t)‖ ^ 2) := by ring
      _ ≤ (2 * Real.exp 2) * ((128 / Real.pi) * (K * r * V)) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ hr0).mp hh

/-- The explicit reflection and vertical-growth inputs imply weighted pointwise extraction. -/
theorem weightedPointwiseExtraction_of_reflection_and_growth
    (hreflection : LFunctionReflectionBound) (hgrowth : LFunctionVerticalGrowth) :
    WeightedPointwiseExtraction := by
  intro ρ hρ
  obtain ⟨C, D, hC, hD, href⟩ := hreflection
  let α : ℝ := ρ / 3
  have hα : 0 < α := by dsimp [α]; positivity
  let K : ℝ := diskConstant C D α
  have hK : 0 ≤ K := diskConstant_nonneg C D α
  let A : ℝ := max (5 / Real.pi) (256 * Real.exp 2 / Real.pi) * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨4096 * A * (2 : ℝ) ^ ρ, by positivity, ?_⟩
  intro q _hq _ χ hp hχ t
  let Q : ℝ := (q : ℝ) * (2 + |t|)
  let P : ℝ := (q : ℝ) * (1 + |t|)
  let r : ℝ := extractionRadius Q α
  let V : ℝ := 1 + gaussianSixthMoment q χ t
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [abs_nonneg t]
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hr0 : 0 < r := extractionRadius_pos hQ
  have hr1 : r ≤ 1 / 4 := (extractionRadius_le hQ hα.le).trans (by norm_num)
  have hV : 0 ≤ V := by dsimp [V]; linarith [gaussianSixthMoment_nonneg χ t]
  have hscaled : r ^ 3 * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤ A * V := by
    by_cases ht : r / 2 ≤ |t|
    · have harea : (∫ z in ball (0 : ℂ) r, ‖localizedLFunction χ t z‖ ^ 2) ≤ K * r * V :=
        localized_disk_mass_uniform hgrowth χ hp hχ hC.le hD.le hα (href q χ hp)
          t t le_rfl (by simp)
      apply (sixth_power_le_of_disk_mass_far χ hχ hr0 hr1 ht harea).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK) hV
    · have ht' : |t| ≤ r / 2 := le_of_lt (lt_of_not_ge ht)
      have harea : (∫ z in ball (0 : ℂ) r, ‖localizedLFunction χ 0 z‖ ^ 2) ≤ K * r * V := by
        apply localized_disk_mass_uniform hgrowth χ hp hχ hC.le hD.le hα (href q χ hp)
        · simp
        · simp only [zero_sub, abs_neg]
          linarith
      apply (sixth_power_le_of_disk_mass_near χ hχ hr0 hr1 ht' harea).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hK) hV
  have hinv : (r⁻¹) ^ 3 * r ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow]
  have hpoint : ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤ (r⁻¹) ^ 3 * A * V := by
    calc
      _ = (r⁻¹) ^ 3 * (r ^ 3 * ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6) := by
        rw [← mul_assoc, hinv, one_mul]
      _ ≤ (r⁻¹) ^ 3 * (A * V) := mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = _ := by ring
  have hir : (r⁻¹) ^ 3 = 4096 * Q ^ ρ := by
    dsimp [r]
    rw [extractionRadius_inv_cube hQpos]
    congr 2
    dsimp [α]
    ring
  rw [hir] at hpoint
  have hQP : Q ≤ 2 * P := by dsimp [Q, P]; nlinarith [mul_nonneg (Nat.cast_nonneg q) (abs_nonneg t)]
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpw : Q ^ ρ ≤ (2 : ℝ) ^ ρ * P ^ ρ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hP]
    exact Real.rpow_le_rpow hQpos.le hQP hρ.le
  calc
    ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤ 4096 * Q ^ ρ * A * V := hpoint
    _ ≤ 4096 * ((2 : ℝ) ^ ρ * P ^ ρ) * A * V := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpw (by norm_num)) hA) hV
    _ = (4096 * A * (2 : ℝ) ^ ρ) * ((q : ℝ) * (1 + |t|)) ^ ρ *
        (1 + gaussianSixthMoment q χ t) := by dsimp [P, V]; ring

end DirichletWeylBound.PointwiseExtraction
