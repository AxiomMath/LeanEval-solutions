module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSplitCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

/-!
# Integrability of `conj F · gj` over `ℍ` (cusp decay at a rational cusp)

Support for `integrable_star_mul_gj`: a bound `‖F(z)‖ ≲ y (1+s²)` near the rational cusp `n/d`
(`z = w + n/d`, `s = Re w / Im w`, `y = Im w`), and an integrability criterion for functions on `ℍ` in the
split-ray coordinates `(s, y)` (`dμ = ds dy / y`).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi.GjIntegrable

open UpperHalfPlane MeasureTheory Set TernaryThetaDomainPairing
open scoped MatrixGroups

/-- Decay of `F` at the rational cusp `n/d`, in the form `‖F(w + n/d)‖ ≤ C (1 + s²) Im w`, `s = Re w / Im w`. -/
theorem cusp_bound {F : ℍ → ℂ} {B : ℝ} (hB : ∀ z, ‖F z‖ ≤ B) (hd : AllCuspDecay F)
    (n : ℤ) (d : ℕ) (hd0 : 0 < d) (hcop : IsCoprime n (d : ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z : ℍ, (z : ℂ) = (w : ℂ) + (n : ℂ) / d →
      ‖F z‖ ≤ C * (1 + (w.re / w.im) ^ 2) * w.im := by
  obtain ⟨a, b, hab⟩ := hcop
  let τ : SL(2, ℤ) := ⟨!![a, b; -(d : ℤ), n], by
    rw [Matrix.det_fin_two_of]; linarith⟩
  obtain ⟨A, hA, b', hb', Y, hY⟩ := hd τ⁻¹
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (UpperHalfPlane.mk I (by simp)))
  set Y' := max Y 1 with hY'
  have hY'pos : 0 < Y' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(d : ℝ) ^ 2 * (A / b' + B * Y'), by positivity, fun w z hz => ?_⟩
  have hy := w.im_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hden : Complex.normSq (UpperHalfPlane.denom τ z) = (d : ℝ) ^ 2 * (w.im ^ 2 * (1 + (w.re / w.im) ^ 2)) := by
    have h0 : UpperHalfPlane.denom τ z = -((d : ℂ) * w) := by
      rw [ModularGroup.denom_apply]
      have h1 : (τ 1 0 : ℂ) = -(d : ℂ) := by simp [τ]
      have h2 : (τ 1 1 : ℂ) = n := by simp [τ]
      rw [h1, h2, hz]
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
      ring
    rw [h0, Complex.normSq_neg, map_mul, Complex.normSq_natCast, Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp
    ring
  have hden_pos : 0 < (d : ℝ) ^ 2 * (w.im ^ 2 * (1 + (w.re / w.im) ^ 2)) := by positivity
  set s := w.re / w.im with hs
  set Q : ℝ := (d : ℝ) ^ 2 * (w.im * (1 + s ^ 2)) with hQ
  have hQpos : 0 < Q := by positivity
  have hI : (τ • z).im = 1 / Q := by
    have hzim : z.im = w.im := by
      have := congrArg Complex.im hz; simpa using this
    rw [ModularGroup.im_smul_eq_div_normSq, hden, hQ, hzim]
    field_simp
  have hFz : F z = F (τ⁻¹ • (τ • z)) := by rw [inv_smul_smul]
  have hgoal : (d : ℝ) ^ 2 * (A / b' + B * Y') * (1 + s ^ 2) * w.im = (A / b' + B * Y') * Q := by
    rw [hQ]; ring
  rw [hgoal]
  by_cases h : Y' ≤ (τ • z).im
  · have h1 := hY (τ • z) ((le_max_left _ _).trans h)
    rw [← hFz] at h1
    have hx : 0 < b' * (τ • z).im := by rw [hI]; positivity
    have h2 : Real.exp (-b' * (τ • z).im) ≤ (b' * (τ • z).im)⁻¹ := by
      have := Real.add_one_le_exp (b' * (τ • z).im)
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ hx (by linarith)
    have h3 : A * (b' * (τ • z).im)⁻¹ = A / b' * Q := by
      rw [hI]; field_simp
    calc ‖F z‖ ≤ A * Real.exp (-b' * (τ • z).im) := h1
      _ ≤ A * (b' * (τ • z).im)⁻¹ := mul_le_mul_of_nonneg_left h2 hA
      _ = A / b' * Q := h3
      _ ≤ (A / b' + B * Y') * Q := by
        apply mul_le_mul_of_nonneg_right _ hQpos.le
        have : 0 ≤ B * Y' := by positivity
        linarith
  · push Not at h
    rw [hI] at h
    have h1 : 1 < Y' * Q := by
      rw [div_lt_iff₀ hQpos] at h; linarith
    calc ‖F z‖ ≤ B := hB z
      _ ≤ B * (Y' * Q) := by nlinarith
      _ ≤ (A / b' + B * Y') * Q := by
        have : 0 ≤ A / b' * Q := by positivity
        nlinarith

open OriginalSplitCoordinates PoincareUnfolding in
/-- Converse of `OriginalSplitCoordinates.integrable`: integrability in split-ray coordinates gives integrability
on `ℍ`. -/
theorem integrable_of_integrand {f : ℍ → ℂ} (hf : Measurable f)
    (hG : Integrable (integrand f) (volume.prod (volume.restrict (Ioi (0 : ℝ))))) : Integrable f := by
  have hm : Measurable (fun p : ℝ × ℝ => complexLift f (⟨p.1, p.2⟩ : ℂ)) := by
    unfold complexLift
    refine Measurable.smul (show Measurable fun p : ℝ × ℝ => ((1 / p.2) ^ 2 : ℝ) by fun_prop) (hf.comp (CuspCoordinateMeasure.measurable_ofComplex.comp ?_))
    exact Complex.measurableEquivRealProd.symm.measurable
  have hc : Integrable (fun p : ℝ × ℝ => complexLift f (⟨p.1, p.2⟩ : ℂ))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hG.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with y hy hyp
      have := (MeasureTheory.integrable_comp_mul_left_iff
        (fun x : ℝ => complexLift f (⟨x, y⟩ : ℂ)) hyp.ne').mp
      refine this ((hy.const_mul ((y : ℂ)⁻¹)).congr (Filter.Eventually.of_forall fun x => ?_))
      have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyp.ne'
      simp only [integrand_cartesian]
      field_simp
    · apply hG.integral_norm_prod_right.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact slice_norm_integral f hy
  have hp : IntegrableOn (fun p : ℝ × ℝ => complexLift f (⟨p.1, p.2⟩ : ℂ)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] using hc
  have h := (Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (f := complexLift f) (s := Set.univ ×ˢ Set.Ioi (0 : ℝ))).mpr hp
  have h2 : IntegrableOn f Set.univ := by
    refine (hyperbolic_integrableOn_iff f Set.univ MeasurableSet.univ).mpr ?_
    rw [OriginalHyperbolicCoordinates.coe_univ]
    simpa only [MeasurableEquiv.image_symm] using h
  simpa using h2

theorem M0_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun s : ℝ => (2 + 3 * s ^ 2 + s ^ 4) * Real.exp (-a * s ^ 2)) := by
  have h0 := integrable_exp_neg_mul_sq ha
  have h2 := integrable_rpow_mul_exp_neg_mul_sq ha (s := 2) (by norm_num)
  have h4 := integrable_rpow_mul_exp_neg_mul_sq ha (s := 4) (by norm_num)
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h2 h4
  have := ((h0.const_mul 2).add (h2.const_mul 3)).add h4
  refine this.congr (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  ring

open OriginalSplitCoordinates in
theorem ray_re' (s : ℝ) {y : ℝ} (hy : 0 < y) : (ray s y).re = s * y := by
  simp only [ray, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨s * y, y⟩ : ℂ)) hy]
  rfl

open OriginalSplitCoordinates in
theorem ray_im' (s : ℝ) {y : ℝ} (hy : 0 < y) : (ray s y).im = y := by
  simp only [ray, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨s * y, y⟩ : ℂ)) hy]
  rfl

open OriginalSplitCoordinates in
/-- **Core integrability.**  `star (F (w + u)) · φ w` is integrable over `ℍ` for `u = n/d` rational, `F` bounded with
cusp decay, and `φ` measurable with the Gaussian bound `‖φ w‖ ≤ (1 + 2|x/y|) e^{−a (x/y)²}`. -/
theorem integrable_core {F : ℍ → ℂ} {B : ℝ} (hB : ∀ z, ‖F z‖ ≤ B) (hd : AllCuspDecay F)
    (n : ℤ) (d : ℕ) (hd0 : 0 < d) (hcop : IsCoprime n (d : ℤ)) {a : ℝ} (ha : 0 < a)
    (H : ℍ → ℍ) (hH : ∀ w, (H w : ℂ) = (w : ℂ) + (n : ℂ) / d) (φ : ℍ → ℂ)
    (hφ : ∀ w, ‖φ w‖ ≤ (1 + 2 * |w.re / w.im|) * Real.exp (-a * (w.re / w.im) ^ 2))
    (hm : Measurable (fun w => star (F (H w)) * φ w)) :
    Integrable (fun w => star (F (H w)) * φ w) := by
  refine integrable_of_integrand hm ?_
  obtain ⟨C, hC, hCb⟩ := cusp_bound hB hd n d hd0 hcop
  obtain ⟨A, hA, b, hb, Y, hY⟩ := hd 1
  set Y1 := max Y 1 with hY1
  have hY1pos : 0 < Y1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M0 : ℝ → ℝ := fun s => (2 + 3 * s ^ 2 + s ^ 4) * Real.exp (-a * s ^ 2) with hM0
  have hG : Integrable (fun p : ℝ × ℝ => C * M0 p.1 * (Ioc (0 : ℝ) Y1).indicator (fun _ => (1 : ℝ)) p.2 +
      A * M0 p.1 * Real.exp (-b * p.2)) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have h1 : Integrable (fun y : ℝ => (Ioc (0 : ℝ) Y1).indicator (fun _ => (1 : ℝ)) y)
        (volume.restrict (Ioi (0 : ℝ))) := by
      exact ((integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) Y1) (C := (1 : ℝ)) (by simp)).integrable_indicator
        measurableSet_Ioc).restrict
    have h2 : Integrable (fun y : ℝ => Real.exp (-b * y)) (volume.restrict (Ioi (0 : ℝ))) := by
      show IntegrableOn (fun y : ℝ => Real.exp (-b * y)) (Ioi (0 : ℝ))
      simpa using (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ => Real.exp (-y)) 0 hb).mpr
        (by simpa using integrableOn_exp_neg_Ioi 0)
    have hM := M0_integrable ha
    exact ((hM.const_mul C).mul_prod h1).add ((hM.const_mul A).mul_prod h2)
  refine hG.mono' (measurable_integrand hm).aestronglyMeasurable ?_
  have hpos : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))), 0 < p.2 :=
    (Measure.quasiMeasurePreserving_snd).ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with p hp
  obtain ⟨s, y⟩ := p
  simp only at hp
  have hre := ray_re' s hp
  have him := ray_im' s hp
  set w := ray s y with hw
  have hq : w.re / w.im = s := by rw [hre, him]; field_simp
  have hφw := hφ w
  rw [hq] at hφw
  have hHim : (H w).im = y := by
    have := congrArg Complex.im (hH w); simpa [him] using this
  have hFw := hCb w (H w) (hH w)
  rw [hq, him] at hFw
  have hnorm : ‖integrand (fun w => star (F (H w)) * φ w) (s, y)‖ = y⁻¹ * (‖F (H w)‖ * ‖φ w‖) := by
    rw [integrand, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, norm_mul, norm_star]
  rw [hnorm]
  have hM0nn : 0 ≤ M0 s := by positivity
  have hpoly : (1 + s ^ 2) * (1 + 2 * |s|) ≤ 2 + 3 * s ^ 2 + s ^ 4 := by
    have h1 : 2 * |s| ≤ 1 + s ^ 2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
    have h2 : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith [abs_nonneg s, sq_nonneg s]
  set m := (1 + 2 * |s|) * Real.exp (-a * s ^ 2) with hmdef
  have hm0 : 0 ≤ m := by positivity
  have hmM : (1 + s ^ 2) * m ≤ M0 s := by
    simp only [hM0, hmdef]
    nlinarith [Real.exp_pos (-a * s ^ 2)]
  have hmM' : m ≤ M0 s := by nlinarith [sq_nonneg s]
  have hexp : 0 ≤ Real.exp (-b * y) := (Real.exp_pos _).le
  have hind : 0 ≤ (Ioc (0 : ℝ) Y1).indicator (fun _ => (1 : ℝ)) y := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hy : y ≤ Y1
  · have hi : (Ioc (0 : ℝ) Y1).indicator (fun _ => (1 : ℝ)) y = 1 := Set.indicator_of_mem (show y ∈ Ioc (0 : ℝ) Y1 from ⟨hp, hy⟩) _
    rw [hi]
    have h1 : y⁻¹ * (‖F (H w)‖ * ‖φ w‖) ≤ C * M0 s := by
      calc y⁻¹ * (‖F (H w)‖ * ‖φ w‖) ≤ y⁻¹ * (C * (1 + s ^ 2) * y * m) := by
            gcongr
        _ = C * ((1 + s ^ 2) * m) := by field_simp
        _ ≤ C * M0 s := by gcongr
    have : 0 ≤ A * M0 s * Real.exp (-b * y) := by positivity
    linarith
  · push Not at hy
    have hi : (Ioc (0 : ℝ) Y1).indicator (fun _ => (1 : ℝ)) y = 0 := Set.indicator_of_notMem (by
      simp [hy.not_ge]) _
    rw [hi]
    have hYy : Y ≤ (H w).im := by rw [hHim]; exact (le_max_left _ _).trans hy.le
    have h1 := hY (H w) hYy
    rw [one_smul, hHim] at h1
    have hy1 : y⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hp]; exact (le_max_right _ _).trans hy.le
    calc y⁻¹ * (‖F (H w)‖ * ‖φ w‖) ≤ 1 * ((A * Real.exp (-b * y)) * m) := by
          gcongr
      _ ≤ (A * Real.exp (-b * y)) * M0 s := by
          rw [one_mul]; gcongr
      _ = _ := by ring

end DirichletWeylBound.POS.Unit.Xi.GjIntegrable
