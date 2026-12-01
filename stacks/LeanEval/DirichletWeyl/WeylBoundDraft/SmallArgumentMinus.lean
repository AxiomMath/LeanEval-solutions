module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModifiedIContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIKConnection
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusDecay

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SmallArgumentMinus

open Complex MeasureTheory Set Filter CoupledPlusInterior
open scoped Topology

noncomputable def iIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x t : ℝ) : ℂ :=
  ModifiedIContour.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t *
    GL2AFEWeight.weight χ 1 t y₁ * GL2AFEWeight.weight χ 2 t y₂

noncomputable def rotatedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ x : ℝ) (w : ℂ) : ℂ :=
  ModifiedIContour.rotatedKernel T x w * GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁ *
    GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂

lemma differentiableOn_rotatedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    DifferentiableOn ℂ (rotatedJet χ l m T y₁ y₂ x) {w : ℂ | w.re ∈ Icc 0 (1/2-δ)} := by
  intro w hw
  have hz := GL2InteriorWeight.closedStrip_subset hδ (rotated_mem_closedStrip hw)
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w (by fun_prop)
  have hk : DifferentiableOn ℂ (ModifiedIContour.rotatedKernel T x) {w : ℂ | w.re ∈ Icc 0 (1/2-δ)} :=
    (ModifiedIContour.differentiableOn_rotatedKernel (T := T) hx).mono (fun w hw => ⟨hw.1,by linarith [hw.2]⟩)
  exact ((hk w hw).mul h₁.differentiableWithinAt).mul h₂.differentiableWithinAt

lemma exists_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0 : ℝ) (1/2-δ), ∀ u : ℝ, ‖rotatedJet χ l m T y₁ y₂ x ((c : ℂ)+(u : ℂ)*I)‖ ≤ g u) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := exists_scaledJet_bound hδ hδ' 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := exists_scaledJet_bound hδ hδ' 2 (by norm_num) m
  obtain ⟨g,hg,hb,ht,hbot⟩ := ModifiedIContour.exists_strip_gaussian_majorant hT hx
  refine ⟨fun u => g u*C₁*C₂,(hg.mul_const C₁).mul_const C₂,?_,by simpa using (ht.mul_const C₁).mul_const C₂,
    by simpa using (hbot.mul_const C₁).mul_const C₂⟩
  intro c hc u
  have hw : ((c : ℂ)+(u : ℂ)*I).re ∈ Icc 0 (1/2-δ) := by simpa using hc
  have hz := rotated_mem_closedStrip hw
  have hg0 : 0 ≤ g u := (norm_nonneg _).trans (hb c ⟨hc.1,by linarith [hc.2]⟩ u)
  rw [rotatedJet,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (hb c ⟨hc.1,by linarith [hc.2]⟩ u) (hb₁ χ _ hz y₁ hy₁) (norm_nonneg _) hg0)
    (hb₂ χ _ hz y₂ hy₂) (norm_nonneg _) (mul_nonneg hg0 hC₁.le)

lemma verticalIntegral_zero_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) 0 =
      VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (1/2-δ) := by
  obtain ⟨g,hg,hb,ht,hbot⟩ := exists_strip_majorant χ l m hδ hδ' hT hy₁ hy₂ hx
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · simpa only [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1/2-δ)] using differentiableOn_rotatedJet χ l m hδ hy₁ hy₂ hx
  · simpa only [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1/2-δ)] using hb

lemma rotatedJet_zero (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ x u : ℝ) :
    rotatedJet χ 0 0 T y₁ y₂ x ((0 : ℂ)+(u : ℂ)*I) = iIntegrand χ T y₁ y₂ x u := by
  have he : -I*((0 : ℂ)+(u : ℂ)*I) = (u : ℂ) := by ring_nf; simp
  simp only [rotatedJet,he,ModifiedIContour.rotatedKernel_zero,iIntegrand]
  change _ * GL2ComplexWeight.weight χ 1 (u : ℂ) y₁ * GL2ComplexWeight.weight χ 2 (u : ℂ) y₂ = _
  rw [GL2ComplexWeight.weight_real,GL2ComplexWeight.weight_real]

lemma exists_rotatedJet_line_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      Integrable (fun u : ℝ => rotatedJet χ l m T y₁ y₂ x (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)) ∧
      ‖VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (1/2-δ)‖ ≤
        C*x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨K,hK,hk⟩ := ModifiedIContour.exists_rotatedKernel_interior_bound hδ hδ'
  obtain ⟨C₁,hC₁,hb₁⟩ := exists_scaledJet_bound hδ hδ' 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := exists_scaledJet_bound hδ hδ' 2 (by norm_num) m
  obtain ⟨M,hM,hm⟩ := exists_gaussian_rpow_moment (p := 2+2*δ) (by linarith) (by linarith)
  refine ⟨K*C₁*C₂*M,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0 < T := by linarith
  obtain ⟨hi,hm⟩ := hm T hT
  have hb (u : ℝ) : ‖rotatedJet χ l m T y₁ y₂ x (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)‖ ≤
      (K*C₁*C₂*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)) := by
    have hw : (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I).re ∈ Icc 0 (1/2-δ) := by simp; linarith
    have hz := rotated_mem_closedStrip hw
    rw [rotatedJet,norm_mul,norm_mul]
    calc
      _ ≤ ((K*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)))*C₁*C₂ := by
        apply mul_le_mul _ (hb₂ χ _ hz y₂ hy₂) (norm_nonneg _) (by positivity)
        exact mul_le_mul (hk T x hT hx u) (hb₁ χ _ hz y₁ hy₁) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hc : Continuous (fun u : ℝ => rotatedJet χ l m T y₁ y₂ x (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)) := by
    apply (differentiableOn_rotatedJet χ l m hδ hy₁ hy₂ hx).continuousOn.comp_continuous (by fun_prop)
    intro u
    simp
    linarith
  have hint := (hi.const_mul (K*C₁*C₂*x^(1-2*δ)/T^2)).mono' hc.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hint,?_⟩
  rw [VerticalContour.verticalIntegral]
  calc
    _ ≤ ∫ u : ℝ, (K*C₁*C₂*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)) :=
      norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall hb)
    _ = (K*C₁*C₂*x^(1-2*δ)/T^2)*(∫ u : ℝ, Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)) := integral_const_mul _ _
    _ ≤ (K*C₁*C₂*x^(1-2*δ)/T^2)*(M*T^((2+2*δ)+1)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      rw [show (2+2*δ)+1 = (1+2*δ)+2 by ring,Real.rpow_add hT0,Real.rpow_two]
      field_simp

lemma integrable_iIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ x : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Integrable (iIntegrand χ T y₁ y₂ x) := by
  obtain ⟨g,hg,hb,_,_⟩ := exists_strip_majorant χ 0 0 (δ := 1/4) (by norm_num) (by norm_num) hT hy₁ hy₂ hx
  have hc : Continuous (fun u : ℝ => rotatedJet χ 0 0 T y₁ y₂ x ((0 : ℂ)+(u : ℂ)*I)) := by
    apply (differentiableOn_rotatedJet χ 0 0 (δ := 1/4) (by norm_num) hy₁ hy₂ hx).continuousOn.comp_continuous (by fun_prop)
    intro u
    norm_num
  have hi := hg.mono' hc.aestronglyMeasurable (Eventually.of_forall (hb 0 (by norm_num)))
  simpa only [rotatedJet_zero] using hi

lemma integrand_connection {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    CoupledMinusDecay.integrand χ T y₁ y₂ x t =
      ((Real.pi : ℂ)/(4*I)*(Real.exp |x| : ℂ)) *
        (-iIntegrand χ T y₁ y₂ x (-t)-iIntegrand χ T y₁ y₂ x t) := by
  have he : I*((2*(-t) : ℝ) : ℂ) = -(I*((2*t : ℝ) : ℂ)) := by push_cast; ring
  unfold CoupledMinusDecay.integrand MinusBesselTransform.integrand
  rw [BesselIKConnection.imaginary_connection t hx,
    ← BesselIOrder.exp_mul_dampedI (-(I*(2*t : ℝ))) x,
    ← BesselIOrder.exp_mul_dampedI (I*(2*t : ℝ)) x]
  unfold iIntegrand ModifiedIContour.kernel
  rw [he]
  simp only [GL2AFEWeight.weight_neg,mul_neg,Real.cosh_neg,Complex.ofReal_neg,SpectralTest.lowTest_even]
  ring

/-- The sign and pi*i/2 coefficient are derived from evenness of both actual GL2 weights. -/
theorem transform_eq_iIntegral {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ x : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    CoupledMinusDecay.transform χ T y₁ y₂ x =
      ((Real.pi : ℂ)*I/2)*(Real.exp |x| : ℂ)*∫ t : ℝ, iIntegrand χ T y₁ y₂ x t := by
  have hi := integrable_iIntegrand χ hT hy₁ hy₂ hx
  rw [CoupledMinusDecay.transform]
  simp_rw [integrand_connection χ T y₁ y₂ hx]
  have hn : Integrable (fun t : ℝ => -iIntegrand χ T y₁ y₂ x (-t)) := hi.comp_neg.neg
  rw [integral_const_mul,integral_sub hn hi,integral_neg,integral_neg_eq_self]
  have hI : I⁻¹ = -I := by simp
  simp only [div_eq_mul_inv,mul_inv_rev,hI]
  ring

/-- Exact spectral contour shift for the actual full-real K transform. -/
theorem transform_eq_shifted_line {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T y₁ y₂ x : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    CoupledMinusDecay.transform χ T y₁ y₂ x = ((Real.pi : ℂ)*I/2)*(Real.exp |x| : ℂ)*
      VerticalContour.verticalIntegral (rotatedJet χ 0 0 T y₁ y₂ x) (1/2-δ) := by
  rw [transform_eq_iIntegral χ hT hy₁ hy₂ hx,← verticalIntegral_zero_eq_shift χ 0 0 hδ hδ' hT hy₁ hy₂ hx,
    VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero,rotatedJet_zero]

/-- Uniform in conductor, character and both positive GL2 scales; the exponential factor is explicit. -/
theorem exists_transform_exp_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖CoupledMinusDecay.transform χ T y₁ y₂ x‖ ≤ C*Real.exp |x| *x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨C,hC,hb⟩ := exists_rotatedJet_line_bound hδ hδ' 0 0
  refine ⟨Real.pi/2*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  rw [transform_eq_shifted_line χ hδ hδ' hT hy₁ hy₂ hx,norm_mul,norm_mul]
  have hn : ‖(Real.pi : ℂ)*I/2‖ = Real.pi/2 := by
    simp [Complex.norm_real,Real.norm_eq_abs,Real.pi_nonneg]
  rw [hn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (Real.pi/2*Real.exp |x|)*(C*x^(1-2*δ)*T^(1+2*δ)) :=
      mul_le_mul_of_nonneg_left (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).2 (by positivity)
    _ = _ := by ring

/-- The required small-argument estimate, with its constant fixed before all spectral parameters. -/
theorem exists_transform_small_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x → x ≤ 1 →
      ‖CoupledMinusDecay.transform χ T y₁ y₂ x‖ ≤ C*x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨C,hC,hb⟩ := exists_transform_exp_bound hδ hδ'
  refine ⟨C*Real.exp 1,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx hx1
  apply (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).trans
  gcongr
  simpa only [abs_of_pos hx] using hx1

end DirichletWeylBound.SmallArgumentMinus
