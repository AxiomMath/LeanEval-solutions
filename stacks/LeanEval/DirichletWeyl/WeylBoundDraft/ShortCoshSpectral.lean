module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortTestBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortCoshSpectral
open CenteredExponentialMoments

lemma cos_line_re (c t : ℝ) :
    (Complex.cos ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))).re = Real.cos (Real.pi*c)*Real.cosh (Real.pi*t) := by
  rw [show (Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I) = ((Real.pi*c : ℝ) : ℂ)+((Real.pi*t : ℝ) : ℂ)*I by push_cast; ring,
    Complex.cos_add_mul_I]
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cosh,← Complex.ofReal_sinh,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,sub_self]

lemma cos_line_ne_zero {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1/4)) (t : ℝ) :
    Complex.cos ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I)) ≠ 0 := by
  have h : 0 < (Complex.cos ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))).re := by
    rw [cos_line_re]
    exact mul_pos (PlusCoshAmplitude.cos_quarter_pos.trans_le (PlusCoshAmplitude.cos_quarter_le hc)) (Real.cosh_pos _)
  intro he
  rw [he,Complex.zero_re] at h
  exact (lt_irrefl 0) h

lemma norm_tan_line_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1/4)) (t : ℝ) :
    ‖Complex.tan ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))‖ ≤ 2/Real.cos (Real.pi/4) := by
  have hcos := PlusCoshAmplitude.cos_quarter_pos
  have hl : Real.cos (Real.pi/4)*Real.cosh (Real.pi*t) ≤
      ‖Complex.cos ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))‖ := by
    apply (mul_le_mul_of_nonneg_right (PlusCoshAmplitude.cos_quarter_le hc) (Real.cosh_pos _).le).trans
    rw [← cos_line_re]
    exact Complex.re_le_norm _
  have hs : ‖Complex.sin ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))‖ ≤ 2*Real.cosh (Real.pi*t) := by
    apply (PlusCoshAmplitude.norm_sin_line_le c t).trans
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [show Real.pi*(2*t) = 2*(Real.pi*t) by ring,Real.cosh_two_mul]
      nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi*t),sq_nonneg (Real.cosh (Real.pi*t))]
  rw [Complex.tan_eq_sin_div_cos,norm_div]
  calc
    _ ≤ (2*Real.cosh (Real.pi*t))/(Real.cos (Real.pi/4)*Real.cosh (Real.pi*t)) :=
      div_le_div₀ (by positivity) hs (mul_pos hcos (Real.cosh_pos _)) hl
    _ = _ := by field_simp

def spectralBase (T Δ : ℝ) (w : ℂ) : ℂ :=
  -w*Complex.tan ((Real.pi : ℂ)*w)*SpectralTest.shortTest T Δ (-I*w)/((Δ : ℂ)*(T : ℂ))

def spectral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T Δ y₁ y₂ v : ℝ) (w : ℂ) : ℂ :=
  (-2*w)^j*spectralBase T Δ w*GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁*
    GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂*Complex.exp (-2*w*(v : ℂ))

lemma spectralBase_bound {T Δ c : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (t : ℝ) :
    ‖spectralBase T Δ ((c : ℂ)+(t : ℂ)*I)‖ ≤
      ((2/Real.cos (Real.pi/4))*(2/Real.cos 1)/(Δ*T))*paired T Δ 1 t := by
  have hT0 : 0 < T := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hcos := PlusCoshAmplitude.cos_quarter_pos
  have hcos1 := ShortTestBounds.cos_one_pos
  have hw : ‖(c : ℂ)+(t : ℂ)*I‖ ≤ 1+|t| := by
    have h := norm_add_le (c : ℂ) ((t : ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at h
    linarith [hc.2]
  simp only [spectralBase,norm_div,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hT0,abs_of_pos hΔ0]
  calc
    _ ≤ ((1+|t|)*(2/Real.cos (Real.pi/4))*((2/Real.cos 1)*paired T Δ 0 t))/(Δ*T) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul hw (norm_tan_line_le hc t) (norm_nonneg _) (by positivity))
        (ShortTestBounds.norm_shortTest_rotated hΔ T hc t) (norm_nonneg _) (by positivity)
    _ = _ := by unfold paired packet; simp only [pow_zero,pow_one,mul_one]; ring

lemma exists_spectral_bound (j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ v c t : ℝ),
    1 ≤ Δ → Δ ≤ T → 0 < y₁ → 0 < y₂ → c ∈ Icc (0 : ℝ) (1/4) →
      ‖spectral χ j l m T Δ y₁ y₂ v ((c : ℂ)+(t : ℂ)*I)‖ ≤
        (C/(Δ*T))*paired T Δ (j+1) t*Real.exp (-2*c*v) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := CoupledPlusInterior.exists_scaledJet_bound
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) < 1/2) 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := CoupledPlusInterior.exists_scaledJet_bound
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) < 1/2) 2 (by norm_num) m
  have hcos := PlusCoshAmplitude.cos_quarter_pos
  have hcos1 := ShortTestBounds.cos_one_pos
  refine ⟨2^j*(2/Real.cos (Real.pi/4))*(2/Real.cos 1)*C₁*C₂,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ v c t hΔ hΔT hy₁ hy₂ hc
  have hT : 1 ≤ T := hΔ.trans hΔT
  have hΔ0 : 0 < Δ := by linarith
  have hT0 : 0 < T := by linarith
  have hw : ‖(c : ℂ)+(t : ℂ)*I‖ ≤ 1+|t| := by
    have h := norm_add_le (c : ℂ) ((t : ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at h
    linarith [hc.2]
  have hz := CoupledPlusInterior.rotated_mem_closedStrip (δ := 1/4) (w := (c : ℂ)+(t : ℂ)*I) (by norm_num at hc ⊢; exact hc)
  have he : ‖Complex.exp (-2*((c : ℂ)+(t : ℂ)*I)*(v : ℂ))‖ = Real.exp (-2*c*v) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have hp := paired_nonneg T Δ 1 t
  rw [spectral,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_mul,norm_neg,norm_ofNat,he]
  calc
    _ ≤ (2*(1+|t|))^j*
        (((2/Real.cos (Real.pi/4))*(2/Real.cos 1)/(Δ*T))*paired T Δ 1 t)*C₁*C₂*Real.exp (-2*c*v) := by
      gcongr
      · exact spectralBase_bound hΔ hΔT hc t
      · exact hb₁ χ _ hz y₁ hy₁
      · exact hb₂ χ _ hz y₂ hy₂
    _ = _ := by unfold paired packet; simp only [mul_pow,pow_succ]; ring

lemma differentiableOn_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v : ℝ) {Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    DifferentiableOn ℂ (spectral χ j l m T Δ y₁ y₂ v) {w | w.re ∈ Icc (0 : ℝ) (1/4)} := by
  intro w hw
  have hz := GL2InteriorWeight.closedStrip_subset (by norm_num : (0 : ℝ) < 1/4)
    (CoupledPlusInterior.rotated_mem_closedStrip (δ := 1/4) (w := w) (by norm_num at hw ⊢; exact hw))
  have hcos : Complex.cos ((Real.pi:ℂ)*w) ≠ 0 := by
    simpa only [Complex.re_add_im] using cos_line_ne_zero hw w.im
  have ht : DifferentiableAt ℂ (fun w : ℂ => Complex.tan ((Real.pi:ℂ)*w)) w := by
    simp only [Complex.tan_eq_sin_div_cos]
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hcos
  have hshort : DifferentiableAt ℂ (SpectralTest.shortTest T Δ) (-I*w) := by
    apply (SpectralTest.holomorphic_shortTest hΔ T).differentiableAt
    apply (isOpen_lt (continuous_im.abs) continuous_const).mem_nhds
    change |(-I*w).im| < 1
    simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      neg_zero,zero_mul,neg_one_mul,zero_add,abs_neg]
    rw [abs_of_nonneg hw.1]
    linarith [hw.2]
  have hb : DifferentiableAt ℂ (spectralBase T Δ) w := by
    unfold spectralBase
    exact (((differentiableAt_id.neg.mul ht).mul (hshort.comp w (by fun_prop))).div_const _)
  have h₁ := (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w
    (show DifferentiableAt ℂ (fun w : ℂ => -I*w) w by fun_prop)
  have h₂ := (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w
    (show DifferentiableAt ℂ (fun w : ℂ => -I*w) w by fun_prop)
  exact (((((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (-2*w)^j) w).mul hb).mul h₁).mul h₂).mul
    (by fun_prop)).differentiableWithinAt

lemma spectralBase_neg (T Δ : ℝ) (w : ℂ) : spectralBase T Δ (-w) = spectralBase T Δ w := by
  simp only [spectralBase,neg_neg,mul_neg,Complex.tan_neg,show -I*(-w) = -(-I*w) by ring,
    SpectralTest.shortTest_even]
  ring

lemma spectral_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T Δ y₁ y₂ v : ℝ) (w : ℂ) :
    spectral χ j l m T Δ y₁ y₂ (-v) (-w) = (-1 : ℂ)^j*spectral χ j l m T Δ y₁ y₂ v w := by
  simp only [spectral,spectralBase_neg,show -I*(-w) = -(-I*w) by ring,GL2ComplexWeight.scaledJet_neg,Complex.ofReal_neg]
  rw [show -2*(-w)*(-(v : ℂ)) = -2*w*(v : ℂ) by ring,show -2*(-w) = (-1 : ℂ)*(-2*w) by ring,mul_pow]
  ring

lemma spectralBase_real (T Δ t : ℝ) :
    spectralBase T Δ ((t : ℂ)*I) = ((Δ : ℂ)*(T : ℂ))⁻¹*(t : ℂ)*
      (Real.tanh (Real.pi*t) : ℂ)*SpectralTest.shortTest T Δ (t : ℂ) := by
  have ht : -I*((t : ℂ)*I) = (t : ℂ) := by linear_combination (-(t:ℂ)) * I_sq
  rw [spectralBase,ht,Complex.tan_eq_sin_div_cos,
    show (Real.pi : ℂ)*((t : ℂ)*I) = ((Real.pi*t : ℝ) : ℂ)*I by push_cast; ring,
    Complex.sin_mul_I,Complex.cos_mul_I]
  simp only [← Complex.ofReal_sinh,← Complex.ofReal_cosh,Real.tanh_eq_sinh_div_cosh,Complex.ofReal_div]
  ring_nf
  simp only [I_sq]
  ring

lemma spectral_zero_real {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ v t : ℝ) :
    spectral χ 0 0 0 T Δ y₁ y₂ v ((t : ℂ)*I) =
      ((Δ : ℂ)*(T : ℂ))⁻¹*((t : ℂ)*(Real.tanh (Real.pi*t) : ℂ)*SpectralTest.shortTest T Δ (t : ℂ)*
        GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂)*Complex.exp (-2*((t : ℂ)*I)*(v : ℂ)) := by
  have ht : -I*((t : ℂ)*I) = (t : ℂ) := by linear_combination (-(t:ℂ)) * I_sq
  simp only [spectral,pow_zero,one_mul,spectralBase_real,ht]
  rw [← GL2ComplexWeight.weight,← GL2ComplexWeight.weight,GL2ComplexWeight.weight_real,GL2ComplexWeight.weight_real]
  ring

lemma hasDerivAt_spectral_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T Δ y₁ y₂ v : ℝ) (w : ℂ) :
    HasDerivAt (fun v : ℝ => spectral χ j l m T Δ y₁ y₂ v w)
      (spectral χ (j+1) l m T Δ y₁ y₂ v w) v := by
  have h := ((hasDerivAt_id v).ofReal_comp.const_mul (-2*w)).cexp.const_mul
      ((-2*w)^j*spectralBase T Δ w*GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁*GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂)
  simp only [spectral]
  refine h.congr_deriv ?_
  simp only [pow_succ,id_eq,Complex.ofReal_one,mul_one]
  ring

end DirichletWeylBound.ShortCoshSpectral
