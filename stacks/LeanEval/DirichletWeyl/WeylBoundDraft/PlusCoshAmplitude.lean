module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PlusCoshAmplitude

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff

/-- The actual cosine amplitude, including its T^-2 normalization. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ) : ℂ :=
  (T : ℂ)⁻¹^2*∫ t : ℝ, (t : ℂ)*(Real.tanh (Real.pi*t) : ℂ)*SpectralTest.lowTest T (t : ℂ)*
    GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂*(Real.cos (2*t*v) : ℂ)

/-- Rotated, holomorphically canceled spectral factor. -/
def spectralBase (T : ℝ) (w : ℂ) : ℂ :=
  -w*Complex.sin ((Real.pi : ℂ)*w)*LowPlusBessel.canceledRatio w*Complex.exp ((w/(T : ℂ))^2)/(T : ℂ)^4

def spectral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T y₁ y₂ v : ℝ) (w : ℂ) : ℂ :=
  (-2*w)^j*spectralBase T w*GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁*
    GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂*Complex.exp (-2*w*(v : ℂ))

def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T y₁ y₂ v : ℝ) : ℂ :=
  VerticalContour.verticalIntegral (spectral χ j l m T y₁ y₂ v) 0

lemma norm_sin_line_le (c t : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))‖ ≤ Real.sqrt (Real.cosh (Real.pi*(2*t))) := by
  have hn : ‖Complex.sin ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))‖^2 =
      Real.sin (Real.pi*c)^2*Real.cosh (Real.pi*t)^2+Real.cos (Real.pi*c)^2*Real.sinh (Real.pi*t)^2 := by
    rw [show (Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I) = ((Real.pi*c : ℝ) : ℂ)+((Real.pi*t : ℝ) : ℂ)*I by push_cast; ring,
      Complex.sin_add_mul_I,Complex.sq_norm]
    simp only [← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sinh,← Complex.ofReal_cosh,
      Complex.normSq_apply,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      sub_zero,add_zero,mul_one,zero_add]
    ring
  apply (Real.le_sqrt (norm_nonneg _) (Real.cosh_pos _).le).mpr
  rw [hn,show Real.pi*(2*t) = 2*(Real.pi*t) by ring,Real.cosh_two_mul]
  have hc := Real.cosh_sq_sub_sinh_sq (Real.pi*t)
  have hs := Real.sin_sq_add_cos_sq (Real.pi*c)
  have hsin := sq_nonneg (Real.sin (Real.pi*c))
  have hcos := sq_nonneg (Real.cos (Real.pi*c))
  have hsh := sq_nonneg (Real.sinh (Real.pi*t))
  have hp : Real.sin (Real.pi*c)^2*Real.cosh (Real.pi*t)^2+Real.cos (Real.pi*c)^2*Real.sinh (Real.pi*t)^2 =
      Real.sin (Real.pi*c)^2+Real.sinh (Real.pi*t)^2 := by
    rw [show Real.cosh (Real.pi*t)^2 = 1+Real.sinh (Real.pi*t)^2 by linarith]
    calc
      _ = Real.sin (Real.pi*c)^2+(Real.sin (Real.pi*c)^2+Real.cos (Real.pi*c)^2)*Real.sinh (Real.pi*t)^2 := by ring
      _ = _ := by rw [hs,one_mul]
  nlinarith

lemma cos_quarter_pos : 0 < Real.cos (Real.pi/4) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

lemma cos_quarter_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    Real.cos (Real.pi/4) ≤ Real.cos (Real.pi*c) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact mul_nonneg Real.pi_pos.le hc.1
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos,hc.2]

lemma spectralBase_bound {T c : ℝ} (hT : 1 ≤ T) (hc : c ∈ Icc (0 : ℝ) (1/4)) (t : ℝ) :
    ‖spectralBase T ((c : ℂ)+(t : ℂ)*I)‖ ≤
      (2/Real.cos (Real.pi/4)*Real.exp (1/4)/T^4)*
        (Real.exp (-(t/T)^2)*(1+|t|)^3) := by
  have hT0 : 0 < T := by linarith
  have hc' : c ∈ Ico (0 : ℝ) (1/2) := ⟨hc.1,by linarith [hc.2]⟩
  have hcos := CoupledPlusInterior.cos_interior_pos hc'
  have hquarter := cos_quarter_pos
  have hw : ‖(c : ℂ)+(t : ℂ)*I‖ ≤ 1+|t| := by
    have h := norm_add_le (c : ℂ) ((t : ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at h
    linarith [hc.2]
  have hb : ‖Complex.sin ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))‖*
      ‖LowPlusBessel.canceledRatio ((c : ℂ)+(t : ℂ)*I)‖ ≤
      (2/Real.cos (Real.pi/4))*(1+|t|)^2 := by
    calc
      _ ≤ Real.sqrt (Real.cosh (Real.pi*(2*t)))*‖LowPlusBessel.canceledRatio ((c : ℂ)+(t : ℂ)*I)‖ :=
        mul_le_mul_of_nonneg_right (norm_sin_line_le c t) (norm_nonneg _)
      _ = ‖LowPlusBessel.canceledRatio ((c : ℂ)+(t : ℂ)*I)‖*Real.sqrt (Real.cosh (Real.pi*(2*t))) := by ring
      _ ≤ (2/Real.cos (Real.pi*c))*(1+|t|)^2 :=
        CoupledPlusInterior.norm_canceledRatio_interior_mul_sqrt_le hc' t
      _ ≤ _ := by gcongr; exact cos_quarter_le hc
  have he := LowPlusBessel.norm_rotated_gaussian_le hT (show c ∈ Icc (0 : ℝ) (1/2) from ⟨hc.1,by linarith [hc.2]⟩) t
  rw [spectralBase,norm_div,norm_mul,norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hT0]
  calc
    _ = (‖(c : ℂ)+(t : ℂ)*I‖ *
        (‖Complex.sin ((Real.pi : ℂ)*((c : ℂ)+(t : ℂ)*I))‖*‖LowPlusBessel.canceledRatio ((c : ℂ)+(t : ℂ)*I)‖)*
        ‖Complex.exp ((((c : ℂ)+(t : ℂ)*I)/(T : ℂ))^2)‖)/T^4 := by ring
    _ ≤ ((1+|t|)*((2/Real.cos (Real.pi/4))*(1+|t|)^2)*
        (Real.exp (1/4)*Real.exp (-(t/T)^2)))/T^4 := by gcongr
    _ = _ := by ring

lemma exists_spectral_bound (j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v c t : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ → c ∈ Icc (0 : ℝ) (1/4) →
      ‖spectral χ j l m T y₁ y₂ v ((c : ℂ)+(t : ℂ)*I)‖ ≤
        (C/T^4)*(Real.exp (-(t/T)^2)*(1+|t|)^(j+3))*Real.exp (-2*c*v) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := CoupledPlusInterior.exists_scaledJet_bound
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) < 1/2) 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := CoupledPlusInterior.exists_scaledJet_bound
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1/4 : ℝ) < 1/2) 2 (by norm_num) m
  have hcos := cos_quarter_pos
  refine ⟨2^j*(2/Real.cos (Real.pi/4))*Real.exp (1/4)*C₁*C₂,by positivity,?_⟩
  intro q χ T y₁ y₂ v c t hT hy₁ hy₂ hc
  have hT0 : 0 < T := by linarith
  have hw : ‖(c : ℂ)+(t : ℂ)*I‖ ≤ 1+|t| := by
    have h := norm_add_le (c : ℂ) ((t : ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at h
    linarith [hc.2]
  have hz := CoupledPlusInterior.rotated_mem_closedStrip (δ := 1/4)
    (w := (c : ℂ)+(t : ℂ)*I) (by norm_num at hc ⊢; exact hc)
  have he : ‖Complex.exp (-2*((c : ℂ)+(t : ℂ)*I)*(v : ℂ))‖ = Real.exp (-2*c*v) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  rw [spectral,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_mul,norm_neg,norm_ofNat,he]
  calc
    _ ≤ (2*(1+|t|))^j*((2/Real.cos (Real.pi/4)*Real.exp (1/4)/T^4)*
        (Real.exp (-(t/T)^2)*(1+|t|)^3))*C₁*C₂*Real.exp (-2*c*v) := by
      gcongr
      · exact spectralBase_bound hT hc t
      · exact hb₁ χ _ hz y₁ hy₁
      · exact hb₂ χ _ hz y₂ hy₂
    _ = _ := by rw [pow_add,mul_pow]; ring

def gaussianHeight (T : ℝ) (n : ℕ) (t : ℝ) : ℝ := Real.exp (-(t/T)^2)*(1+|t|)^n

lemma gaussianHeight_nonneg (T : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ gaussianHeight T n t := by
  unfold gaussianHeight
  positivity

lemma exists_gaussianHeight_moment (n : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ T : ℝ, 1 ≤ T →
    Integrable (gaussianHeight T n) ∧ (∫ t : ℝ, gaussianHeight T n t) ≤ M*T^(n+1) := by
  obtain ⟨M,hM,hb⟩ := CoupledPlusMixedJets.exists_envelope_moment (p := 0) (by norm_num) (by norm_num) n
  refine ⟨M*2^n,by positivity,?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  have hi := (hb T 1 hT zero_lt_one).1
  have he (t : ℝ) : gaussianHeight T n t ≤ CoupledPlusMixedJets.envelope T 1 0 n t := by
    unfold gaussianHeight CoupledPlusMixedJets.envelope
    simp only [Real.rpow_zero,mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 1+|t| ≤ 1+|t|+1) n) (Real.exp_pos _).le
  have hg : Integrable (gaussianHeight T n) := hi.mono' (by unfold gaussianHeight; fun_prop)
    (Eventually.of_forall (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (gaussianHeight_nonneg T n t)]; exact he t))
  refine ⟨hg,?_⟩
  calc
    _ ≤ ∫ t : ℝ, CoupledPlusMixedJets.envelope T 1 0 n t := integral_mono hg hi he
    _ ≤ M*T^((0 : ℝ)+1)*(T+1)^n := (hb T 1 hT zero_lt_one).2
    _ ≤ M*T*(2*T)^n := by simp only [zero_add,Real.rpow_one]; gcongr; linarith
    _ = _ := by rw [mul_pow,pow_succ]; ring

lemma gaussianHeight_le_gaussian {T : ℝ} (hT : 0 < T) (n : ℕ) (t : ℝ) :
    gaussianHeight T n t ≤ Real.exp (((n : ℝ)*T)^2)*Real.exp (-(1/(2*T^2))*t^2) := by
  have hh : (1+|t|)^n ≤ Real.exp ((n : ℝ)*|t|) := by
    calc
      _ ≤ (Real.exp |t|)^n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |t|]) n
      _ = _ := (Real.exp_nat_mul _ _).symm
  unfold gaussianHeight
  calc
    _ ≤ Real.exp (-(t/T)^2)*Real.exp ((n : ℝ)*|t|) := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs := sq_nonneg (|t|/T-(n : ℝ)*T)
      have he1 : (|t|/T)^2 = (t/T)^2 := by rw [div_pow,div_pow,sq_abs]
      have he2 : (|t|/T)*((n : ℝ)*T) = (n : ℝ)*|t| := by field_simp
      have he3 : (1/(2*T^2))*t^2 = (t/T)^2/2 := by ring
      rw [neg_mul,he3]
      nlinarith [sq_nonneg ((n : ℝ)*T)]

lemma differentiableOn_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    DifferentiableOn ℂ (spectral χ j l m T y₁ y₂ v) {w | w.re ∈ Icc (0 : ℝ) (1/4)} := by
  intro w hw
  have hz := GL2InteriorWeight.closedStrip_subset (by norm_num : (0 : ℝ) < 1/4)
    (CoupledPlusInterior.rotated_mem_closedStrip (δ := 1/4) (w := w) (by norm_num at hw ⊢; exact hw))
  have hb : DifferentiableAt ℂ (spectralBase T) w := by
    have hc := LowPlusBessel.differentiableAt_canceledRatio (w := w) (by
      rw [abs_of_nonneg hw.1]; linarith [hw.2])
    unfold spectralBase
    exact (((differentiableAt_id.neg.mul (by fun_prop)).mul hc).mul (by fun_prop)).div_const _
  have h₁ := (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w
    (show DifferentiableAt ℂ (fun w : ℂ => -I*w) w by fun_prop)
  have h₂ := (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w
    (show DifferentiableAt ℂ (fun w : ℂ => -I*w) w by fun_prop)
  exact (((((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (-2*w)^j) w).mul hb).mul h₁).mul h₂).mul
    (by fun_prop)).differentiableWithinAt

lemma exists_contour_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ v : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hv : 0 ≤ v) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0 : ℝ) (1/4), ∀ t : ℝ, ‖spectral χ j l m T y₁ y₂ v ((c : ℂ)+(t : ℂ)*I)‖ ≤ g t) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_bound j l m
  have hT0 : 0 < T := by linarith
  let g : ℝ → ℝ := fun t => (C/T^4*Real.exp ((((j+3 : ℕ) : ℝ)*T)^2))*Real.exp (-(1/(2*T^2))*t^2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*T^2))).const_mul _
  have hl : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0 < 1/(2*T^2)) 0
    simp only [Real.rpow_zero,one_mul] at h
    simpa only [mul_zero] using h.const_mul (C/T^4*Real.exp ((((j+3 : ℕ) : ℝ)*T)^2))
  refine ⟨g,hg,?_,hl.mono_left atTop_le_cocompact,hl.mono_left atBot_le_cocompact⟩
  intro c hc t
  have he : Real.exp (-2*c*v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hc.1])
  calc
    _ ≤ (C/T^4)*gaussianHeight T (j+3) t*Real.exp (-2*c*v) := hb χ T y₁ y₂ v c t hT hy₁ hy₂ hc
    _ ≤ (C/T^4)*gaussianHeight T (j+3) t := mul_le_of_le_one_right (by unfold gaussianHeight; positivity) he
    _ ≤ (C/T^4)*(Real.exp ((((j+3 : ℕ) : ℝ)*T)^2)*Real.exp (-(1/(2*T^2))*t^2)) :=
      mul_le_mul_of_nonneg_left (gaussianHeight_le_gaussian hT0 (j+3) t) (by positivity)
    _ = g t := by dsimp [g]; ring

lemma jet_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ v : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hv : 0 ≤ v) :
    jet χ j l m T y₁ y₂ v = VerticalContour.verticalIntegral (spectral χ j l m T y₁ y₂ v) (1/4) := by
  obtain ⟨g,hg,hb,ht,hbot⟩ := exists_contour_majorant χ j l m hT hy₁ hy₂ hv
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] using differentiableOn_spectral χ j l m T v hy₁ hy₂
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] using hb

lemma exists_jet_bound_nonneg (j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ → 0 ≤ v →
      ‖jet χ j l m T y₁ y₂ v‖ ≤ C*T^j*Real.exp (-v/2) := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_bound j l m
  obtain ⟨M,hM,hi⟩ := exists_gaussianHeight_moment (j+3)
  refine ⟨C*M,by positivity,?_⟩
  intro q χ T y₁ y₂ v hT hy₁ hy₂ hv
  have hT0 : 0 < T := by linarith
  rw [jet_eq_shift χ j l m hT hy₁ hy₂ hv,VerticalContour.verticalIntegral]
  have hh := norm_integral_le_of_norm_le (((hi T hT).1).const_mul (C/T^4*Real.exp (-v/2)))
    (Eventually.of_forall (fun t => (hb χ T y₁ y₂ v (1/4) t hT hy₁ hy₂ ⟨by norm_num,le_rfl⟩).trans_eq (by
      unfold gaussianHeight
      rw [show -2*(1/4 : ℝ)*v = -v/2 by ring]
      ring)))
  rw [integral_const_mul] at hh
  calc
    _ ≤ (C/T^4*Real.exp (-v/2))*(M*T^((j+3)+1)) :=
      hh.trans (mul_le_mul_of_nonneg_left (hi T hT).2 (by positivity))
    _ = _ := by rw [show (j+3)+1=j+4 by omega,pow_add]; field_simp

lemma spectralBase_neg (T : ℝ) (w : ℂ) : spectralBase T (-w) = spectralBase T w := by
  have hr : LowPlusBessel.canceledRatio (-w) = LowPlusBessel.canceledRatio w := by
    simp only [LowPlusBessel.canceledRatio,← sub_eq_add_neg,sub_neg_eq_add]
    ring
  simp only [spectralBase,neg_neg,mul_neg,Complex.sin_neg,neg_div,neg_sq,hr]
  trace_state
  ring

lemma spectral_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T y₁ y₂ v : ℝ) (w : ℂ) :
    spectral χ j l m T y₁ y₂ (-v) (-w) = (-1 : ℂ)^j*spectral χ j l m T y₁ y₂ v w := by
  simp only [spectral,spectralBase_neg,show -I*(-w) = -(-I*w) by ring,GL2ComplexWeight.scaledJet_neg,Complex.ofReal_neg]
  rw [show -2*(-w)*(-(v : ℂ)) = -2*w*(v : ℂ) by ring,show -2*(-w) = (-1 : ℂ)*(-2*w) by ring,mul_pow]
  trace_state
  ring

lemma jet_neg {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T y₁ y₂ v : ℝ) :
    jet χ j l m T y₁ y₂ (-v) = (-1 : ℂ)^j*jet χ j l m T y₁ y₂ v := by
  simp only [jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add]
  rw [← integral_neg_eq_self (fun t : ℝ => spectral χ j l m T y₁ y₂ (-v) ((t : ℂ)*I))]
  simp only [Complex.ofReal_neg,neg_mul,spectral_neg,integral_const_mul]

lemma exists_jet_bound (j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ →
      ‖jet χ j l m T y₁ y₂ v‖ ≤ C*T^j*Real.exp (-|v|/2) := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound_nonneg j l m
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ v hT hy₁ hy₂
  by_cases hv : 0 ≤ v
  · simpa only [abs_of_nonneg hv] using hb χ T y₁ y₂ v hT hy₁ hy₂ hv
  · have h := hb χ T y₁ y₂ (-v) hT hy₁ hy₂ (by linarith)
    rw [jet_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at h
    simpa only [abs_of_neg (lt_of_not_ge hv)] using h

lemma continuous_spectral_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Continuous (fun t : ℝ => spectral χ j l m T y₁ y₂ v ((t : ℂ)*I)) := by
  apply (differentiableOn_spectral χ j l m T v hy₁ hy₂).continuousOn.comp_continuous (by fun_prop)
  intro t
  simp

lemma integrable_spectral_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    Integrable (fun t : ℝ => spectral χ j l m T y₁ y₂ v ((t : ℂ)*I)) := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_bound j l m
  obtain ⟨M,hM,hi⟩ := exists_gaussianHeight_moment (j+3)
  apply ((hi T hT).1.const_mul (C/T^4)).mono' (continuous_spectral_line χ j l m T v hy₁ hy₂).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    simpa only [Complex.ofReal_zero,zero_add,mul_zero,zero_mul,Real.exp_zero,mul_one,gaussianHeight]
      using hb χ T y₁ y₂ v 0 t hT hy₁ hy₂ ⟨le_rfl,by norm_num⟩)

lemma hasDerivAt_spectral_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T y₁ y₂ v : ℝ) (w : ℂ) :
    HasDerivAt (fun v : ℝ => spectral χ j l m T y₁ y₂ v w)
      (spectral χ (j+1) l m T y₁ y₂ v w) v := by
  have h := ((hasDerivAt_id v).ofReal_comp.const_mul (-2*w)).cexp.const_mul
      ((-2*w)^j*spectralBase T w*GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁*GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂)
  convert h using 1
  all_goals try rfl
  all_goals try simp only [spectral,pow_succ,id_eq,Complex.ofReal_one,mul_one]
  all_goals try ring

lemma hasDerivAt_jet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    HasDerivAt (fun v => jet χ j l m T y₁ y₂ v) (jet χ (j+1) l m T y₁ y₂ v) v := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_bound (j+1) l m
  obtain ⟨M,hM,hi⟩ := exists_gaussianHeight_moment ((j+1)+3)
  have hm : ∀ᶠ z in 𝓝 v, AEStronglyMeasurable (fun t : ℝ => spectral χ j l m T y₁ y₂ z ((t : ℂ)*I)) volume :=
    Eventually.of_forall (fun z => (continuous_spectral_line χ j l m T z hy₁ hy₂).aestronglyMeasurable)
  have hb' : ∀ᵐ t : ℝ, ∀ z ∈ (univ : Set ℝ),
      ‖spectral χ (j+1) l m T y₁ y₂ z ((t : ℂ)*I)‖ ≤ (C/T^4)*gaussianHeight T ((j+1)+3) t := by
    exact Eventually.of_forall (fun t z _ => by
      simpa only [Complex.ofReal_zero,zero_add,mul_zero,zero_mul,Real.exp_zero,mul_one,gaussianHeight]
        using hb χ T y₁ y₂ z 0 t hT hy₁ hy₂ ⟨le_rfl,by norm_num⟩)
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ (univ : Set ℝ), HasDerivAt
      (fun v : ℝ => spectral χ j l m T y₁ y₂ v ((t : ℂ)*I))
      (spectral χ (j+1) l m T y₁ y₂ z ((t : ℂ)*I)) z :=
    Eventually.of_forall (fun t z _ => hasDerivAt_spectral_v χ j l m T y₁ y₂ z _)
  simpa only [jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (univ_mem : (univ : Set ℝ) ∈ 𝓝 v) hm
      (integrable_spectral_line χ j l m hT hy₁ hy₂ v)
      (continuous_spectral_line χ (j+1) l m T v hy₁ hy₂).aestronglyMeasurable hb'
      ((hi T hT).1.const_mul (C/T^4)) hd).2

lemma spectralBase_real (T t : ℝ) :
    spectralBase T ((t : ℂ)*I) = (T : ℂ)⁻¹^2*(t : ℂ)*(Real.tanh (Real.pi*t) : ℂ)*SpectralTest.lowTest T (t : ℂ) := by
  have h₁ : (1/2 : ℂ)+(t : ℂ)*I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have h₂ : (1/2 : ℂ)-(t : ℂ)*I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have he : (((t : ℂ)*I)/(T : ℂ))^2 = -((t : ℂ)/(T : ℂ))^2 := by ring_nf; simp [I_sq]
  rw [spectralBase,LowPlusBessel.canceledRatio_eq h₁ h₂,he,
    show (Real.pi : ℂ)*((t : ℂ)*I) = ((Real.pi*t : ℝ) : ℂ)*I by push_cast; ring,
    Complex.sin_mul_I,Complex.cos_mul_I]
  simp only [← Complex.ofReal_sinh,← Complex.ofReal_cosh,SpectralTest.lowTest,Real.tanh_eq_sinh_div_cosh,Complex.ofReal_div]
  ring_nf
  simp only [I_sq,show I^4 = 1 by norm_num [show I^4=(I^2)^2 by ring,I_sq],mul_one]
  trace_state
  ring

lemma spectral_zero_real {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v t : ℝ) :
    spectral χ 0 0 0 T y₁ y₂ v ((t : ℂ)*I) =
      (T : ℂ)⁻¹^2*((t : ℂ)*(Real.tanh (Real.pi*t) : ℂ)*SpectralTest.lowTest T (t : ℂ)*
        GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂)*Complex.exp (-2*((t : ℂ)*I)*(v : ℂ)) := by
  have ht : -I*((t : ℂ)*I) = (t : ℂ) := by ring_nf; simp [I_sq]
  simp only [spectral,pow_zero,one_mul,spectralBase_real,ht]
  rw [← GL2ComplexWeight.weight,← GL2ComplexWeight.weight,GL2ComplexWeight.weight_real,GL2ComplexWeight.weight_real]
  trace_state
  ring

lemma amplitude_eq_jet {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    amplitude χ T y₁ y₂ v = jet χ 0 0 0 T y₁ y₂ v := by
  have hp := integrable_spectral_line χ 0 0 0 hT hy₁ hy₂ v
  have hm := integrable_spectral_line χ 0 0 0 hT hy₁ hy₂ (-v)
  have he : jet χ 0 0 0 T y₁ y₂ v =
      (1/2 : ℂ)*∫ t : ℝ, spectral χ 0 0 0 T y₁ y₂ v ((t : ℂ)*I)+spectral χ 0 0 0 T y₁ y₂ (-v) ((t : ℂ)*I) := by
    rw [integral_add hp hm]
    have hj := jet_neg χ 0 0 0 T y₁ y₂ v
    simp only [jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add,pow_zero,one_mul] at hj ⊢
    rw [hj]
    ring
  rw [he,← integral_const_mul,amplitude,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [spectral_zero_real,spectral_zero_real,Complex.ofReal_cos,Complex.cos]
  push_cast
  have h₁ : -2*((t : ℂ)*I)*(v : ℂ) = ((2 : ℂ)*t*v)*I*(-1) := by ring
  have h₂ : -2*((t : ℂ)*I)*(-(v : ℂ)) = ((2 : ℂ)*t*v)*I := by ring
  rw [h₁,h₂]
  simp only [mul_neg_one]
  ring_nf

lemma iteratedDeriv_jet_v {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv j (fun v => jet χ 0 l m T y₁ y₂ v) = fun v => jet χ j l m T y₁ y₂ v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun v => (hasDerivAt_jet_v χ j l m hT hy₁ hy₂ v).deriv)

lemma iteratedDeriv_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    iteratedDeriv j (amplitude χ T y₁ y₂) v = jet χ j 0 0 T y₁ y₂ v := by
  rw [show amplitude χ T y₁ y₂ = fun v => jet χ 0 0 0 T y₁ y₂ v from funext (amplitude_eq_jet χ hT hy₁ hy₂),iteratedDeriv_jet_v χ j 0 0 hT hy₁ hy₂]

lemma contDiff_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : ContDiff ℝ ∞ (amplitude χ T y₁ y₂) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _ v
  rw [show iteratedDeriv j (amplitude χ T y₁ y₂) = fun v => jet χ j 0 0 T y₁ y₂ v from
    funext (iteratedDeriv_amplitude χ j hT hy₁ hy₂)]
  exact (hasDerivAt_jet_v χ j 0 0 hT hy₁ hy₂ v).differentiableAt

lemma exp_abs_schwartz (A : ℕ) (v : ℝ) :
    Real.exp (-|v|/2) ≤ (2^A*(A.factorial : ℝ)*Real.exp (1/2))/(1+|v|)^A := by
  have hf : 0 < (A.factorial : ℝ) := by positivity
  have hb := Real.pow_div_factorial_le_exp ((1+|v|)/2) (show 0 ≤ (1+|v|)/2 by positivity) A
  have hb' : (1+|v|)^A ≤ 2^A*(A.factorial : ℝ)*Real.exp ((1+|v|)/2) := by
    rw [div_pow,div_le_iff₀ hf] at hb
    have h := (div_le_iff₀ (show (0 : ℝ) < 2^A by positivity)).mp hb
    nlinarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1+|v|)^A)]
  calc
    _ ≤ Real.exp (-|v|/2)*(2^A*(A.factorial : ℝ)*Real.exp ((1+|v|)/2)) :=
      mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le
    _ = _ := by rw [show Real.exp (-|v|/2)*(2^A*(A.factorial : ℝ)*Real.exp ((1+|v|)/2)) =
      (2^A*(A.factorial : ℝ))*(Real.exp (-|v|/2)*Real.exp ((1+|v|)/2)) by ring,← Real.exp_add,
      show -|v|/2+(1+|v|)/2 = (1/2 : ℝ) by ring]

lemma exists_jet_schwartz (A j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ), 1 ≤ T → 0 < y₁ → 0 < y₂ →
      ‖jet χ j l m T y₁ y₂ v‖ ≤ C*T^j/(1+|v|)^A := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound j l m
  refine ⟨C*(2^A*(A.factorial : ℝ)*Real.exp (1/2)),by positivity,?_⟩
  intro q χ T y₁ y₂ v hT hy₁ hy₂
  have hT0 : 0 < T := by linarith
  calc
    _ ≤ C*T^j*Real.exp (-|v|/2) := hb χ T y₁ y₂ v hT hy₁ hy₂
    _ ≤ C*T^j*((2^A*(A.factorial : ℝ)*Real.exp (1/2))/(1+|v|)^A) :=
      mul_le_mul_of_nonneg_left (exp_abs_schwartz A v) (by positivity)
    _ = _ := by ring

lemma exists_amplitude_schwartz (A j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ), 1 ≤ T → 0 < y₁ → 0 < y₂ →
      ‖iteratedDeriv j (amplitude χ T y₁ y₂) v‖ ≤ C*T^j/(1+|v|)^A := by
  obtain ⟨C,hC,hb⟩ := exists_jet_schwartz A j 0 0
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ v hT hy₁ hy₂
  rw [iteratedDeriv_amplitude χ j hT hy₁ hy₂]
  exact hb χ T y₁ y₂ v hT hy₁ hy₂

lemma integrableOn_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : IntegrableOn (amplitude χ T y₁ y₂) (Ioi (0 : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound_nonneg 0 0 0
  apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 0).const_mul C).mono'
    (contDiff_amplitude χ hT hy₁ hy₂).continuous.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [amplitude_eq_jet χ hT hy₁ hy₂]
  simpa only [pow_zero,mul_one,show (-1/2 : ℝ)*v = -v/2 by ring] using hb χ T y₁ y₂ v hT hy₁ hy₂ hv.le

end DirichletWeylBound.PlusCoshAmplitude
