module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCoshSpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketMajorant

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GrowingPacketSpectral
open Complex Real MeasureTheory Set Filter CenteredExponentialMoments
open scoped Topology

lemma cos_quarter_signed_le {c : ℝ} (hc : |c|≤1/4) :
    Real.cos (Real.pi/4)≤Real.cos (Real.pi*c) := by
  have h := PlusCoshAmplitude.cos_quarter_le ⟨abs_nonneg c,hc⟩
  rw [show Real.pi*|c|=|Real.pi*c| by rw [abs_mul,abs_of_pos Real.pi_pos],Real.cos_abs] at h
  exact h

lemma cos_line_ne_zero {c : ℝ} (hc : |c|≤1/4) (t : ℝ) :
    Complex.cos ((Real.pi:ℂ)*((c:ℂ)+(t:ℂ)*I))≠0 := by
  have h : 0<(Complex.cos ((Real.pi:ℂ)*((c:ℂ)+(t:ℂ)*I))).re := by
    rw [ShortCoshSpectral.cos_line_re]
    exact mul_pos (PlusCoshAmplitude.cos_quarter_pos.trans_le (cos_quarter_signed_le hc)) (Real.cosh_pos _)
  intro he
  rw [he,Complex.zero_re] at h
  exact (lt_irrefl 0) h

lemma norm_tan_line_le {c : ℝ} (hc : |c|≤1/4) (t : ℝ) :
    ‖Complex.tan ((Real.pi:ℂ)*((c:ℂ)+(t:ℂ)*I))‖≤2/Real.cos (Real.pi/4) := by
  have hcos := PlusCoshAmplitude.cos_quarter_pos
  have hl : Real.cos (Real.pi/4)*Real.cosh (Real.pi*t)≤
      ‖Complex.cos ((Real.pi:ℂ)*((c:ℂ)+(t:ℂ)*I))‖ := by
    apply (mul_le_mul_of_nonneg_right (cos_quarter_signed_le hc) (Real.cosh_pos _).le).trans
    rw [← ShortCoshSpectral.cos_line_re]
    exact Complex.re_le_norm _
  have hs : ‖Complex.sin ((Real.pi:ℂ)*((c:ℂ)+(t:ℂ)*I))‖≤2*Real.cosh (Real.pi*t) := by
    apply (PlusCoshAmplitude.norm_sin_line_le c t).trans
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [show Real.pi*(2*t)=2*(Real.pi*t) by ring,Real.cosh_two_mul]
      nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi*t),sq_nonneg (Real.cosh (Real.pi*t))]
  rw [Complex.tan_eq_sin_div_cos,norm_div]
  calc
    _ ≤ (2*Real.cosh (Real.pi*t))/(Real.cos (Real.pi/4)*Real.cosh (Real.pi*t)) :=
      div_le_div₀ (by positivity) hs (mul_pos hcos (Real.cosh_pos _)) hl
    _ = _ := by field_simp

/-- One genuine growing-width center, with the original spectral density and normalization. -/
def density (T Δ b : ℝ) (w : ℂ) : ℂ :=
  -w*Complex.tan ((Real.pi:ℂ)*w)*(1/Complex.cosh ((-I*w-(b:ℂ))/(Δ:ℂ)))/((Δ:ℂ)*(T:ℂ))

def spectral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T Δ b y₁ y₂ v : ℝ) (w : ℂ) : ℂ :=
  (-2*(w-(b:ℂ)*I))^j*density T Δ b w*GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁*
    GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂*Complex.exp (-2*(w-(b:ℂ)*I)*(v:ℂ))

lemma shifted_im {Δ c : ℝ} (hΔ : 1≤Δ) (hc : |c|≤1/4) (t b : ℝ) :
    |((-I*((c:ℂ)+(t:ℂ)*I)-(b:ℂ))/(Δ:ℂ)).im|≤1 := by
  have hΔ0 : 0<Δ := by linarith
  simp only [div_ofReal_im]
  have he : (-I*((c:ℂ)+(t:ℂ)*I)-(b:ℂ)).im = -c := by simp
  rw [he,abs_div,abs_neg,abs_of_pos hΔ0]
  apply (div_le_one hΔ0).mpr
  linarith

lemma norm_density_le {T Δ b c : ℝ} (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hc : |c|≤1/4) (t : ℝ) :
    ‖density T Δ b ((c:ℂ)+(t:ℂ)*I)‖ ≤
      (2*(2/Real.cos (Real.pi/4))*(2/Real.cos 1))/Δ*base 1 ((t-b)/Δ) := by
  have hT : 1≤T := hΔ.trans hΔT
  have hT0 : 0<T := by linarith
  have hΔ0 : 0<Δ := by linarith
  have hcos := PlusCoshAmplitude.cos_quarter_pos
  have hcos1 := ShortTestBounds.cos_one_pos
  have hw : ‖(c:ℂ)+(t:ℂ)*I‖≤2*T*(1+|(t-b)/Δ|) := by
    have h := norm_add_le (c:ℂ) ((t:ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    exact (show ‖(c:ℂ)+(t:ℂ)*I‖≤1+|t| by linarith).trans (GrowingPacketMajorant.center_height hT hΔ0 hΔT hb t)
  have hs := ShortTestBounds.norm_one_div_cosh_le (shifted_im hΔ hc t b)
  have hr : ((-I*((c:ℂ)+(t:ℂ)*I)-(b:ℂ))/(Δ:ℂ)).re=(t-b)/Δ := by simp
  rw [hr] at hs
  rw [density,norm_div,norm_mul,norm_mul,norm_neg,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hT0,abs_of_pos hΔ0]
  calc
    _ ≤ ((2*T*(1+|(t-b)/Δ|))*(2/Real.cos (Real.pi/4))*((2/Real.cos 1)*Real.exp (-|(t-b)/Δ|)))/(Δ*T) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hΔ0 hT0).le
      exact mul_le_mul (mul_le_mul hw (norm_tan_line_le hc t) (norm_nonneg _) (by positivity)) hs (norm_nonneg _) (by positivity)
    _ = _ := by unfold base;rw [pow_one];field_simp

lemma exists_spectral_bound (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b y₁ y₂ v c t : ℝ),
      1≤Δ → Δ≤T → |b|≤T → 0<y₁ → 0<y₂ → |c|≤1/4 →
      ‖spectral χ j l m T Δ b y₁ y₂ v ((c:ℂ)+(t:ℂ)*I)‖ ≤
        C*(Δ^j/Δ)*base (j+1) ((t-b)/Δ)*Real.exp (-2*c*v) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := CoupledPlusInterior.exists_scaledJet_bound
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<1/2) 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := CoupledPlusInterior.exists_scaledJet_bound
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<1/2) 2 (by norm_num) m
  have hcos := PlusCoshAmplitude.cos_quarter_pos
  have hcos1 := ShortTestBounds.cos_one_pos
  refine ⟨2^j*(2*(2/Real.cos (Real.pi/4))*(2/Real.cos 1))*C₁*C₂,by positivity,?_⟩
  intro q χ T Δ b y₁ y₂ v c t hΔ hΔT hb hy₁ hy₂ hc
  have hΔ0 : 0<Δ := by linarith
  have hw : ‖((c:ℂ)+(t:ℂ)*I)-(b:ℂ)*I‖≤Δ*(1+|(t-b)/Δ|) := by
    rw [show ((c:ℂ)+(t:ℂ)*I)-(b:ℂ)*I=(c:ℂ)+((t-b:ℝ):ℂ)*I by push_cast;ring]
    have h := norm_add_le (c:ℂ) (((t-b:ℝ):ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    exact (show ‖(c:ℂ)+((t-b:ℝ):ℂ)*I‖≤1+|t-b| by linarith).trans
      (GrowingPacketMajorant.center_moment hΔ b t)
  have hz : -I*((c:ℂ)+(t:ℂ)*I)∈GL2InteriorWeight.closedStrip (1/4) := by
    change |(-I*((c:ℂ)+(t:ℂ)*I)).im|≤1/2-1/4
    simpa only [mul_im,neg_re,neg_im,I_re,I_im,ofReal_re,ofReal_im,mul_zero,zero_mul,neg_zero,zero_add,add_re,mul_re,sub_zero,add_zero,one_mul,neg_one_mul,abs_neg,show (1/2:ℝ)-1/4=1/4 by norm_num] using hc
  have hbase := base_nonneg 1 ((t-b)/Δ)
  have he : ‖Complex.exp (-2*(((c:ℂ)+(t:ℂ)*I)-(b:ℂ)*I)*(v:ℂ))‖=Real.exp (-2*c*v) := by rw [Complex.norm_exp];congr 1;simp
  rw [spectral,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,he]
  calc
    _ ≤ (2*(Δ*(1+|(t-b)/Δ|)))^j*((2*(2/Real.cos (Real.pi/4))*(2/Real.cos 1))/Δ*base 1 ((t-b)/Δ))*C₁*C₂*Real.exp (-2*c*v) := by
      gcongr
      · exact norm_density_le hΔ hΔT hb hc t
      · exact hb₁ χ _ hz y₁ hy₁
      · exact hb₂ χ _ hz y₂ hy₂
    _ = _ := by unfold base;simp only [mul_pow,pow_succ];ring

lemma differentiableOn_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T Δ b v : ℝ) (hΔ : 1≤Δ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    DifferentiableOn ℂ (spectral χ j l m T Δ b y₁ y₂ v) {w | |w.re|≤1/4} := by
  intro w hw
  have hz : -I*w∈GL2ComplexWeight.strip := by
    apply GL2InteriorWeight.closedStrip_subset (δ:=1/4) (by norm_num)
    change |(-I*w).im|≤1/2-1/4
    simpa only [Set.mem_ofPred_eq,mul_im,neg_re,neg_im,I_re,I_im,zero_mul,neg_zero,zero_add,neg_one_mul,abs_neg,show (1/2:ℝ)-1/4=1/4 by norm_num] using hw
  have hc : Complex.cos ((Real.pi:ℂ)*w)≠0 := by
    simpa only [Complex.re_add_im] using cos_line_ne_zero hw w.im
  have ht : DifferentiableAt ℂ (fun w : ℂ => Complex.tan ((Real.pi:ℂ)*w)) w := by
    simp only [Complex.tan_eq_sin_div_cos]
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hc
  have hh : Complex.cosh ((-I*w-(b:ℂ))/(Δ:ℂ))≠0 := by
    apply SpectralTest.cosh_ne_zero
    simpa only [Complex.re_add_im] using shifted_im hΔ hw w.im b
  have hd : DifferentiableAt ℂ (density T Δ b) w := by
    unfold density
    exact (((differentiableAt_id.neg.mul ht).mul (DifferentiableAt.div (by fun_prop) (by fun_prop) hh)).div_const _)
  have h₁ := (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w
    (show DifferentiableAt ℂ (fun w : ℂ => -I*w) w by fun_prop)
  have h₂ := (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w
    (show DifferentiableAt ℂ (fun w : ℂ => -I*w) w by fun_prop)
  exact (((((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (-2*(w-(b:ℂ)*I))^j) w).mul hd).mul h₁).mul h₂).mul (by fun_prop)).differentiableWithinAt

end DirichletWeylBound.GrowingPacketSpectral
