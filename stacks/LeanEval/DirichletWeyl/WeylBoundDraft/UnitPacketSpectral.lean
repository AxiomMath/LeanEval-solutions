module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCoshSpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitPacketMajorant

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.UnitPacketSpectral
open Complex Real MeasureTheory Set Filter CenteredExponentialMoments
open scoped Topology

/-- One genuine unit-width center, with the original spectral density and normalization. -/
def density (T b : ℝ) (w : ℂ) : ℂ :=
  -w*Complex.tan ((Real.pi:ℂ)*w)*(1/Complex.cosh (-I*w-(b:ℂ)))/(T:ℂ)

def spectral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T b y₁ y₂ v : ℝ) (w : ℂ) : ℂ :=
  (-2*(w-(b:ℂ)*I))^j*density T b w*GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁*
    GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂*Complex.exp (-2*(w-(b:ℂ)*I)*(v:ℂ))

lemma shifted_im {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/4)) (t b : ℝ) :
    |(-I*((c:ℂ)+(t:ℂ)*I)-(b:ℂ)).im|≤1 := by
  simp only [sub_im,ofReal_im,mul_im,neg_re,neg_im,I_re,I_im,add_re,ofReal_re,mul_re,
    zero_mul,mul_zero,neg_zero,zero_add,add_zero,sub_zero,neg_one_mul,abs_neg]
  rw [abs_of_nonneg hc.1]
  linarith [hc.2]

lemma norm_density_le {T b c : ℝ} (hT : 1≤T) (hb : |b|≤T)
    (hc : c ∈ Icc (0:ℝ) (1/4)) (t : ℝ) :
    ‖density T b ((c:ℂ)+(t:ℂ)*I)‖ ≤
      (2*(2/Real.cos (Real.pi/4))*(2/Real.cos 1))*base 1 (t-b) := by
  have hT0 : 0<T := by linarith
  have hcos := PlusCoshAmplitude.cos_quarter_pos
  have hcos1 := ShortTestBounds.cos_one_pos
  have hw : ‖(c:ℂ)+(t:ℂ)*I‖≤2*T*(1+|t-b|) := by
    have h := norm_add_le (c:ℂ) ((t:ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at h
    exact (show ‖(c:ℂ)+(t:ℂ)*I‖≤1+|t| by linarith [hc.2]).trans (UnitPacketMajorant.center_height hT hb t)
  have hs := ShortTestBounds.norm_one_div_cosh_le (shifted_im hc t b)
  have hr : (-I*((c:ℂ)+(t:ℂ)*I)-(b:ℂ)).re=t-b := by simp
  rw [hr] at hs
  rw [density,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT0]
  calc
    _ ≤ ((2*T*(1+|t-b|))*(2/Real.cos (Real.pi/4))*((2/Real.cos 1)*Real.exp (-|t-b|)))/T := by
      apply div_le_div_of_nonneg_right _ hT0.le
      exact mul_le_mul (mul_le_mul hw (ShortCoshSpectral.norm_tan_line_le hc t) (norm_nonneg _) (by positivity)) hs (norm_nonneg _) (by positivity)
    _ = _ := by unfold base;rw [pow_one];field_simp

lemma exists_spectral_bound (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T b y₁ y₂ v c t : ℝ),
      1≤T → |b|≤T → 0<y₁ → 0<y₂ → c ∈ Icc (0:ℝ) (1/4) →
      ‖spectral χ j l m T b y₁ y₂ v ((c:ℂ)+(t:ℂ)*I)‖ ≤
        C*base (j+1) (t-b)*Real.exp (-2*c*v) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := CoupledPlusInterior.exists_scaledJet_bound
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<1/2) 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := CoupledPlusInterior.exists_scaledJet_bound
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<1/2) 2 (by norm_num) m
  have hcos := PlusCoshAmplitude.cos_quarter_pos
  have hcos1 := ShortTestBounds.cos_one_pos
  refine ⟨2^j*(2*(2/Real.cos (Real.pi/4))*(2/Real.cos 1))*C₁*C₂,by positivity,?_⟩
  intro q χ T b y₁ y₂ v c t hT hb hy₁ hy₂ hc
  have hw : ‖((c:ℂ)+(t:ℂ)*I)-(b:ℂ)*I‖≤1+|t-b| := by
    rw [show ((c:ℂ)+(t:ℂ)*I)-(b:ℂ)*I=(c:ℂ)+((t-b:ℝ):ℂ)*I by push_cast;ring]
    have h := norm_add_le (c:ℂ) (((t-b:ℝ):ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at h
    linarith [hc.2]
  have hz := CoupledPlusInterior.rotated_mem_closedStrip (δ:=1/4) (w:=(c:ℂ)+(t:ℂ)*I) (by norm_num at hc ⊢;exact hc)
  have hbase := base_nonneg 1 (t-b)
  have he : ‖Complex.exp (-2*(((c:ℂ)+(t:ℂ)*I)-(b:ℂ)*I)*(v:ℂ))‖=Real.exp (-2*c*v) := by rw [Complex.norm_exp];congr 1;simp
  rw [spectral,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,he]
  calc
    _ ≤ (2*(1+|t-b|))^j*((2*(2/Real.cos (Real.pi/4))*(2/Real.cos 1))*base 1 (t-b))*C₁*C₂*Real.exp (-2*c*v) := by
      gcongr
      · exact norm_density_le hT hb hc t
      · exact hb₁ χ _ hz y₁ hy₁
      · exact hb₂ χ _ hz y₂ hy₂
    _ = _ := by unfold base;simp only [mul_pow,pow_succ];ring

lemma differentiableOn_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T b v : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    DifferentiableOn ℂ (spectral χ j l m T b y₁ y₂ v) {w | w.re ∈ Icc (0:ℝ) (1/4)} := by
  intro w hw
  have hz := GL2InteriorWeight.closedStrip_subset (by norm_num : (0:ℝ)<1/4)
    (CoupledPlusInterior.rotated_mem_closedStrip (δ:=1/4) (w:=w) (by norm_num at hw ⊢;exact hw))
  have hc : Complex.cos ((Real.pi:ℂ)*w)≠0 := by
    simpa only [Complex.re_add_im] using ShortCoshSpectral.cos_line_ne_zero hw w.im
  have ht : DifferentiableAt ℂ (fun w : ℂ => Complex.tan ((Real.pi:ℂ)*w)) w := by
    simp only [Complex.tan_eq_sin_div_cos]
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hc
  have hh : Complex.cosh (-I*w-(b:ℂ))≠0 := by
    apply SpectralTest.cosh_ne_zero
    simpa only [Complex.re_add_im] using shifted_im hw w.im b
  have hd : DifferentiableAt ℂ (density T b) w := by
    unfold density
    exact (((differentiableAt_id.neg.mul ht).mul (DifferentiableAt.div (by fun_prop) (by fun_prop) hh)).div_const _)
  have h₁ := (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w
    (show DifferentiableAt ℂ (fun w : ℂ => -I*w) w by fun_prop)
  have h₂ := (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w
    (show DifferentiableAt ℂ (fun w : ℂ => -I*w) w by fun_prop)
  exact (((((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (-2*(w-(b:ℂ)*I))^j) w).mul hd).mul h₁).mul h₂).mul (by fun_prop)).differentiableWithinAt

end DirichletWeylBound.UnitPacketSpectral
