module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRoot
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowSeedPacketStrip

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortRootStripBounds
open Complex Set

lemma cos_pos : 0<Real.cos (5/4) := Real.cos_pos_of_mem_Ioo
  ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩

lemma cos_le {r : ℝ} (hr : |r|≤5/4) : Real.cos (5/4)≤Real.cos r := by
  rw [←Real.cos_abs r]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg r) (by linarith [Real.pi_gt_three]) hr

lemma inv_cosh_bound {z : ℂ} (hz : |z.im|≤5/4) :
    ‖1/Complex.cosh z‖≤(2/Real.cos (5/4))*Real.exp (-|z.re|) := by
  have h : Real.cosh z.re*Real.cos (5/4)≤‖Complex.cosh z‖ := by
    apply (mul_le_mul_of_nonneg_left (cos_le hz) (Real.cosh_pos _).le).trans
    rw [←SpectralTest.cosh_re_eq]
    exact Complex.re_le_norm _
  rw [norm_div,norm_one]
  calc
    _ ≤ 1/(Real.cosh z.re*Real.cos (5/4)) := one_div_le_one_div_of_le (mul_pos (Real.cosh_pos _) cos_pos) h
    _ = (1/Real.cos (5/4))*(1/Real.cosh z.re) := by ring
    _ ≤ (1/Real.cos (5/4))*(2*Real.exp (-|z.re|)) :=
      mul_le_mul_of_nonneg_left (SpectralTest.inv_cosh_le _) (one_div_nonneg.mpr cos_pos.le)
    _ = _ := by ring

lemma shifted_im {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {z : ℂ} (hz : |z.im|≤5/4) :
    |((z-(T:ℂ))/(Δ:ℂ)).im|≤5/4 := by
  simp only [div_ofReal_im,sub_im,ofReal_im,sub_zero,abs_div,abs_of_pos (by linarith : 0<Δ)]
  exact (div_le_self (abs_nonneg _) hΔ).trans hz

lemma short_bound {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {z : ℂ} (hz : |z.im|≤5/4) :
    ‖SpectralTest.shortTest T Δ z‖≤(2/Real.cos (5/4))*
      (Real.exp (-|(z.re-T)/Δ|)+Real.exp (-|(z.re+T)/Δ|)) := by
  have h₁:=inv_cosh_bound (shifted_im hΔ T hz)
  have h₂:=inv_cosh_bound (shifted_im hΔ (-T) hz)
  simp only [div_ofReal_re,sub_re,ofReal_re] at h₁
  simp only [div_ofReal_re,sub_re,add_re,ofReal_re,ofReal_neg,sub_neg_eq_add] at h₂
  unfold SpectralTest.shortTest
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma sqrt_norm_sq (z : ℂ) : ‖Complex.sqrt z‖^2=‖z‖ := by
  rw [←norm_pow,Complex.sqrt,Complex.cpow_ofNat_inv_pow]

lemma sqrt_short_bound {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {z : ℂ} (hz : |z.im|≤5/4) :
    ‖Complex.sqrt (SpectralTest.shortTest T Δ z)‖≤Real.sqrt (2/Real.cos (5/4))*
      (Real.exp (-|(z.re-T)/(2*Δ)|)+Real.exp (-|(z.re+T)/(2*Δ)|)) := by
  have hΔ0 : 0<Δ := by linarith
  have hs (u : ℝ) : (Real.exp (-|u/(2*Δ)|))^2=Real.exp (-|u/Δ|) := by
    rw [←Real.exp_nat_mul]
    congr 1
    rw [abs_div,abs_div,abs_of_pos hΔ0,abs_of_pos (by positivity : 0<2*Δ)]
    push_cast
    ring
  have hp : 0≤2/Real.cos (5/4) := div_nonneg (by norm_num) cos_pos.le
  have h := short_bound hΔ T hz
  rw [←sqrt_norm_sq (SpectralTest.shortTest T Δ z)] at h
  have hsq := Real.sq_sqrt hp
  have ha:=hs (z.re-T)
  have hb:=hs (z.re+T)
  have hea:=Real.exp_pos (-|(z.re-T)/(2*Δ)|)
  have heb:=Real.exp_pos (-|(z.re+T)/(2*Δ)|)
  have hn := norm_nonneg (Complex.sqrt (SpectralTest.shortTest T Δ z))
  apply (sq_le_sq₀ hn (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hea.le heb.le))).mp
  rw [mul_pow,hsq]
  calc
    _ ≤ (2/Real.cos (5/4))*((Real.exp (-|(z.re-T)/(2*Δ)|))^2+
        (Real.exp (-|(z.re+T)/(2*Δ)|))^2) := by rw [ha,hb];exact h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hea.le heb.le]) hp

/-- Root and I-Bessel hyperbolic factors can be cancelled before integrating the short tails. -/
theorem exists_root_bound : ∃C : ℝ,0<C ∧ ∀T Δ : ℝ,1≤Δ → ∀z : ℂ,|z.im|≤5/4 →
    ‖AdmissibleShortRoot.root T Δ z‖≤C*(1+|z.re|)^3/
      Real.sqrt (Real.cosh (Real.pi*z.re))*
        (Real.exp (-|(z.re-T)/(2*Δ)|)+Real.exp (-|(z.re+T)/(2*Δ)|)) := by
  obtain ⟨A,hA,hb⟩ := LowSeedPacketStrip.exists_root_bound
  refine ⟨2*A*Real.sqrt (2/Real.cos (5/4)),by have := cos_pos;positivity,?_⟩
  intro T Δ hΔ z hz
  have hd : (1/2:ℝ)≤Real.sqrt (T^2+1/4) := by
    have h := Real.sq_sqrt (show 0≤T^2+1/4 by positivity)
    nlinarith [Real.sqrt_nonneg (T^2+1/4),sq_nonneg T]
  rw [AdmissibleShortRoot.root,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (A*(1+|z.re|)^3/Real.sqrt (Real.cosh (Real.pi*z.re)))*
        (Real.sqrt (2/Real.cos (5/4))*(Real.exp (-|(z.re-T)/(2*Δ)|)+
          Real.exp (-|(z.re+T)/(2*Δ)|)))/(1/2) := by
      apply div_le_div₀ (by positivity) (mul_le_mul (hb z hz) (sqrt_short_bound hΔ T hz)
        (norm_nonneg _) (by positivity)) (by norm_num) hd
    _ = _ := by ring

end DirichletWeylBound.ShortRootStripBounds
