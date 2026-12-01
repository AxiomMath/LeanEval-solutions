module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowPlusBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2InteriorWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPoissonWeight

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CoupledPlusInterior

open Complex MeasureTheory Set Filter Metric
open scoped Topology

noncomputable def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x t : ℝ) : ℂ :=
  PlusBesselTransform.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t *
    GL2AFEWeight.weight χ 1 t y₁ * GL2AFEWeight.weight χ 2 t y₂

noncomputable def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ) : ℂ :=
  (2*I) * ∫ t : ℝ, integrand χ T y₁ y₂ x t

lemma integrand_eq_plusKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x t : ℝ) :
    integrand χ T y₁ y₂ x t = CoupledPoissonWeight.plusKernel t x * (t : ℂ) *
      SpectralTest.lowTest T (t : ℂ) * GL2AFEWeight.weight χ 1 t y₁ * GL2AFEWeight.weight χ 2 t y₂ := by
  have he : I*((2*t : ℝ) : ℂ) = 2*I*(t : ℂ) := by push_cast; ring
  simp only [integrand,PlusBesselTransform.kernel,CoupledPoissonWeight.plusKernel,he]

noncomputable def rotatedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ x : ℝ) (w : ℂ) : ℂ :=
  LowPlusBessel.rotatedKernel T x w * GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁ *
    GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂

lemma rotated_mem_closedStrip {δ : ℝ} {w : ℂ} (hw : w.re ∈ Icc 0 (1/2-δ)) :
    -I*w ∈ GL2InteriorWeight.closedStrip δ := by
  change |(-I*w).im| ≤ 1/2-δ
  simp only [mul_im,I_re,neg_im,I_im,zero_mul,neg_mul,one_mul,zero_add,abs_neg]
  rw [abs_of_nonneg hw.1]
  exact hw.2

lemma exists_scaledJet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ),
      z ∈ GL2InteriorWeight.closedStrip δ → ∀ y : ℝ, 0 < y → ‖GL2ComplexWeight.scaledJet χ j k z y‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := GL2InteriorWeight.exists_scaledJet_full_decay hδ hδ' j hj k 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro q χ z hz y hy
  apply (hb χ z hz y hy).trans
  have hh : (1+y/(1+|z.re|)^j)^(-(1 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)
  simpa using mul_le_mul_of_nonneg_left hh hC.le

lemma differentiableOn_rotatedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    DifferentiableOn ℂ (rotatedJet χ l m T y₁ y₂ x) {w : ℂ | w.re ∈ Icc 0 (1/2-δ)} := by
  intro w hw
  have hz := GL2InteriorWeight.closedStrip_subset hδ (rotated_mem_closedStrip hw)
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w (by fun_prop)
  have hk : DifferentiableOn ℂ (LowPlusBessel.rotatedKernel T x) {w : ℂ | w.re ∈ Icc 0 (1/2-δ)} :=
    (LowPlusBessel.differentiableOn_rotatedKernel (T := T) hx).mono (fun w hw => ⟨hw.1,by linarith [hw.2]⟩)
  exact ((hk w hw).mul h₁.differentiableWithinAt).mul h₂.differentiableWithinAt

lemma exists_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0 : ℝ) (1/2-δ), ∀ u : ℝ, ‖rotatedJet χ l m T y₁ y₂ x ((c : ℂ)+(u : ℂ)*I)‖ ≤ g u) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := exists_scaledJet_bound hδ hδ' 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := exists_scaledJet_bound hδ hδ' 2 (by norm_num) m
  obtain ⟨g,hg,hb,ht,hbot⟩ := LowPlusBessel.exists_strip_gaussian_majorant hT hx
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
    rotatedJet χ 0 0 T y₁ y₂ x ((0 : ℂ)+(u : ℂ)*I) = integrand χ T y₁ y₂ x u := by
  have he : -I*((0 : ℂ)+(u : ℂ)*I) = (u : ℂ) := by ring_nf; simp
  simp only [rotatedJet,he,LowPlusBessel.rotatedKernel_zero,integrand]
  change _ * GL2ComplexWeight.weight χ 1 (u : ℂ) y₁ * GL2ComplexWeight.weight χ 2 (u : ℂ) y₂ = _
  rw [GL2ComplexWeight.weight_real,GL2ComplexWeight.weight_real]

lemma transform_eq_shifted_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    transform χ T y₁ y₂ x = (2*I)*VerticalContour.verticalIntegral (rotatedJet χ 0 0 T y₁ y₂ x) (1/2-δ) := by
  rw [← verticalIntegral_zero_eq_shift χ 0 0 hδ hδ' hT hy₁ hy₂ hx,transform,VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero,rotatedJet_zero]

lemma exists_J_interior_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ x : ℝ), 0 < x →
      ‖BesselJ.J (((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ)) x‖ ≤
        C*x^(1-2*δ)*(1+|τ|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*τ)) /
          ‖(1/2 : ℂ)+I*(τ : ℂ)‖ := by
  obtain ⟨C,hC,hcomp⟩ := GL2InteriorGamma.exists_Gamma_positive_shift (1/2) (3/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro τ x hx
  let a : ℝ := 3/2-2*δ
  have ha : 0 < a := by dsimp [a]; linarith
  have hG : 0 < ‖Gamma ((a : ℂ)+I*(τ : ℂ))‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by simpa using ha))
  have hH : 0 < ‖Gamma ((3/2 : ℂ)+I*(τ : ℂ))‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by norm_num))
  have hb := hcomp a (2*δ) τ (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by linarith) (by linarith)
  have he : ((a+2*δ : ℝ) : ℂ)+I*(τ : ℂ) = (3/2 : ℂ)+I*(τ : ℂ) := by dsimp [a]; push_cast; ring
  rw [he] at hb
  have hinv : ‖Gamma ((a : ℂ)+I*(τ : ℂ))‖⁻¹ ≤ C*(1+|τ|)^(2*δ) / ‖Gamma ((3/2 : ℂ)+I*(τ : ℂ))‖ := by
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hG hH).mpr (by simpa only [one_mul] using hb)
  have hi := LowPlusBessel.norm_poissonIntegral_le_pi (ν := ((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ)) (by simp; linarith) x
  have hg : Gamma ((3/2 : ℂ)+I*(τ : ℂ)) =
      ((1/2 : ℂ)+I*(τ : ℂ))*Gamma ((1/2 : ℂ)+I*(τ : ℂ)) := by
    rw [show (3/2 : ℂ)+I*(τ : ℂ) = ((1/2 : ℂ)+I*(τ : ℂ))+1 by ring]
    exact Gamma_add_one _ (LowPlusBessel.half_add_imaginary_ne_zero τ)
  have hn : 0 < ‖(1/2 : ℂ)+I*(τ : ℂ)‖ := norm_pos_iff.mpr (LowPlusBessel.half_add_imaginary_ne_zero τ)
  rw [BesselJ.J,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have he' : (((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ))+1/2 = (a : ℂ)+I*(τ : ℂ) := by dsimp [a]; push_cast; ring
  rw [he']
  simp only [add_re,ofReal_re,mul_re,I_re,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
  calc
    _ = ((x/2)^(1-2*δ)*‖Gamma ((a : ℂ)+I*(τ : ℂ))‖⁻¹/Real.sqrt Real.pi)*
        ‖BesselJ.poissonIntegral (((1-2*δ : ℝ) : ℂ)+I*(τ : ℂ)) x‖ := by ring
    _ ≤ (x^(1-2*δ)*(C*(1+|τ|)^(2*δ)/‖Gamma ((3/2 : ℂ)+I*(τ : ℂ))‖)/Real.sqrt Real.pi)*Real.pi := by
      gcongr
      all_goals linarith
    _ = _ := by
      rw [hg,norm_mul,BesselJ.norm_Gamma_half_imaginary]
      have hp := Real.sq_sqrt Real.pi_pos.le
      have hc := Real.sqrt_pos.mpr (Real.cosh_pos (Real.pi*τ))
      have hpi := Real.sqrt_pos.mpr Real.pi_pos
      field_simp
      rw [hp]

lemma norm_interior_add_imaginary_le {c : ℝ} (hc : c ∈ Icc 0 (1/2 : ℝ)) (u : ℝ) :
    ‖(c : ℂ)+(u : ℂ)*I‖ ≤ ‖(1/2 : ℂ)+I*((2*u : ℝ) : ℂ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply]
  norm_num
  nlinarith [sq_nonneg u,hc.1,hc.2]

lemma cos_interior_pos {c : ℝ} (hc : c ∈ Ico 0 (1/2 : ℝ)) : 0 < Real.cos (Real.pi*c) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos,hc.1,hc.2]

lemma norm_canceledRatio_interior_mul_sqrt_le {c : ℝ} (hc : c ∈ Ico 0 (1/2 : ℝ)) (u : ℝ) :
    ‖LowPlusBessel.canceledRatio ((c : ℂ)+(u : ℂ)*I)‖ *
      Real.sqrt (Real.cosh (Real.pi*(2*u))) ≤ (2/Real.cos (Real.pi*c))*(1+|u|)^2 := by
  have hcos := cos_interior_pos hc
  have h1 : (1/2 : ℂ)+((c : ℂ)+(u : ℂ)*I) ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh; linarith [hc.1]
  have h2 : (1/2 : ℂ)-((c : ℂ)+(u : ℂ)*I) ≠ 0 := by
    intro he; have hh := congrArg Complex.re he; simp at hh; linarith [hc.2]
  have hden : Real.cos (Real.pi*c)*Real.cosh (Real.pi*u) ≤
      ‖Complex.cos ((Real.pi : ℂ)*((c : ℂ)+(u : ℂ)*I))‖ := by
    have hh := Complex.re_le_norm (Complex.cos ((Real.pi : ℂ)*((c : ℂ)+(u : ℂ)*I)))
    have hre : (Complex.cos ((Real.pi : ℂ)*((c : ℂ)+(u : ℂ)*I))).re = Real.cos (Real.pi*c)*Real.cosh (Real.pi*u) := by
      rw [show (Real.pi : ℂ)*((c : ℂ)+(u : ℂ)*I) = ((Real.pi*c : ℝ) : ℂ)+((Real.pi*u : ℝ) : ℂ)*I by push_cast; ring,
        Complex.cos_add_mul_I]
      simp only [← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_sinh,
        sub_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero]
    rw [hre] at hh
    exact hh
  have hden0 : 0 < ‖Complex.cos ((Real.pi : ℂ)*((c : ℂ)+(u : ℂ)*I))‖ :=
    (mul_pos hcos (Real.cosh_pos _)).trans_le hden
  have hnum : ‖(1/4 : ℂ)-((c : ℂ)+(u : ℂ)*I)^2‖ ≤ (1+|u|)^2 := by
    have hh := norm_sub_le (1/4 : ℂ) (((c : ℂ)+(u : ℂ)*I)^2)
    rw [norm_pow,Complex.sq_norm,Complex.normSq_apply] at hh
    norm_num at hh
    nlinarith [hc.1,hc.2,sq_abs u,abs_nonneg u]
  rw [LowPlusBessel.canceledRatio_eq h1 h2,norm_div]
  calc
    _ ≤ ((1+|u|)^2/(Real.cos (Real.pi*c)*Real.cosh (Real.pi*u)))*(2*Real.cosh (Real.pi*u)) := by
      apply mul_le_mul _ (LowPlusBessel.sqrt_cosh_two_le u) (Real.sqrt_nonneg _) (by positivity)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by field_simp

lemma exists_rotatedKernel_interior_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x → ∀ u : ℝ,
      ‖LowPlusBessel.rotatedKernel T x (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)‖ ≤
        (C*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)) := by
  obtain ⟨C,hC,hJ⟩ := exists_J_interior_bound hδ hδ'
  have hc : 1/2-δ ∈ Ico (0 : ℝ) (1/2) := ⟨by linarith,by linarith⟩
  have hcos := cos_interior_pos hc
  refine ⟨C*2^(2*δ)*(2/Real.cos (Real.pi*(1/2-δ)))*Real.exp (1/4),by positivity,?_⟩
  intro T x hT hx u
  let w : ℂ := ((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I
  have hj : ‖BesselJ.J (2*w) x‖*‖w‖ ≤
      C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*(2*u))) := by
    have he : 2*w = ((1-2*δ : ℝ) : ℂ)+I*((2*u : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
    rw [he]
    calc
      _ ≤ (C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*(2*u))) /
          ‖(1/2 : ℂ)+I*((2*u : ℝ) : ℂ)‖)*‖(1/2 : ℂ)+I*((2*u : ℝ) : ℂ)‖ := by
        exact mul_le_mul (hJ (2*u) x hx) (norm_interior_add_imaginary_le ⟨hc.1,hc.2.le⟩ u) (norm_nonneg _) (by positivity)
      _ = _ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (LowPlusBessel.half_add_imaginary_ne_zero (2*u)))
  have hh : (1+|2*u|)^(2*δ) ≤ 2^(2*δ)*(1+|u|)^(2*δ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hq := norm_canceledRatio_interior_mul_sqrt_le hc u
  have he := LowPlusBessel.norm_rotated_gaussian_le hT ⟨hc.1,hc.2.le⟩ u
  change ‖LowPlusBessel.rotatedKernel T x w‖ ≤ _
  rw [LowPlusBessel.rotatedKernel,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,
    norm_neg,norm_I,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = (‖BesselJ.J (2*w) x‖*‖w‖*‖LowPlusBessel.canceledRatio w‖)*‖Complex.exp ((w/(T : ℂ))^2)‖/T^2 := by ring
    _ ≤ (C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*(‖LowPlusBessel.canceledRatio w‖*Real.sqrt (Real.cosh (Real.pi*(2*u)))))*
        (Real.exp (1/4)*Real.exp (-(u/T)^2))/T^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg T)
      apply mul_le_mul _ he (norm_nonneg _) (by positivity)
      calc
        _ ≤ (C*x^(1-2*δ)*(1+|2*u|)^(2*δ)*Real.sqrt (Real.cosh (Real.pi*(2*u))))*‖LowPlusBessel.canceledRatio w‖ :=
          mul_le_mul_of_nonneg_right hj (norm_nonneg _)
        _ = _ := by ring
    _ ≤ (C*x^(1-2*δ)*(2^(2*δ)*(1+|u|)^(2*δ))*((2/Real.cos (Real.pi*(1/2-δ)))*(1+|u|)^2))*
        (Real.exp (1/4)*Real.exp (-(u/T)^2))/T^2 := by gcongr
    _ = _ := by
      rw [Real.rpow_add (by positivity : 0 < 1+|u|),Real.rpow_two]
      ring

lemma integrable_gaussian_height_cube :
    Integrable (fun v : ℝ => Real.exp (-v^2)*(1+|v|)^3) := by
  have h0 := SpectralTest.integrable_abs_pow_gaussian (a := 1) zero_lt_one 0
  have h1 := SpectralTest.integrable_abs_pow_gaussian (a := 1) zero_lt_one 1
  have h2 := SpectralTest.integrable_abs_pow_gaussian (a := 1) zero_lt_one 2
  have h3 := SpectralTest.integrable_abs_pow_gaussian (a := 1) zero_lt_one 3
  refine (((h0.add (h1.const_mul 3)).add (h2.const_mul 3)).add h3).congr
    (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply,pow_zero,pow_one,one_mul]
  ring_nf

theorem affine_weighted_integral_cube (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u)
    (hfi : Integrable (fun u => f u * (1 + |u|) ^ 3))
    {a : ℝ} (ha : 0 < a) (b p : ℝ) (hp0 : 0 ≤ p) (hp3 : p ≤ 3) :
    Integrable (fun u => f ((u-b)/a) * (1 + |u|) ^ p) ∧
    (∫ u, f ((u-b)/a) * (1 + |u|) ^ p) ≤
      a * (1 + |b| + a) ^ p * ∫ v, f v * (1 + |v|) ^ 3 := by
  have hb0 : 0 < 1 + |b| + a := by positivity
  have hbound (v : ℝ) :
      f v * (1 + |a*v+b|) ^ p ≤
        (1 + |b| + a) ^ p * (f v * (1 + |v|) ^ 3) := by
    have habs : 1 + |a*v+b| ≤ (1 + |b| + a) * (1 + |v|) := by
      have hh := abs_add_le (a*v) b
      rw [abs_mul, abs_of_pos ha] at hh
      nlinarith [abs_nonneg b, abs_nonneg v, mul_nonneg (abs_nonneg b) (abs_nonneg v)]
    calc
      _ ≤ f v * (((1 + |b| + a) * (1 + |v|)) ^ p) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) habs hp0) (hf0 v)
      _ = (1 + |b| + a) ^ p * (f v * (1 + |v|) ^ p) := by
        rw [Real.mul_rpow hb0.le (by positivity)]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.rpow_ofNat] using
            (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + |v| from le_add_of_nonneg_right (abs_nonneg v)) hp3)) (hf0 v)
  have hi : Integrable (fun v => f v * (1 + |a*v+b|) ^ p) := by
    apply (hfi.const_mul ((1 + |b| + a) ^ p)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 v) (by positivity))]
      exact hbound v
  let g : ℝ → ℝ := fun u => f ((u-b)/a) * (1 + |u|) ^ p
  have he (v : ℝ) : g (a*v+b) = f v * (1 + |a*v+b|) ^ p := by
    dsimp [g]
    congr 2
    field_simp
    ring
  have hgi : Integrable g := by
    have hh : Integrable (fun v => g (a*v+b)) := hi.congr (Filter.Eventually.of_forall fun v => (he v).symm)
    have hshift := (integrable_comp_mul_left_iff (fun u => g (u+b)) ha.ne').mp hh
    simpa only [sub_eq_add_neg, neg_add_cancel_right] using hshift.comp_add_right (-b)
  refine ⟨hgi, ?_⟩
  change (∫ u, g u) ≤ _
  rw [SpectralTestMoments.integral_affine g ha b]
  simp_rw [he]
  calc
    _ ≤ a * ∫ v, (1 + |b| + a) ^ p * (f v * (1 + |v|) ^ 3) :=
      mul_le_mul_of_nonneg_left (integral_mono hi (hfi.const_mul _) hbound) ha.le
    _ = _ := by rw [integral_const_mul]; ring

lemma exists_gaussian_rpow_moment {p : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun u : ℝ => Real.exp (-(u/T)^2)*(1+|u|)^p) ∧
      (∫ u : ℝ, Real.exp (-(u/T)^2)*(1+|u|)^p) ≤ C*T^(p+1) := by
  let M : ℝ := ∫ v : ℝ, Real.exp (-v^2)*(1+|v|)^3
  refine ⟨2^p*(|M|+1),by positivity,?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  obtain ⟨hi,hm⟩ := affine_weighted_integral_cube (fun v : ℝ => Real.exp (-v^2))
    (by fun_prop) (fun _ => (Real.exp_pos _).le) integrable_gaussian_height_cube hT0 0 p hp0 hp3
  simp only [sub_zero,abs_zero,add_zero] at hi hm
  refine ⟨hi,?_⟩
  calc
    _ ≤ T*(1+T)^p*M := hm
    _ ≤ T*(2*T)^p*(|M|+1) := by
      gcongr
      · linarith
      · exact (le_abs_self M).trans (by linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT0.le,Real.rpow_add hT0,Real.rpow_one]; ring

lemma exists_rotatedJet_line_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      Integrable (fun u : ℝ => rotatedJet χ l m T y₁ y₂ x (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)) ∧
      ‖VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (1/2-δ)‖ ≤
        C*x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨K,hK,hk⟩ := exists_rotatedKernel_interior_bound hδ hδ'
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

/-- Both actual GL₂ factors are retained in the shifted transform; constants depend on the interior gap. -/
theorem exists_transform_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖transform χ T y₁ y₂ x‖ ≤ C*x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨C,hC,hb⟩ := exists_rotatedJet_line_bound hδ hδ' 0 0
  refine ⟨2*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  rw [transform_eq_shifted_line χ hδ hδ' hT hy₁ hy₂ hx,norm_mul]
  have hn : ‖(2 : ℂ)*I‖ = 2 := by simp
  rw [hn]
  calc
    _ ≤ 2*(C*x^(1-2*δ)*T^(1+2*δ)) := mul_le_mul_of_nonneg_left (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).2 (by norm_num)
    _ = _ := by ring

noncomputable def weightConstant (j : ℕ) (hj : 1 ≤ j) (k : ℕ) : ℝ :=
  (exists_scaledJet_bound (δ := 1/4) (by norm_num) (by norm_num) j hj k).choose

lemma weightConstant_pos (j : ℕ) (hj : 1 ≤ j) (k : ℕ) : 0 < weightConstant j hj k :=
  (exists_scaledJet_bound (δ := 1/4) (by norm_num) (by norm_num) j hj k).choose_spec.1

lemma normalized_weight_le {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    y^k*‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤ weightConstant j hj k := by
  have h := (exists_scaledJet_bound (δ := 1/4) (by norm_num) (by norm_num) j hj k).choose_spec.2 χ (t : ℂ)
    (by norm_num [GL2InteriorWeight.closedStrip]) y hy
  rw [GL2ComplexWeight.scaledJet_real χ j hj k t hy,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy] at h
  exact h

lemma weight_deriv_le {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (t : ℝ) {b y : ℝ} (hb : 0 < b) (hy : b ≤ y) :
    ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤ weightConstant j hj k/b^k := by
  apply (le_div_iff₀ (pow_pos hb k)).mpr
  calc
    _ = b^k*‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ := by ring
    _ ≤ y^k*‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ := by gcongr
    _ ≤ _ := normalized_weight_le χ j hj k t (hb.trans_le hy)

lemma continuous_weight_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun t : ℝ => iteratedDeriv k (GL2AFEWeight.weight χ j t) y) := by
  have hc : Continuous (fun t : ℝ => GL2ComplexWeight.scaledJet χ j k (t : ℂ) y) := by
    apply (GL2ComplexWeight.differentiableOn_scaledJet χ j hj k hy).continuousOn.comp_continuous Complex.continuous_ofReal
    intro t
    norm_num [GL2ComplexWeight.strip]
  have he (t : ℝ) : iteratedDeriv k (GL2AFEWeight.weight χ j t) y =
      GL2ComplexWeight.scaledJet χ j k (t : ℂ) y/(y : ℂ)^k := by
    rw [GL2ComplexWeight.scaledJet_real χ j hj k t hy]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp
  simp_rw [he]
  exact hc.div_const _

lemma hasDerivAt_weight_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (iteratedDeriv k (GL2AFEWeight.weight χ j t)) (iteratedDeriv (k+1) (GL2AFEWeight.weight χ j t) y) y := by
  have he : iteratedDeriv k (GL2AFEWeight.weight χ j t) =ᶠ[𝓝 y] GL2AFEWeightDerivative.lineDerivative χ j k t 2 := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact GL2AFEWeightDerivative.iteratedDeriv_eq_lineDerivative χ j hj k t (by norm_num) hz
  rw [GL2AFEWeightDerivative.iteratedDeriv_eq_lineDerivative χ j hj (k+1) t (c := 2) (by norm_num) hy]
  exact (GL2AFEWeightDerivative.hasDerivAt_lineDerivative χ j hj k t (by norm_num) hy).congr_of_eventuallyEq he

noncomputable def realJetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ x t : ℝ) : ℂ :=
  PlusBesselTransform.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t *
    iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ * iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂

noncomputable def realJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ x : ℝ) : ℂ := (2*I)*∫ t : ℝ, realJetIntegrand χ l m T y₁ y₂ x t

lemma realJet_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ) :
    realJet χ 0 0 T y₁ y₂ x = transform χ T y₁ y₂ x := by
  simp only [realJet,realJetIntegrand,transform,integrand,iteratedDeriv_zero]

lemma continuous_real_kernel (T : ℝ) {x : ℝ} (hx : 0 < x) :
    Continuous (PlusBesselTransform.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x) := by
  have h : Continuous (fun u : ℝ => LowPlusBessel.rotatedKernel T x ((0 : ℂ)+(u : ℂ)*I)) := by
    apply (LowPlusBessel.differentiableOn_rotatedKernel hx).continuousOn.comp_continuous (by fun_prop)
    intro u
    norm_num
  simpa only [LowPlusBessel.rotatedKernel_zero] using h

lemma integrable_real_kernel {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) :
    Integrable (PlusBesselTransform.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x) := by
  obtain ⟨g,hg,hb,_,_⟩ := LowPlusBessel.exists_strip_gaussian_majorant hT hx
  apply hg.mono' (continuous_real_kernel T hx).aestronglyMeasurable
  exact Eventually.of_forall (fun u => by simpa only [Complex.ofReal_zero,LowPlusBessel.rotatedKernel_zero] using hb 0 (by norm_num) u)

noncomputable def localConstant (b c : ℝ) (l m : ℕ) : ℝ :=
  (weightConstant 1 (by norm_num) l/b^l)*(weightConstant 2 (by norm_num) m/c^m)

lemma localConstant_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (l m : ℕ) : 0 < localConstant b c l m :=
  mul_pos (div_pos (weightConstant_pos 1 (by norm_num) l) (pow_pos hb l))
    (div_pos (weightConstant_pos 2 (by norm_num) m) (pow_pos hc m))

lemma norm_realJetIntegrand_le {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T x : ℝ)
    {b c y₁ y₂ : ℝ} (hb : 0 < b) (hc : 0 < c) (hy₁ : b ≤ y₁) (hy₂ : c ≤ y₂) (t : ℝ) :
    ‖realJetIntegrand χ l m T y₁ y₂ x t‖ ≤ localConstant b c l m *
      ‖PlusBesselTransform.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t‖ := by
  have h₁ := weight_deriv_le χ 1 (by norm_num) l t hb hy₁
  have h₂ := weight_deriv_le χ 2 (by norm_num) m t hc hy₂
  have h₁0 := (norm_nonneg _).trans h₁
  rw [realJetIntegrand,norm_mul,norm_mul]
  calc
    _ ≤ ‖PlusBesselTransform.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t‖ *
        (weightConstant 1 (by norm_num) l/b^l)*(weightConstant 2 (by norm_num) m/c^m) := by gcongr
    _ = _ := by unfold localConstant; ring

lemma continuous_realJetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T : ℝ)
    {x y₁ y₂ : ℝ} (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Continuous (realJetIntegrand χ l m T y₁ y₂ x) :=
  ((continuous_real_kernel T hx).mul (continuous_weight_deriv χ 1 (by norm_num) l hy₁)).mul
    (continuous_weight_deriv χ 2 (by norm_num) m hy₂)

lemma integrable_realJetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T x y₁ y₂ : ℝ} (hT : 1 ≤ T) (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Integrable (realJetIntegrand χ l m T y₁ y₂ x) :=
  ((integrable_real_kernel hT hx).norm.const_mul (localConstant y₁ y₂ l m)).mono'
    (continuous_realJetIntegrand χ l m T hx hy₁ hy₂).aestronglyMeasurable
    (Eventually.of_forall (norm_realJetIntegrand_le χ l m T x hy₁ hy₂ le_rfl le_rfl))

lemma hasDerivAt_realJetIntegrand_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T : ℝ)
    {y₁ : ℝ} (hy₁ : 0 < y₁) (y₂ x t : ℝ) :
    HasDerivAt (fun y₁ => realJetIntegrand χ l m T y₁ y₂ x t) (realJetIntegrand χ (l+1) m T y₁ y₂ x t) y₁ :=
  ((hasDerivAt_weight_deriv χ 1 (by norm_num) l t hy₁).const_mul _).mul_const _

lemma hasDerivAt_realJetIntegrand_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ : ℝ)
    {y₂ : ℝ} (hy₂ : 0 < y₂) (x t : ℝ) :
    HasDerivAt (fun y₂ => realJetIntegrand χ l m T y₁ y₂ x t) (realJetIntegrand χ l (m+1) T y₁ y₂ x t) y₂ :=
  (hasDerivAt_weight_deriv χ 2 (by norm_num) m t hy₂).const_mul _

lemma hasDerivAt_realJet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T x y₁ y₂ : ℝ} (hT : 1 ≤ T) (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    HasDerivAt (fun y₁ => realJet χ l m T y₁ y₂ x) (realJet χ (l+1) m T y₁ y₂ x) y₁ := by
  have hn : Ioi (y₁/2) ∈ 𝓝 y₁ := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ z in 𝓝 y₁, AEStronglyMeasurable (realJetIntegrand χ l m T z y₂ x) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_realJetIntegrand χ l m T hx (lt_trans (by positivity) hz) hy₂).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₁/2), ‖realJetIntegrand χ (l+1) m T z y₂ x t‖ ≤
      localConstant (y₁/2) y₂ (l+1) m * ‖PlusBesselTransform.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t‖ := by
    exact Eventually.of_forall (fun t z hz => norm_realJetIntegrand_le χ (l+1) m T x (by positivity) hy₂ hz.le le_rfl t)
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₁/2),
      HasDerivAt (fun y₁ => realJetIntegrand χ l m T y₁ y₂ x t) (realJetIntegrand χ (l+1) m T z y₂ x t) z := by
    exact Eventually.of_forall (fun t z hz => hasDerivAt_realJetIntegrand_y1 χ l m T (lt_trans (by positivity) hz) y₂ x t)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm (integrable_realJetIntegrand χ l m hT hx hy₁ hy₂)
    (continuous_realJetIntegrand χ (l+1) m T hx hy₁ hy₂).aestronglyMeasurable hb
    ((integrable_real_kernel hT hx).norm.const_mul _) hd).2).const_mul (2*I)

lemma hasDerivAt_realJet_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T x y₁ y₂ : ℝ} (hT : 1 ≤ T) (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    HasDerivAt (fun y₂ => realJet χ l m T y₁ y₂ x) (realJet χ l (m+1) T y₁ y₂ x) y₂ := by
  have hn : Ioi (y₂/2) ∈ 𝓝 y₂ := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ z in 𝓝 y₂, AEStronglyMeasurable (realJetIntegrand χ l m T y₁ z x) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_realJetIntegrand χ l m T hx hy₁ (lt_trans (by positivity) hz)).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₂/2), ‖realJetIntegrand χ l (m+1) T y₁ z x t‖ ≤
      localConstant y₁ (y₂/2) l (m+1) * ‖PlusBesselTransform.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t‖ := by
    exact Eventually.of_forall (fun t z hz => norm_realJetIntegrand_le χ l (m+1) T x hy₁ (by positivity) le_rfl hz.le t)
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ Ioi (y₂/2),
      HasDerivAt (fun y₂ => realJetIntegrand χ l m T y₁ y₂ x t) (realJetIntegrand χ l (m+1) T y₁ z x t) z := by
    exact Eventually.of_forall (fun t z hz => hasDerivAt_realJetIntegrand_y2 χ l m T y₁ (lt_trans (by positivity) hz) x t)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm (integrable_realJetIntegrand χ l m hT hx hy₁ hy₂)
    (continuous_realJetIntegrand χ l (m+1) T hx hy₁ hy₂).aestronglyMeasurable hb
    ((integrable_real_kernel hT hx).norm.const_mul _) hd).2).const_mul (2*I)

lemma iteratedDeriv_sequence (F : ℕ → ℝ → ℂ)
    (hd : ∀ k x, 0 < x → HasDerivAt (F k) (F (k+1) x) x) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (F 0) x = F k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have he : iteratedDeriv k (F 0) =ᶠ[𝓝 x] F k := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (hd k x hx).deriv

lemma iteratedDeriv_transform_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (l : ℕ)
    {T x y₁ y₂ : ℝ} (hT : 1 ≤ T) (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv l (fun y₁ => transform χ T y₁ y₂ x) y₁ = realJet χ l 0 T y₁ y₂ x := by
  simp_rw [← realJet_zero]
  exact iteratedDeriv_sequence (fun l z => realJet χ l 0 T z y₂ x)
    (fun l z hz => hasDerivAt_realJet_y1 χ l 0 hT hx hz hy₂) l hy₁

lemma iteratedDeriv_transform_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T x y₁ y₂ : ℝ} (hT : 1 ≤ T) (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ => transform χ T y₁ y₂ x) y₁) y₂ =
      realJet χ l m T y₁ y₂ x := by
  have he : (fun z => iteratedDeriv l (fun y₁ => transform χ T y₁ z x) y₁) =ᶠ[𝓝 y₂]
      (fun z => realJet χ l 0 T y₁ z x) := by
    filter_upwards [Ioi_mem_nhds hy₂] with z hz
    exact iteratedDeriv_transform_y1 χ l hT hx hy₁ hz
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (fun m z => realJet χ l m T y₁ z x)
    (fun m z hz => hasDerivAt_realJet_y2 χ l m hT hx hy₁ hz) m hy₂

lemma rotatedJet_real {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T x : ℝ)
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (u : ℝ) :
    rotatedJet χ l m T y₁ y₂ x ((0 : ℂ)+(u : ℂ)*I) =
      (y₁ : ℂ)^l*(y₂ : ℂ)^m*realJetIntegrand χ l m T y₁ y₂ x u := by
  have he : -I*((0 : ℂ)+(u : ℂ)*I) = (u : ℂ) := by ring_nf; simp
  rw [rotatedJet,he,LowPlusBessel.rotatedKernel_zero,
    GL2ComplexWeight.scaledJet_real χ 1 (by norm_num) l u hy₁,
    GL2ComplexWeight.scaledJet_real χ 2 (by norm_num) m u hy₂,realJetIntegrand]
  ring

lemma normalized_realJet_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T x y₁ y₂ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*realJet χ l m T y₁ y₂ x =
      (2*I)*VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (1/2-δ) := by
  rw [← verticalIntegral_zero_eq_shift χ l m hδ hδ' hT hy₁ hy₂ hx,VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero,rotatedJet_real χ l m T x hy₁ hy₂]
  rw [integral_const_mul,realJet]
  ring

theorem exists_realJet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      y₁^l*y₂^m*‖realJet χ l m T y₁ y₂ x‖ ≤ C*x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨C,hC,hb⟩ := exists_rotatedJet_line_bound hδ hδ' l m
  refine ⟨2*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have he := congrArg norm (normalized_realJet_eq_shift χ l m hδ hδ' hT hx hy₁ hy₂)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁,abs_of_pos hy₂,norm_ofNat,norm_I,mul_one] at he
  rw [he]
  calc
    _ ≤ 2*(C*x^(1-2*δ)*T^(1+2*δ)) := mul_le_mul_of_nonneg_left (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).2 (by norm_num)
    _ = _ := by ring

/-- All normalized mixed ordinary weight derivatives of the actual coupled transform have the same sharp interior loss. -/
theorem exists_mixed_derivative_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      y₁^l*y₂^m*‖iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ => transform χ T y₁ y₂ x) y₁) y₂‖ ≤
        C*x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨C,hC,hb⟩ := exists_realJet_bound hδ hδ' l m
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  rw [iteratedDeriv_transform_mixed χ l m hT hx hy₁ hy₂]
  exact hb χ T y₁ y₂ x hT hy₁ hy₂ hx

end DirichletWeylBound.CoupledPlusInterior
