module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WidePlusBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusWideHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoupledPlusWideContour
open Complex Set MeasureTheory Filter CoupledPlusInterior
open scoped Topology

/-- The whole genuine coupled contour has a polynomial times Gaussian majorant. -/
theorem exists_strip_exponential_bound (l m : ℕ) : ∃ A : ℝ, 0 < A ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ), 1 ≤ T →
      0 < y₁ → 0 < y₂ → 0 < x → x ≤ 1 → ∀ c ∈ Icc (0:ℝ) (3/4), ∀ u : ℝ,
      ‖rotatedJet χ l m T y₁ y₂ x ((c:ℂ)+(u:ℂ)*I)‖ ≤
        (A*y₁^(-2:ℝ)*y₂^(-2:ℝ)/T^2)*((1+|u|)^7*Real.exp (48*|u|-(u/T)^2)) := by
  obtain ⟨M,hM,hΓ⟩ := WideBesselScalar.exists_gamma_wide_bound
  obtain ⟨C,hC,hW⟩ := CoupledPlusWideHolomorphy.exists_weight_pair_bound l m
  refine ⟨(M*Real.pi/Real.sqrt Real.pi)*(M^2/Real.pi)*Real.exp (9/16)*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx hx' c hc u
  have hJ := WidePlusBessel.norm_J_strip_le hM (fun a u ha => (hΓ a u ha).2) hx hx' hc u
  have hQ := WideBesselScalar.norm_canceledRatio_wide_le hM (fun a u ha => (hΓ a u ha).1) hc u
  have hE := WideBesselScalar.norm_rotated_gaussian_wide_le hT hc u
  have hP := hW χ c u y₁ y₂ hc hy₁ hy₂
  have hw : ‖(c:ℂ)+(u:ℂ)*I‖ ≤ 1+|u| := by
    have h := norm_add_le (c:ℂ) ((u:ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at h
    linarith [hc.2]
  rw [rotatedJet,norm_mul,norm_mul,LowPlusBessel.rotatedKernel,norm_div,
    norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,norm_I,one_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = (‖BesselJ.J (2*((c:ℂ)+(u:ℂ)*I)) x‖*‖(c:ℂ)+(u:ℂ)*I‖*
        ‖Complex.exp ((((c:ℂ)+(u:ℂ)*I)/(T:ℂ))^2)‖*‖LowPlusBessel.canceledRatio ((c:ℂ)+(u:ℂ)*I)‖/T^2)*
        (‖GL2ComplexWeight.scaledJet χ 1 l (-I*((c:ℂ)+(u:ℂ)*I)) y₁‖*
          ‖GL2ComplexWeight.scaledJet χ 2 m (-I*((c:ℂ)+(u:ℂ)*I)) y₂‖) := by ring
    _ ≤ (((M*Real.pi/Real.sqrt Real.pi)*Real.exp (24*|u|))*(1+|u|)*
        (Real.exp (9/16)*Real.exp (-(u/T)^2))*(M^2/Real.pi*Real.exp (24*|u|))/T^2)*
        (C*y₁^(-2:ℝ)*y₂^(-2:ℝ)*(1+|u|)^6) := by gcongr
    _ = _ := by
      rw [show 48*|u|-(u/T)^2=24*|u|+(24*|u|+(-(u/T)^2)) by ring,Real.exp_add,Real.exp_add]
      ring

/-- An integrable common majorant vanishes along both horizontal sides at infinity. -/
theorem exists_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0:ℝ) (3/4), ∀ u : ℝ, ‖rotatedJet χ l m T y₁ y₂ x ((c:ℂ)+(u:ℂ)*I)‖ ≤ g u) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨A,hA,hb⟩ := exists_strip_exponential_bound l m
  have hT0 : 0 < T := by linarith
  let K := A*y₁^(-2:ℝ)*y₂^(-2:ℝ)/T^2
  let g : ℝ → ℝ := fun u => (K*Real.exp (((48+(7:ℝ))*T)^2))*Real.exp (-(1/(2*T^2))*u^2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*T^2))).const_mul _
  have hl : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0 < 1/(2*T^2)) 0
    simp only [Real.rpow_zero,one_mul] at h
    simpa only [mul_zero] using h.const_mul (K*Real.exp (((48+(7:ℝ))*T)^2))
  refine ⟨g,hg,?_,hl.mono_left atTop_le_cocompact,hl.mono_left atBot_le_cocompact⟩
  intro c hc u
  calc
    _ ≤ K*((1+|u|)^7*Real.exp (48*|u|-(u/T)^2)) := hb χ T y₁ y₂ x hT hy₁ hy₂ hx hx' c hc u
    _ ≤ K*(Real.exp (((48+(7:ℝ))*T)^2)*Real.exp (-(1/(2*T^2))*u^2)) :=
      mul_le_mul_of_nonneg_left (WideBesselScalar.height_pow_exp_gaussian_le hT0 7 u) (by dsimp [K]; positivity)
    _ = g u := by dsimp [g]; ring

/-- Actual rectangle Cauchy shifts the coupled integral past the removable point 1/2. -/
theorem verticalIntegral_zero_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) (hx' : x ≤ 1) :
    VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) 0 =
      VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (3/4) := by
  obtain ⟨g,hg,hb,ht,hbot⟩ := exists_strip_majorant χ l m hT hy₁ hy₂ hx hx'
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/4)] using
      CoupledPlusWideHolomorphy.differentiableOn_rotatedJet χ l m hy₁ hy₂ hx
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/4)] using hb

/-- Exact normalization of the original PLUS transform on the shifted line. -/
theorem transform_eq_shifted_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T y₁ y₂ x : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) (hx' : x ≤ 1) :
    transform χ T y₁ y₂ x =
      (2*I)*VerticalContour.verticalIntegral (rotatedJet χ 0 0 T y₁ y₂ x) (3/4) := by
  rw [← verticalIntegral_zero_eq_shift χ 0 0 hT hy₁ hy₂ hx hx',VerticalContour.verticalIntegral,transform]
  simp_rw [Complex.ofReal_zero,rotatedJet_zero]

end DirichletWeylBound.CoupledPlusWideContour
