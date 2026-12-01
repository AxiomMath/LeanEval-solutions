module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WideBesselScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WidePlusBessel
open Complex Set LowPlusBessel WideBesselScalar

/-- Crude uniform J-order control on the whole enlarged contour strip. -/
theorem norm_J_strip_le {M : ℝ} (hM : 1 ≤ M)
    (hΓ : ∀ a u : ℝ, a ∈ Icc (1/2:ℝ) (5/2) →
      ‖Gamma ((a:ℂ)+I*(u:ℂ))‖⁻¹ ≤ M*Real.exp (12*|u|))
    {x c : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hc : c ∈ Icc 0 (3/4)) (u : ℝ) :
    ‖BesselJ.J (2*((c:ℂ)+(u:ℂ)*I)) x‖ ≤
      (M*Real.pi/Real.sqrt Real.pi)*Real.exp (24*|u|) := by
  have hΓ' := hΓ (2*c+1/2) (2*u) (by constructor <;> linarith [hc.1,hc.2])
  have he : 2*((c:ℂ)+(u:ℂ)*I)+1/2 = ((2*c+1/2:ℝ):ℂ)+I*((2*u:ℝ):ℂ) := by push_cast; ring
  have hi := norm_poissonIntegral_le_pi (ν := 2*((c:ℂ)+(u:ℂ)*I)) (by simp; linarith [hc.1]) x
  have hp : (x/2)^(2*c) ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by linarith [hc.1])
  rw [BesselJ.J,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),he]
  have hre : (2*((c:ℂ)+(u:ℂ)*I)).re = 2*c := by simp
  rw [hre]
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hΓ'
  rw [show 12*(2*|u|)=24*|u| by ring] at hΓ'
  calc
    _ = ((x/2)^(2*c)*‖Gamma (((2*c+1/2:ℝ):ℂ)+I*((2*u:ℝ):ℂ))‖⁻¹/Real.sqrt Real.pi)*
        ‖BesselJ.poissonIntegral (2*((c:ℂ)+(u:ℂ)*I)) x‖ := by ring
    _ ≤ (1*(M*Real.exp (24*|u|))/Real.sqrt Real.pi)*Real.pi := by gcongr
    _ = _ := by ring

/-- The spectral linear factor is absorbed into the recurrence denominator on the shifted line. -/
theorem norm_three_quarters_le_double (u : ℝ) :
    ‖(3/4:ℂ)+(u:ℂ)*I‖ ≤ 2*‖(1/2:ℂ)+I*((2*u:ℝ):ℂ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply]
  norm_num
  nlinarith [sq_nonneg u]

/-- Genuine J-order decay of exponent 3/2 after the fixed contour shift. -/
theorem exists_J_line_bound : ∃ C : ℝ, 0 < C ∧ ∀ (u x : ℝ), 0 < x →
    ‖BesselJ.J (2*((3/4:ℂ)+(u:ℂ)*I)) x‖ * ‖(3/4:ℂ)+(u:ℂ)*I‖ ≤
      C*x^(3/2:ℝ)*Real.sqrt (Real.cosh (Real.pi*(2*u))) := by
  obtain ⟨C,hC,hΓ⟩ := exists_inverse_Gamma_two_bound
  refine ⟨2*C*Real.pi/Real.sqrt Real.pi,by positivity,?_⟩
  intro u x hx
  have hi := norm_poissonIntegral_le_pi (ν := 2*((3/4:ℂ)+(u:ℂ)*I)) (by norm_num) x
  have hn : 0 < ‖(1/2:ℂ)+I*((2*u:ℝ):ℂ)‖ := norm_pos_iff.mpr (half_add_imaginary_ne_zero (2*u))
  have he : 2*((3/4:ℂ)+(u:ℂ)*I)+1/2 = (2:ℂ)+I*((2*u:ℝ):ℂ) := by push_cast; ring
  rw [BesselJ.J,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),he]
  have hre : (2*((3/4:ℂ)+(u:ℂ)*I)).re = (3/2:ℝ) := by norm_num
  rw [hre]
  calc
    _ = (((x/2)^(3/2:ℝ)*‖Gamma ((2:ℂ)+I*((2*u:ℝ):ℂ))‖⁻¹/Real.sqrt Real.pi)*
        ‖BesselJ.poissonIntegral (2*((3/4:ℂ)+(u:ℂ)*I)) x‖)*‖(3/4:ℂ)+(u:ℂ)*I‖ := by ring
    _ ≤ ((x^(3/2:ℝ)*(C*Real.sqrt (Real.cosh (Real.pi*(2*u)))/‖(1/2:ℂ)+I*((2*u:ℝ):ℂ)‖)/
        Real.sqrt Real.pi)*Real.pi)*(2*‖(1/2:ℂ)+I*((2*u:ℝ):ℂ)‖) := by
      gcongr
      · exact div_le_self hx.le (by norm_num : (1:ℝ)≤2)
      · exact hΓ (2*u)
      · exact norm_three_quarters_le_double u
    _ = _ := by
      field_simp
      ring_nf
      simpa only [mul_comm u 2] using mul_inv_cancel₀ hn.ne'

/-- The actual regularized low-test J kernel decays like x^(3/2) with only Gaussian spectral growth. -/
theorem exists_kernel_line_bound : ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x → ∀ u : ℝ,
    ‖rotatedKernel T x ((3/4:ℂ)+(u:ℂ)*I)‖ ≤
      (C*x^(3/2:ℝ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^2) := by
  obtain ⟨C,hC,hJ⟩ := exists_J_line_bound
  have hcos : 0 < |Real.cos (Real.pi*(3/4))| := abs_pos.mpr (ne_of_lt cos_three_quarters_neg)
  refine ⟨C*(2/|Real.cos (Real.pi*(3/4))|)*Real.exp (9/16),by positivity,?_⟩
  intro T x hT hx u
  have hq := norm_canceledRatio_three_quarters_mul_sqrt_le u
  have he := norm_rotated_gaussian_wide_le hT (c := 3/4) (by norm_num) u
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat] at he
  rw [rotatedKernel,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,norm_I,
    one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = (‖BesselJ.J (2*((3/4:ℂ)+(u:ℂ)*I)) x‖*‖(3/4:ℂ)+(u:ℂ)*I‖*
        ‖canceledRatio ((3/4:ℂ)+(u:ℂ)*I)‖)*‖Complex.exp ((((3/4:ℂ)+(u:ℂ)*I)/(T:ℂ))^2)‖/T^2 := by ring
    _ ≤ (C*x^(3/2:ℝ)*(‖canceledRatio ((3/4:ℂ)+(u:ℂ)*I)‖*Real.sqrt (Real.cosh (Real.pi*(2*u)))))*
        (Real.exp (9/16)*Real.exp (-(u/T)^2))/T^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg T)
      apply mul_le_mul _ he (norm_nonneg _) (by positivity)
      calc
        _ ≤ (C*x^(3/2:ℝ)*Real.sqrt (Real.cosh (Real.pi*(2*u))))*‖canceledRatio ((3/4:ℂ)+(u:ℂ)*I)‖ :=
          mul_le_mul_of_nonneg_right (hJ u x hx) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ (C*x^(3/2:ℝ)*((2/|Real.cos (Real.pi*(3/4))|)*(1+|u|)^2))*
        (Real.exp (9/16)*Real.exp (-(u/T)^2))/T^2 := by gcongr
    _ = _ := by ring

end DirichletWeylBound.WidePlusBessel
