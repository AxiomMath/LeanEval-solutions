module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusWideContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoupledPlusWideBound
open Complex Set MeasureTheory Filter CoupledPlusInterior
open scoped Topology

/-- The shifted genuine coupled jet is dominated by the eighth Gaussian moment. -/
theorem exists_rotatedJet_line_bound (l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      Integrable (fun u : ℝ => rotatedJet χ l m T y₁ y₂ x ((3/4:ℂ)+(u:ℂ)*I)) ∧
      ‖VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (3/4)‖ ≤
        C*T^7*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨K,hK,hk⟩ := WidePlusBessel.exists_kernel_line_bound
  obtain ⟨C,hC,hW⟩ := CoupledPlusWideHolomorphy.exists_weight_pair_bound l m
  obtain ⟨M,hM,hm⟩ := PlusCoshAmplitude.exists_gaussianHeight_moment 8
  refine ⟨K*C*M,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0 < T := by linarith
  obtain ⟨hi,hm⟩ := hm T hT
  let A := K*C*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ)/T^2
  have hb (u : ℝ) : ‖rotatedJet χ l m T y₁ y₂ x ((3/4:ℂ)+(u:ℂ)*I)‖ ≤
      A*PlusCoshAmplitude.gaussianHeight T 8 u := by
    have hP := hW χ (3/4) u y₁ y₂ (by norm_num) hy₁ hy₂
    norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat] at hP
    rw [rotatedJet,norm_mul,norm_mul]
    calc
      _ = ‖LowPlusBessel.rotatedKernel T x ((3/4:ℂ)+(u:ℂ)*I)‖*
          (‖GL2ComplexWeight.scaledJet χ 1 l (-I*((3/4:ℂ)+(u:ℂ)*I)) y₁‖*
            ‖GL2ComplexWeight.scaledJet χ 2 m (-I*((3/4:ℂ)+(u:ℂ)*I)) y₂‖) := by ring
      _ ≤ ((K*x^(3/2:ℝ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^2))*
          (C*y₁^(-2:ℝ)*y₂^(-2:ℝ)*(1+|u|)^6) :=
        mul_le_mul (hk T x hT hx u) hP (by positivity) (by positivity)
      _ = _ := by dsimp [A,PlusCoshAmplitude.gaussianHeight]; ring
  have hc : Continuous (fun u : ℝ => rotatedJet χ l m T y₁ y₂ x ((3/4:ℂ)+(u:ℂ)*I)) := by
    apply (CoupledPlusWideHolomorphy.differentiableOn_rotatedJet χ l m hy₁ hy₂ hx).continuousOn.comp_continuous (by fun_prop)
    intro u
    norm_num
  have hint := (hi.const_mul A).mono' hc.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hint,?_⟩
  rw [VerticalContour.verticalIntegral]
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat]
  calc
    _ ≤ ∫ u : ℝ, A*PlusCoshAmplitude.gaussianHeight T 8 u :=
      norm_integral_le_of_norm_le (hi.const_mul A) (Eventually.of_forall hb)
    _ = A*(∫ u : ℝ, PlusCoshAmplitude.gaussianHeight T 8 u) := integral_const_mul _ _
    _ ≤ A*(M*T^(8+1)) := mul_le_mul_of_nonneg_left hm (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; field_simp

/-- Both actual GL2 factors and the original low test obey the x^(3/2) small-argument bound. -/
theorem exists_transform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x → x ≤ 1 →
      ‖transform χ T y₁ y₂ x‖ ≤ C*T^7*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_rotatedJet_line_bound 0 0
  refine ⟨2*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx hx'
  rw [CoupledPlusWideContour.transform_eq_shifted_line χ hT hy₁ hy₂ hx hx',norm_mul]
  have hn : ‖(2:ℂ)*I‖ = 2 := by simp
  rw [hn]
  calc
    _ ≤ 2*(C*T^7*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).2 (by norm_num)
    _ = _ := by ring

/-- The same actual shift retains every normalized ordinary mixed y-jet. -/
theorem normalized_realJet_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) (hx' : x ≤ 1) :
    (y₁:ℂ)^l*(y₂:ℂ)^m*realJet χ l m T y₁ y₂ x =
      (2*I)*VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (3/4) := by
  rw [← CoupledPlusWideContour.verticalIntegral_zero_eq_shift χ l m hT hy₁ hy₂ hx hx',VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero,rotatedJet_real χ l m T x hy₁ hy₂]
  rw [integral_const_mul,realJet]
  ring

/-- Uniform small-argument control of every actual normalized mixed y derivative. -/
theorem exists_mixed_derivative_bound (l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x → x ≤ 1 →
      y₁^l*y₂^m*‖iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ => transform χ T y₁ y₂ x) y₁) y₂‖ ≤
        C*T^7*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_rotatedJet_line_bound l m
  refine ⟨2*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx hx'
  rw [iteratedDeriv_transform_mixed χ l m hT hx hy₁ hy₂]
  have he := congrArg norm (normalized_realJet_eq_shift χ l m hT hy₁ hy₂ hx hx')
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁,abs_of_pos hy₂,norm_ofNat,norm_I,mul_one] at he
  rw [he]
  calc
    _ ≤ 2*(C*T^7*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).2 (by norm_num)
    _ = _ := by ring

end DirichletWeylBound.CoupledPlusWideBound
