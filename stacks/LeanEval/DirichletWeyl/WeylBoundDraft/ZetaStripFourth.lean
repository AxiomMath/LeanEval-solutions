module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaStripKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZetaStripFourth
open Complex Real MeasureTheory Set ZetaStripKernel

/-- The actual q=1 fourth moment supplies the Gaussian central zeta moment. -/
theorem exists_gaussian_central_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun y : ℝ => Real.exp (-((y/T)^2))*‖riemannZeta (1/2+I*y)‖^4) ∧
      (∫ y : ℝ, Real.exp (-((y/T)^2))*‖riemannZeta (1/2+I*y)‖^4) ≤ C*T^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := GaussianFourth.exists_gaussian_fourth_bound ε hε
  refine ⟨C,hC,?_⟩
  intro T hT
  simpa only [Fintype.sum_unique,DirichletCharacter.LFunction_modOne_eq,Nat.cast_one,one_mul] using hb 1 T hT

lemma kernel_mass_zero_le {T : ℝ} (hT : 1 ≤ T) :
    (∫ y : ℝ, ‖kernel T (I*y)‖^2) ≤
      81*∫ y : ℝ, Real.exp (-((y/T)^2))*‖riemannZeta (1/2+I*y)‖^4 := by
  obtain ⟨C,hC,hb⟩ := exists_gaussian_central_bound 1 (by norm_num)
  have hi := (kernel_mass_le (by linarith : 0 < T) (x := 0) le_rfl zero_le_one).1
  simp only [ofReal_zero,zero_add] at hi
  rw [← integral_const_mul]
  apply integral_mono hi ((hb T hT).1.const_mul 81)
  intro y
  dsimp only
  have hn := norm_kernel_sq T 0 y
  simp only [ofReal_zero,zero_add,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub] at hn
  rw [hn]
  have hf : ‖boundedZeta (1/2+I*y)‖ ≤ 3*‖riemannZeta (1/2+I*y)‖ :=
    norm_boundedZeta_le (by norm_num) (by intro h; have hr := congrArg Complex.re h; norm_num at hr)
  have he : 2*(T^2)⁻¹*(-y^2) ≤ -((y/T)^2) := by
    have heq : 2*(T^2)⁻¹*(-y^2) = -2*(y/T)^2 := by field_simp
    rw [heq]
    nlinarith [sq_nonneg (y/T)]
  calc
    _ ≤ (3*‖riemannZeta (1/2+I*y)‖)^4*Real.exp (-((y/T)^2)) := by gcongr
    _ = _ := by ring

lemma kernel_mass_one_le {T : ℝ} (hT : 1 ≤ T) :
    (∫ y : ℝ, ‖kernel T (1+I*y)‖^2) ≤
      (Real.exp 2*(3*rightLineMajorant (3/2))^4*∫ u : ℝ, Real.exp (-(u^2)))*T := by
  have hT0 : 0 < T := by linarith
  let B := 3*rightLineMajorant (3/2)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (rightLineMajorant_nonneg _)
  have hg : Integrable (fun y : ℝ => Real.exp (-((y/T)^2))) := by
    have h := (integrable_comp_mul_left_iff (fun u : ℝ => Real.exp (-(u^2))) (inv_ne_zero hT0.ne')).mpr
      (by simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1))
    simpa only [one_mul,div_eq_mul_inv,mul_comm] using h
  have he : (∫ y : ℝ, Real.exp (-((y/T)^2))) = T*∫ u : ℝ, Real.exp (-(u^2)) := by
    have h := Measure.integral_comp_mul_left (fun u : ℝ => Real.exp (-(u^2))) T⁻¹
    simpa only [inv_inv,abs_of_pos hT0,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  have hi := (kernel_mass_le hT0 (x := 1) zero_le_one le_rfl).1
  simp only [ofReal_one] at hi
  calc
    _ ≤ ∫ y : ℝ, (Real.exp 2*B^4)*Real.exp (-((y/T)^2)) := by
      apply integral_mono hi (hg.const_mul _)
      intro y
      dsimp only
      have hn := norm_kernel_sq T 1 y
      norm_num only [Complex.ofReal_one] at hn
      rw [hn]
      have hL : ‖riemannZeta (3/2+I*y)‖ ≤ rightLineMajorant (3/2) := by
        simpa only [DirichletCharacter.LFunction_modOne_eq] using
          norm_LFunction_le_rightLineMajorant (by norm_num : (1:ℝ)<3/2) (1 : DirichletCharacter ℂ 1)
            (s := 3/2+I*y) (by norm_num)
      have hf : ‖boundedZeta (3/2+I*y)‖ ≤ B := by
        have h := norm_boundedZeta_le (s := 3/2+I*y) (by norm_num)
          (by intro h; have hr := congrArg Complex.re h; norm_num at hr)
        exact h.trans (mul_le_mul_of_nonneg_left hL (by norm_num))
      have hexp : 2*(T^2)⁻¹*(1-y^2) ≤ 2-(y/T)^2 := by
        have heq : 2*(T^2)⁻¹*(1-y^2) = 2/(T^2)-2*(y/T)^2 := by field_simp
        rw [heq]
        have ht2 : 1 ≤ T^2 := one_le_pow₀ hT
        have hh : 2/(T^2) ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hT0)).mpr (by nlinarith)
        nlinarith [sq_nonneg (y/T)]
      calc
        _ ≤ B^4*Real.exp (2-(y/T)^2) := by
          apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf 4)
            (Real.exp_le_exp.mpr (by simpa using hexp)) (Real.exp_nonneg _) (by positivity)
        _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring
    _ = _ := by rw [integral_const_mul,he]; ring

lemma interval_fourth_le_kernel_mass {T x : ℝ} (hT : 1 ≤ T) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ y in -T..T, ‖boundedZeta (1/2+(x : ℂ)+I*y)‖^4) ≤
      Real.exp 2*∫ y : ℝ, ‖kernel T ((x : ℂ)+I*y)‖^2 := by
  have hT0 : 0 < T := by linarith
  have heq : (1/2:ℂ)+(x:ℂ)=((1/2+x:ℝ):ℂ) := by push_cast; ring
  have hc : Continuous (fun y : ℝ => ‖boundedZeta (1/2+(x : ℂ)+I*y)‖^4) := by
    rw [heq]
    exact (continuous_boundedZeta_line _ (by linarith)).norm.pow 4
  have hk : Continuous (fun y : ℝ => ‖kernel T ((x : ℂ)+I*y)‖^2) :=
    (StripL2.continuous_vertical (differentiableOn_kernel T).continuousOn (z := (x:ℂ))
      (by constructor <;> simp only [Complex.ofReal_re] <;> linarith)).norm.pow 2
  have hi := (kernel_mass_le hT0 hx0 hx1).1
  calc
    _ ≤ ∫ y in -T..T, Real.exp 2*‖kernel T ((x : ℂ)+I*y)‖^2 := by
      apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
        ((hk.const_mul _).intervalIntegrable _ _)
      intro y hy
      rw [norm_kernel_sq]
      have hysq : y^2 ≤ T^2 := by nlinarith [hy.1,hy.2]
      have htinv : (T^2)⁻¹*T^2 = 1 := inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hT0))
      have hexp : 0 ≤ 2+2*(T^2)⁻¹*(x^2-y^2) := by
        have hh := mul_le_mul_of_nonneg_left hysq (inv_nonneg.mpr (sq_nonneg T))
        have hp := mul_nonneg (inv_nonneg.mpr (sq_nonneg T)) (sq_nonneg x)
        nlinarith
      calc
        _ = ‖boundedZeta (1/2+(x : ℂ)+I*y)‖^4*1 := (mul_one _).symm
        _ ≤ ‖boundedZeta (1/2+(x : ℂ)+I*y)‖^4*Real.exp (2+2*(T^2)⁻¹*(x^2-y^2)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hexp) (by positivity)
        _ = _ := by rw [Real.exp_add]; ring
    _ = Real.exp 2*∫ y in -T..T, ‖kernel T ((x : ℂ)+I*y)‖^2 := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall (fun y => sq_nonneg _))

/-- Uniform fourth moments of the bounded-ratio regularization on the full closed strip. -/
theorem exists_bounded_fourth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 3/2 →
      (∫ y in -T..T, ‖boundedZeta ((σ : ℂ)+I*y)‖^4) ≤ C*T^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := exists_gaussian_central_bound ε hε
  let D := Real.exp 2*(3*rightLineMajorant (3/2))^4*∫ u : ℝ, Real.exp (-(u^2))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Real.exp 2*(81*C+D),by positivity,?_⟩
  intro T hT σ hσ0 hσ1
  have hx0 : 0 ≤ σ-1/2 := by linarith
  have hx1 : σ-1/2 ≤ 1 := by linarith
  have h := interval_fourth_le_kernel_mass hT hx0 hx1
  have he : (1/2:ℂ)+((σ-1/2:ℝ):ℂ)=(σ:ℂ) := by push_cast; ring
  rw [he] at h
  have hpow : T ≤ T^(1+ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT (by linarith : (1:ℝ)≤1+ε)
  calc
    _ ≤ Real.exp 2*((∫ y : ℝ, ‖kernel T (I*y)‖^2)+∫ y : ℝ, ‖kernel T (1+I*y)‖^2) :=
      h.trans (mul_le_mul_of_nonneg_left (kernel_mass_le (by linarith) hx0 hx1).2 (Real.exp_nonneg _))
    _ ≤ Real.exp 2*(81*(C*T^(1+ε))+D*T) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact add_le_add ((kernel_mass_zero_le hT).trans (mul_le_mul_of_nonneg_left (hb T hT).2 (by norm_num)))
        (kernel_mass_one_le hT)
    _ ≤ Real.exp 2*(81*(C*T^(1+ε))+D*T^(1+ε)) := by gcongr
    _ = _ := by ring

lemma continuous_zeta_line (σ : ℝ) (hσ : σ ≠ 1) :
    Continuous (fun t : ℝ => riemannZeta ((σ:ℂ)+I*t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
  intro h
  have hr := congrArg Complex.re h
  simp at hr
  exact hσ hr

/-- Genuine zeta fourth moment on a fixed left-of-one line; the pole-distance dependence is explicit. -/
theorem exists_zeta_fourth (c ε : ℝ) (hc : 0 < c) (hc2 : c ≤ 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∫ y in -T..T, ‖riemannZeta ((1-c:ℝ)+I*y)‖^4) ≤ C*T^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := exists_bounded_fourth ε hε
  refine ⟨(1+2/c)^4*C,by positivity,?_⟩
  intro T hT
  have hf := (continuous_zeta_line (1-c) (by linarith)).norm.pow 4
  have hg := (continuous_boundedZeta_line (1-c) (by linarith)).norm.pow 4
  calc
    _ ≤ ∫ y in -T..T, (1+2/c)^4*‖boundedZeta ((1-c:ℝ)+I*y)‖^4 := by
      apply intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _) ((hg.const_mul _).intervalIntegrable _ _)
      intro y _
      dsimp only [Pi.pow_apply]
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_zeta_le_bounded c y hc (by linarith)) 4
    _ = (1+2/c)^4*∫ y in -T..T, ‖boundedZeta ((1-c:ℝ)+I*y)‖^4 := intervalIntegral.integral_const_mul _ _
    _ ≤ (1+2/c)^4*(C*T^(1+ε)) := mul_le_mul_of_nonneg_left (hb T hT (1-c) (by linarith) (by linarith)) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.ZetaStripFourth
