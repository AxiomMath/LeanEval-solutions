module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianFourth
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.RightLine

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.StripFourth

open Complex MeasureTheory Set

noncomputable local instance {q : ℕ} : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _

/-- Arbitrary Gaussian widths preserve the analytic strip interpolation hypotheses. -/
theorem scaled_gaussian_decay {f : ℂ → ℂ} {A B b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ z : ℂ, -(1/4 : ℝ) ≤ z.re ∧ z.re ≤ 5/4 →
      ‖f z‖ ≤ A * Real.exp (B * |z.im|)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, -(1/4 : ℝ) ≤ z.re ∧ z.re ≤ 5/4 →
      ‖f z * Complex.exp ((b : ℂ)*z^2)‖ ≤ K * Real.exp (-(b/2)*z.im^2) := by
  refine ⟨A * Real.exp (2*b+B^2/(2*b)), by positivity, ?_⟩
  intro z hz
  have hx : z.re^2 ≤ 2 := by nlinarith [hz.1,hz.2]
  have hy : B * |z.im| ≤ (b/2)*z.im^2 + B^2/(2*b) := by
    have hs := sq_nonneg (b * |z.im| - B)
    rw [sub_sq,mul_pow,sq_abs] at hs
    have he : b * (B^2/(2*b)) = B^2/2 := by field_simp
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith
  have hn : ‖Complex.exp ((b : ℂ)*z^2)‖ = Real.exp (b*(z.re^2-z.im^2)) := by
    rw [Complex.norm_exp]; congr 1; simp [pow_two]
  calc
    _ = ‖f z‖ * Real.exp (b*(z.re^2-z.im^2)) := by rw [norm_mul,hn]
    _ ≤ (A*Real.exp (B*|z.im|))*Real.exp (b*(z.re^2-z.im^2)) :=
      mul_le_mul_of_nonneg_right (hbound z hz) (Real.exp_nonneg _)
    _ = A*Real.exp (B*|z.im|+b*(z.re^2-z.im^2)) := by rw [Real.exp_add]; ring
    _ ≤ A*Real.exp ((2*b+B^2/(2*b)) + -(b/2)*z.im^2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
      nlinarith [mul_le_mul_of_nonneg_left hx hb.le]
    _ = _ := by rw [Real.exp_add]; ring

noncomputable def kernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (z : ℂ) : ℂ := χ.LFunction (1/2+z)^2 * Complex.exp (((T^2)⁻¹ : ℝ)*z^2)

theorem differentiable_kernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (T : ℝ) : Differentiable ℂ (kernel χ T) := by
  have hL := χ.differentiable_LFunction hχ
  unfold kernel
  fun_prop

theorem kernel_decay {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℝ, 0 < b ∧ ∀ z : ℂ,
      -(1/4 : ℝ) ≤ z.re ∧ z.re ≤ 5/4 → ‖kernel χ T z‖ ≤ K*Real.exp (-b*z.im^2) := by
  obtain ⟨A,hA,B,hB,hgrowth⟩ := exists_vertical_exponential_growth χ hχ
  obtain ⟨K,hK,hk⟩ := scaled_gaussian_decay (f := fun z => χ.LFunction (1/2+z)^2)
    (A := A^2) (B := 2*B) (b := (T^2)⁻¹) (by positivity) (by positivity) (by
      intro z hz
      have hg := hgrowth (1/2+z) (by simp only [add_re,div_ofNat_re,one_re]; linarith [hz.1])
        (by simp only [add_re,div_ofNat_re,one_re]; linarith [hz.2])
      simp only [add_im,div_ofNat_im,one_im,zero_div,zero_add] at hg
      rw [norm_pow]
      calc
        _ ≤ (A*Real.exp (B*|z.im|))^2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
        _ = _ := by rw [mul_pow,←Real.exp_nat_mul]; congr 2; push_cast; ring)
  exact ⟨K,hK,(T^2)⁻¹/2,by positivity,hk⟩

theorem norm_kernel_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T x y : ℝ) : ‖kernel χ T ((x : ℂ)+I*y)‖^2 =
      ‖χ.LFunction (1/2+(x : ℂ)+I*y)‖^4 * Real.exp (2*(T^2)⁻¹*(x^2-y^2)) := by
  unfold kernel
  rw [norm_mul,mul_pow,norm_pow,←pow_mul,Complex.norm_exp,←Real.exp_nat_mul]
  congr 1
  · simp only [add_assoc]
  · congr 1; simp [pow_two]; ring

/-- Integral three-lines applies to the actual nonprincipal Dirichlet L-function. -/
theorem kernel_mass_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {T : ℝ} (hT : 0 < T) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Integrable (fun y : ℝ => ‖kernel χ T ((x : ℂ)+I*y)‖^2) ∧
    (∫ y : ℝ, ‖kernel χ T ((x : ℂ)+I*y)‖^2) ≤
      (∫ y : ℝ, ‖kernel χ T (I*y)‖^2) + ∫ y : ℝ, ‖kernel χ T (1+I*y)‖^2 :=
  (StripL2.gaussian_strip_l2 (kernel χ T) (differentiable_kernel χ hχ T).differentiableOn
    (kernel_decay χ hχ hT)).2.2 x hx0 hx1

/-- The Gaussian fourth integrand of each individual character is genuinely integrable. -/
theorem integrable_gaussian_fourth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 1 ≤ T) :
    Integrable (fun y : ℝ => Real.exp (-((y/T)^2)) * ‖χ.LFunction (1/2+I*y)‖^4) := by
  obtain ⟨C,hC,hb⟩ := GaussianFourth.exists_gaussian_fourth_bound 1 (by norm_num)
  have hi := (hb q T hT).1
  apply hi.mono' ((Real.continuous_exp.comp (((continuous_id.div_const T).pow 2).neg)).mul
    ((Submission.AnalyticBasics.continuous_critical_norm χ).pow 4)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  change ‖Real.exp (-((y/T)^2)) * ‖χ.LFunction (1/2+I*y)‖^4‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact Finset.single_le_sum (f := fun ψ : DirichletCharacter ℂ q => ‖ψ.LFunction (1/2+I*y)‖^4) (fun _ _ => by positivity) (Finset.mem_univ χ)

theorem kernel_mass_zero_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    (∫ y : ℝ, ‖kernel χ T (I*y)‖^2) ≤
      ∫ y : ℝ, Real.exp (-((y/T)^2)) * ‖χ.LFunction (1/2+I*y)‖^4 := by
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hi := (kernel_mass_le χ hχ hT0 (x := 0) le_rfl zero_le_one).1
  simp only [ofReal_zero,zero_add] at hi
  apply integral_mono hi (integrable_gaussian_fourth χ hT)
  intro y
  dsimp only
  have h := norm_kernel_sq χ T 0 y
  simp only [ofReal_zero,zero_add,add_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_sub] at h
  rw [h,mul_comm]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have he : 2*(T^2)⁻¹*(-y^2) = -2*(y/T)^2 := by field_simp
  rw [he]
  nlinarith [sq_nonneg (y/T)]

/-- Uniform right-line contribution; the constant is independent of the character and modulus. -/
theorem kernel_mass_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    (∫ y : ℝ, ‖kernel χ T (1+I*y)‖^2) ≤
      (Real.exp 2 * (rightLineMajorant (3/2))^4 * ∫ u : ℝ, Real.exp (-(u^2))) * T := by
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  let B := rightLineMajorant (3/2)
  have hB : 0 ≤ B := rightLineMajorant_nonneg _
  have hg : Integrable (fun y : ℝ => Real.exp (-((y/T)^2))) := by
    have h := (integrable_comp_mul_left_iff (fun u : ℝ => Real.exp (-(u^2))) (inv_ne_zero hT0.ne')).mpr (by simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
    simpa only [one_mul,div_eq_mul_inv,mul_comm] using h
  have he : (∫ y : ℝ, Real.exp (-((y/T)^2))) = T * ∫ u : ℝ, Real.exp (-(u^2)) := by
    have h := Measure.integral_comp_mul_left (fun u : ℝ => Real.exp (-(u^2))) T⁻¹
    simpa only [inv_inv,abs_of_pos hT0,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  have hi := (kernel_mass_le χ hχ hT0 (x := 1) zero_le_one le_rfl).1
  simp only [ofReal_one] at hi
  calc
    _ ≤ ∫ y : ℝ, (Real.exp 2 * B^4) * Real.exp (-((y/T)^2)) := by
      apply integral_mono hi (hg.const_mul _)
      intro y
      dsimp only
      have hn := norm_kernel_sq χ T 1 y
      norm_num only [Complex.ofReal_one] at hn
      rw [hn]
      have hL : ‖χ.LFunction (3/2+I*y)‖ ≤ B :=
        norm_LFunction_le_rightLineMajorant (by norm_num : (1 : ℝ) < 3/2) χ (by norm_num)
      have hexp : 2*(T^2)⁻¹*(1-y^2) ≤ 2 - (y/T)^2 := by
        have heq : 2*(T^2)⁻¹*(1-y^2) = 2/(T^2)-2*(y/T)^2 := by field_simp
        rw [heq]
        have ht2 : 1 ≤ T^2 := by nlinarith
        have hh : 2/(T^2) ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hT0)).mpr (by nlinarith)
        nlinarith [sq_nonneg (y/T)]
      calc
        _ ≤ B^4 * Real.exp (2 - (y/T)^2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL 4) (Real.exp_le_exp.mpr hexp)
            (Real.exp_nonneg _) (by positivity)
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ = _ := by rw [integral_const_mul,he]; ring

/-- On the finite interval the Gaussian loses only the absolute factor exp(2). -/
theorem interval_fourth_le_kernel_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {T x : ℝ} (hT : 1 ≤ T) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ y in -T..T, ‖χ.LFunction (1/2+(x : ℂ)+I*y)‖^4) ≤
      Real.exp 2 * ∫ y : ℝ, ‖kernel χ T ((x : ℂ)+I*y)‖^2 := by
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hc : Continuous (fun y : ℝ => ‖χ.LFunction (1/2+(x : ℂ)+I*y)‖^4) := by
    have hL := (χ.differentiable_LFunction hχ).continuous
    fun_prop
  have hk : Continuous (fun y : ℝ => ‖kernel χ T ((x : ℂ)+I*y)‖^2) := by
    have hd := (differentiable_kernel χ hχ T).continuous
    fun_prop
  have hi := (kernel_mass_le χ hχ hT0 hx0 hx1).1
  calc
    _ ≤ ∫ y in -T..T, Real.exp 2 * ‖kernel χ T ((x : ℂ)+I*y)‖^2 := by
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
        _ = ‖χ.LFunction (1/2+(x : ℂ)+I*y)‖^4 * 1 := (mul_one _).symm
        _ ≤ ‖χ.LFunction (1/2+(x : ℂ)+I*y)‖^4 * Real.exp (2+2*(T^2)⁻¹*(x^2-y^2)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hexp) (by positivity)
        _ = _ := by rw [Real.exp_add]; ring
    _ = Real.exp 2 * ∫ y in -T..T, ‖kernel χ T ((x : ℂ)+I*y)‖^2 :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall (fun y => sq_nonneg _))

/-- Actual right-shift fourth moments, uniform over the entire closed strip, excluding only
    the principal character whose pole lies inside this strip. -/
theorem exists_nonprincipal_strip_fourth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 3/2 →
      (∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1},
        ∫ y in -T..T, ‖χ.val.LFunction ((σ : ℂ)+I*y)‖^4) ≤
          C * ((q : ℝ)*T)^(1+ε) := by
  classical
  obtain ⟨C,hC,hbound⟩ := GaussianFourth.exists_gaussian_fourth_bound ε hε
  let D := Real.exp 2 * (rightLineMajorant (3/2))^4 * ∫ u : ℝ, Real.exp (-(u^2))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Real.exp 2 * (C+D), mul_pos (Real.exp_pos _) (by positivity), ?_⟩
  intro q _ T hT σ hσ0 hσ1
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hx0 : 0 ≤ σ-1/2 := by linarith
  have hx1 : σ-1/2 ≤ 1 := by linarith
  let g : DirichletCharacter ℂ q → ℝ := fun χ =>
    ∫ y : ℝ, Real.exp (-((y/T)^2)) * ‖χ.LFunction (1/2+I*y)‖^4
  have hg0 (χ : DirichletCharacter ℂ q) : 0 ≤ g χ := integral_nonneg fun y => by positivity
  have hs : (∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}, g χ.val) ≤
      ∑ χ : DirichletCharacter ℂ q, g χ := by
    exact Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun χ _ _ => hg0 χ)
  have hsum : (∑ χ : DirichletCharacter ℂ q, g χ) ≤ C*((q : ℝ)*T)^(1+ε) := by
    have he : (∑ χ : DirichletCharacter ℂ q, g χ) =
        ∫ y : ℝ, Real.exp (-((y/T)^2)) * ∑ χ : DirichletCharacter ℂ q, ‖χ.LFunction (1/2+I*y)‖^4 := by
      dsimp [g]
      rw [← integral_finsetSum _ (fun χ _ => integrable_gaussian_fourth χ hT)]
      congr 1; ext y; rw [Finset.mul_sum]
    rw [he]
    exact (hbound q T hT).2
  have hcard : (Fintype.card {χ : DirichletCharacter ℂ q // χ ≠ 1} : ℝ) ≤ q := by
    exact_mod_cast (Fintype.card_subtype_le (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).trans
      (FourthMomentLift.card_characters_le q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hQT : 1 ≤ (q : ℝ)*T := hq1.trans (le_mul_of_one_le_right (by positivity) hT)
  have hpow : (q : ℝ)*T ≤ ((q : ℝ)*T)^(1+ε) := by
    calc
      _ = ((q : ℝ)*T)^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQT (by linarith)
  calc
    _ ≤ ∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}, Real.exp 2 * (g χ.val + D*T) := by
      apply Finset.sum_le_sum
      intro χ _
      have he : (1/2 : ℂ) + ((σ-1/2 : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
      have hh := interval_fourth_le_kernel_mass χ.val χ.property hT hx0 hx1
      rw [he] at hh
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact (kernel_mass_le χ.val χ.property hT0 hx0 hx1).2.trans
        (add_le_add (kernel_mass_zero_le χ.val χ.property hT) (kernel_mass_one_le χ.val χ.property hT))
    _ = Real.exp 2 * ((∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}, g χ.val) +
        (Fintype.card {χ : DirichletCharacter ℂ q // χ ≠ 1} : ℝ)*(D*T)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ Real.exp 2 * (C*((q : ℝ)*T)^(1+ε) + D*((q : ℝ)*T)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply add_le_add (hs.trans hsum)
      calc
        _ ≤ (q : ℝ)*(D*T) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hD hT0.le)
        _ = _ := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hpow hD
      calc
        _ ≤ Real.exp 2 * (C*((q : ℝ)*T)^(1+ε) + D*((q : ℝ)*T)^(1+ε)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (Real.exp_nonneg _)
        _ = _ := by ring

/-- The same fourth-moment strength holds uniformly in the whole closed right half-plane. -/
theorem exists_nonprincipal_halfplane_fourth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ σ : ℝ, 1/2 ≤ σ →
      (∑ χ : {χ : DirichletCharacter ℂ q // χ ≠ 1},
        ∫ y in -T..T, ‖χ.val.LFunction ((σ : ℂ)+I*y)‖^4) ≤
          C * ((q : ℝ)*T)^(1+ε) := by
  classical
  obtain ⟨C,hC,hbound⟩ := exists_nonprincipal_strip_fourth ε hε
  let B := rightLineMajorant (3/2)
  have hB : 0 ≤ B := rightLineMajorant_nonneg _
  refine ⟨C+2*B^4, by positivity, ?_⟩
  intro q _ T hT σ hσ
  have hp0 : 0 ≤ ((q : ℝ)*T)^(1+ε) := Real.rpow_nonneg (by positivity) _
  by_cases hσ1 : σ ≤ 3/2
  · exact (hbound q T hT σ hσ hσ1).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp0)
  have hsingle (χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}) :
      (∫ y in -T..T, ‖χ.val.LFunction ((σ : ℂ)+I*y)‖^4) ≤ 2*T*B^4 := by
    have hc : Continuous (fun y : ℝ => ‖χ.val.LFunction ((σ : ℂ)+I*y)‖^4) := by
      have hL := (χ.val.differentiable_LFunction χ.property).continuous
      fun_prop
    calc
      _ ≤ ∫ y in -T..T, B^4 := by
        apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _) intervalIntegrable_const
        intro y _
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact norm_LFunction_le_rightLineMajorant (by norm_num : (1 : ℝ) < 3/2) χ.val (by simpa using le_of_not_ge hσ1)
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  have hcard : (Fintype.card {χ : DirichletCharacter ℂ q // χ ≠ 1} : ℝ) ≤ q := by
    exact_mod_cast (Fintype.card_subtype_le (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).trans (FourthMomentLift.card_characters_le q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hp : (q : ℝ)*T ≤ ((q : ℝ)*T)^(1+ε) := by
    conv_lhs => rw [←Real.rpow_one ((q : ℝ)*T)]
    exact Real.rpow_le_rpow_of_exponent_le (hq1.trans (le_mul_of_one_le_right (by positivity) hT)) (by linarith)
  calc
    _ ≤ ∑ _χ : {χ : DirichletCharacter ℂ q // χ ≠ 1}, 2*T*B^4 := Finset.sum_le_sum fun χ _ => hsingle χ
    _ = (Fintype.card {χ : DirichletCharacter ℂ q // χ ≠ 1} : ℝ)*(2*T*B^4) := by simp
    _ ≤ (q : ℝ)*(2*T*B^4) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2*B^4)*((q : ℝ)*T) := by ring
    _ ≤ (2*B^4)*((q : ℝ)*T)^(1+ε) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp0

end DirichletWeylBound.StripFourth
