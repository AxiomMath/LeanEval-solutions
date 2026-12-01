module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalLineReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickeDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualFrickeDensity
open Complex MeasureTheory EisensteinCriticalDomain FrickeEisensteinCoefficient
variable {q : ℕ} [NeZero q]

/-- The literal cusp-zero first-Fourier density in the established normalization. -/
def actualDensity (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  ‖prefactor χ (criticalPoint t)‖^2/Real.cosh (Real.pi*t)

lemma nonneg (χ : DirichletCharacter ℂ q) (t : ℝ) : 0≤actualDensity χ t := by
  unfold actualDensity
  positivity

/-- An a.e.-equal continuous density removes only the principal reciprocal-L pole. -/
def regularDensity (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ := by
  classical
  exact if χ^2=1 then (4/(q:ℝ))*‖PrincipalLineReciprocal.value q t‖^2 else actualDensity χ t

lemma regular_nonneg (χ : DirichletCharacter ℂ q) (t : ℝ) : 0≤regularDensity χ t := by
  unfold regularDensity
  split_ifs
  · positivity
  · exact nonneg χ t

lemma regular_eq (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : t≠0) :
    regularDensity χ t=actualDensity χ t := by
  by_cases hχ : χ^2=1
  · rw [regularDensity,ite_eq_left hχ,PrincipalLineReciprocal.value_eq q ht,
      actualDensity,FrickePrefactorDensity.normalized_norm_sq]
    have hi : (χ⁻¹)^2=1 := by simp [inv_pow,hχ]
    rw [hi,norm_inv]
    ring
  · simp [regularDensity,hχ]

lemma continuous_regular (χ : DirichletCharacter ℂ q) : Continuous (regularDensity χ) := by
  by_cases hχ : χ^2=1
  · have he : regularDensity χ = fun t => (4/(q:ℝ))*‖PrincipalLineReciprocal.value q t‖^2 := by
      funext t
      simp only [regularDensity,ite_eq_left hχ]
    rw [he]
    exact continuous_const.mul ((PrincipalLineReciprocal.continuous_value q).norm.pow 2)
  · have hi : (χ⁻¹)^2≠1 := by simpa only [inv_pow,inv_ne_one] using hχ
    have hp : Continuous (fun t : ℝ => (1+2*I*(t:ℂ))) := by fun_prop
    have hL := (DirichletCharacter.differentiable_LFunction hi).continuous.comp hp
    have hn (t : ℝ) : ((χ⁻¹)^2).LFunction (1+2*I*(t:ℂ))≠0 :=
      DirichletCharacter.LFunction_ne_zero_of_re_eq_one _ (by simp) (.inl hi)
    have he : regularDensity χ = fun t : ℝ => 4/((q:ℝ)*‖((χ⁻¹)^2).LFunction (1+2*I*t)‖^2) := by
      funext t
      simpa only [regularDensity,ite_eq_right hχ,actualDensity] using FrickePrefactorDensity.normalized_norm_sq χ t
    rw [he]
    exact continuous_const.div (continuous_const.mul (hL.norm.pow 2))
      (fun t => mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q))
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn t))))

lemma regular_eq_ae (χ : DirichletCharacter ℂ q) : regularDensity χ=ᵐ[volume]actualDensity χ := by
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  exact regular_eq χ ht

lemma measurable (χ : DirichletCharacter ℂ q) : Measurable (actualDensity χ) := by
  apply measurable_of_continuousOn_compl_singleton (0:ℝ)
  apply (continuous_regular χ).continuousOn.congr
  intro t ht
  exact (regular_eq χ (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using ht)).symm

lemma intervalIntegrable_mul (χ : DirichletCharacter ℂ q) (F : ℝ→ℝ) (hF : Continuous F) (a b : ℝ) :
    IntervalIntegrable (fun t => actualDensity χ t*F t) volume a b := by
  apply (((continuous_regular χ).mul hF).intervalIntegrable a b).congr_ae
  filter_upwards [ae_restrict_of_ae (regular_eq_ae χ)] with t ht
  exact congrArg (fun x => x*F t) ht

lemma integral_mul_eq (χ : DirichletCharacter ℂ q) (F : ℝ→ℝ) (a b : ℝ) :
    (∫ t in a..b, regularDensity χ t*F t)=(∫ t in a..b, actualDensity χ t*F t) := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [regular_eq_ae χ] with t ht
  intro _
  exact congrArg (fun x => x*F t) ht

/-- All characters and all heights, including the quadratic central point. -/
theorem lower_bound (η : ℝ) (hη : 0<η) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      c*(q:ℝ)^(-1:ℝ)*((q:ℝ)*(1+|t|))^(-η)*eisensteinWeight t≤actualDensity χ t := by
  obtain ⟨cN,hcN,hN⟩ := FrickePrefactorDensity.lower_bound η hη
  obtain ⟨cQ,hcQ,hQ⟩ := QuadraticFrickeDensity.lower_bound η hη
  refine ⟨min cN cQ,lt_min hcN hcQ,?_⟩
  intro q _ χ t
  by_cases ht : t=0
  · subst t
    simpa only [eisensteinWeight,zero_pow (by norm_num : 2≠0),zero_div,mul_zero] using nonneg χ 0
  by_cases hχ : χ^2=1
  · apply le_trans _ (hQ q χ hχ t ht)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right cN cQ) (by positivity)) (by positivity))
      (eisensteinWeight_nonneg t)
  · calc
      _ ≤ min cN cQ*(q:ℝ)^(-1:ℝ)*((q:ℝ)*(1+|t|))^(-η) :=
        mul_le_of_le_one_right (by positivity) (eisensteinWeight_le_one t)
      _ ≤ cN*(q:ℝ)^(-1:ℝ)*((q:ℝ)*(1+|t|))^(-η) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left cN cQ) (by positivity)) (by positivity)
      _ ≤ _ := hN q χ hχ t

/-- The continuous representative obeys the same bound at the corrected point. -/
theorem regular_lower_bound (η : ℝ) (hη : 0<η) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      c*(q:ℝ)^(-1:ℝ)*((q:ℝ)*(1+|t|))^(-η)*eisensteinWeight t≤regularDensity χ t := by
  obtain ⟨c,hc,h⟩ := lower_bound η hη
  refine ⟨c,hc,?_⟩
  intro q _ χ t
  by_cases ht : t=0
  · subst t
    simpa only [eisensteinWeight,zero_pow (by norm_num : 2≠0),zero_div,mul_zero] using regular_nonneg χ 0
  · rw [regular_eq χ ht]
    exact h q χ t

end DirichletWeylBound.ActualFrickeDensity
