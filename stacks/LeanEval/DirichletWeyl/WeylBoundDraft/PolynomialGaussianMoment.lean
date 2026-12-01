module
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripGaussianSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PolynomialGaussianMoment
open MeasureTheory Filter
open scoped Topology

/-- A Gaussian with any polynomial weight is integrable. -/
lemma integrable {a : ℝ} (ha : 0<a) (N : ℕ) :
    Integrable (fun t : ℝ => (1+|t|)^N*Real.exp (-a*t^2)) := by
  obtain ⟨C,hC,hb⟩ := StripGaussianSchwartz.weighted_gaussian_bound (half_pos ha) 0 N
  apply ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul C).mono'
    (by fun_prop)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ = ((1+|t|)^N*Real.exp (-(a/2)*t^2+0*|t|))*Real.exp (-(a/2)*t^2) := by
      rw [mul_assoc,←Real.exp_add]; congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb t) (Real.exp_pos _).le

lemma tends_zero {a : ℝ} (ha : 0<a) (N : ℕ) :
    Tendsto (fun t : ℝ => (1+|t|)^N*Real.exp (-a*t^2)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := StripGaussianSchwartz.weighted_gaussian_bound (half_pos ha) 0 N
  have hg : Tendsto (fun t : ℝ => C*Real.exp (-(a/2)*t^2)) (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (half_pos ha) 0
    simpa using h.const_mul C
  apply squeeze_zero (fun t => by positivity) (fun t => ?_) hg
  calc
    _ = ((1+|t|)^N*Real.exp (-(a/2)*t^2+0*|t|))*Real.exp (-(a/2)*t^2) := by
      rw [mul_assoc,←Real.exp_add]; congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb t) (Real.exp_pos _).le

def weight (T : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (1+|t|)^N*Real.exp (-t^2/(2*T^2))

lemma integrable_weight {T : ℝ} (hT : 0<T) (N : ℕ) : Integrable (weight T N) := by
  convert integrable (show 0<1/(2*T^2) by positivity) N using 1
  ext t
  dsimp [weight]
  congr 2
  ring

lemma weight_dilate_le {T : ℝ} (hT : 1≤T) (N : ℕ) (v : ℝ) :
    weight T N (T*v) ≤ T^N*weight 1 N v := by
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have habs : |T*v|=T*|v| := by rw [abs_mul,abs_of_pos hTp]
  have hh : 1+T*|v| ≤ T*(1+|v|) := by nlinarith
  have he : -(T*v)^2/(2*T^2) = -v^2/2 := by field_simp
  simp only [weight,habs,he,one_pow,mul_one]
  calc
    _ ≤ (T*(1+|v|))^N*Real.exp (-v^2/2) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The constant is chosen before the scale parameter. -/
theorem exists_uniform_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 1≤T →
    (∫ t, weight T N t) ≤ C*T^(N+1) := by
  let C : ℝ := |∫ v, weight 1 N v|+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro T hT
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hd : (∫ t, weight T N t)=T*∫ v, weight T N (T*v) := by
    rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hTp)]
    field_simp
  have hc : (∫ v, weight 1 N v) ≤ C := by dsimp [C]; linarith [le_abs_self (∫ v, weight 1 N v)]
  rw [hd]
  calc
    _ ≤ T*∫ v, T^N*weight 1 N v := by
      apply mul_le_mul_of_nonneg_left _ hTp.le
      exact integral_mono ((integrable_weight hTp N).comp_mul_left' hTp.ne')
        ((integrable_weight zero_lt_one N).const_mul _) (weight_dilate_le hT N)
    _ = T*(T^N*∫ v, weight 1 N v) := by rw [integral_const_mul]
    _ ≤ T*(T^N*C) := by gcongr
    _ = _ := by rw [pow_succ]; ring

end DirichletWeylBound.PolynomialGaussianMoment
