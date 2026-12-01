module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortUniformSpatial
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortUniformIntegral
open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open RescaledMinusJets AdmissibleShortDyadicWeight
open scoped ContDiff

def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (b : Bool) (t : ℝ) (u : Space) : ℂ :=
  coefficient b*(AdmissibleShortCompactWeight.spectralFactor T Δ t*ShortUniformSpatial.spatial χ t Y₁ Y₂ X b u)

def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (b : Bool) (u : Space) : ℂ :=
  ∫ t, integrand χ T Δ Y₁ Y₂ X b t u

lemma smooth_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ t : ℝ) {Y₁ Y₂ X : ℝ}
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (b : Bool) :
    ContDiff ℝ ∞ (integrand χ T Δ Y₁ Y₂ X b t) :=
  contDiff_const.mul (contDiff_const.mul (ShortUniformSpatial.smooth χ t hY₁ hY₂ hX b))

lemma measurable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ : ℝ) {Y₁ Y₂ X : ℝ}
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (b : Bool) (u : Space) :
    Measurable (fun t => integrand χ T Δ Y₁ Y₂ X b t u) := by
  unfold integrand ShortUniformSpatial.spatial
  exact measurable_const.mul ((AdmissibleShortCompactWeight.continuous_factor T Δ).measurable.mul
    (measurable_const.mul (((DiagonalMoment.measurable_weight χ 1 (mul_pos hY₁ (first_pos u))).mul
      (DiagonalMoment.measurable_weight χ 2 (mul_pos hY₂ (second_pos u)))).mul
        (kernel_measurable b (mul_pos hX (zero_lt_one.trans_le (bessel_lower u)))))))

lemma norm_integrand_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ t : ℝ) {Y₁ Y₂ X : ℝ}
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (b : Bool) (k : ℕ) (u : Space) :
    ‖iteratedFDeriv ℝ k (integrand χ T Δ Y₁ Y₂ X b t) u‖ =
      ‖coefficient b‖*‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*
        ‖iteratedFDeriv ℝ k (ShortUniformSpatial.spatial χ t Y₁ Y₂ X b) u‖ := by
  have he : integrand χ T Δ Y₁ Y₂ X b t = (coefficient b*AdmissibleShortCompactWeight.spectralFactor T Δ t) •
      ShortUniformSpatial.spatial χ t Y₁ Y₂ X b := by funext u; dsimp [integrand]; ring
  rw [he,iteratedFDeriv_const_smul_apply
    ((ShortUniformSpatial.smooth χ t hY₁ hY₂ hX b).of_le (by simp)).contDiffAt,norm_smul,norm_mul]

lemma dominatedJets {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) {Δ R X Y₁ Y₂ : ℝ}
    (hΔ : 0 < Δ) (hR : 1 ≤ R) (hXl : R⁻¹ ≤ X) (hXu : X ≤ R)
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (b : Bool) : DominatedJets (integrand χ T Δ Y₁ Y₂ X b) := by
  have hX : 0 < X := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hXl
  refine ⟨fun k u => (stronglyMeasurable_iteratedFDeriv _
    (fun u => (measurable_integrand χ T Δ hY₁ hY₂ hX b u).stronglyMeasurable)
    (fun t => smooth_integrand χ T Δ t hY₁ hY₂ hX b) k u).aestronglyMeasurable,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := ShortUniformSpatial.global_bound k
  refine ⟨fun t => (‖coefficient b‖*C*R^(2*k+1))*(‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^(k+1)),
    (AdmissibleShortCompactWeight.integrable_envelope T hΔ (k+1)).const_mul _,?_⟩
  intro t u
  rw [norm_integrand_deriv χ T Δ t hY₁ hY₂ hX b k u]
  exact (mul_le_mul_of_nonneg_left (hb q χ R X t Y₁ Y₂ hR hXl hXu hY₁ hY₂ b u) (by positivity)).trans_eq (by ring)

lemma smooth_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) {Δ R X Y₁ Y₂ : ℝ}
    (hΔ : 0 < Δ) (hR : 1 ≤ R) (hXl : R⁻¹ ≤ X) (hXu : X ≤ R)
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (b : Bool) : ContDiff ℝ ∞ (unit χ T Δ Y₁ Y₂ X b) := by
  have hX : 0 < X := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hXl
  have hj := dominatedJets χ T hΔ hR hXl hXu hY₁ hY₂ b
  exact contDiff_integral_of_dominated_jets _ (fun t => smooth_integrand χ T Δ t hY₁ hY₂ hX b) hj.1 hj.2

lemma coefficient_le (b : Bool) : ‖coefficient b‖ ≤ 2+2/Real.pi := by
  have hp := Real.pi_pos
  cases b <;> simp only [coefficient,Bool.false_eq_true,ite_false,ite_true,norm_mul,norm_div,
    norm_ofNat,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  · linarith [div_pos (by norm_num : (0:ℝ)<2) hp]
  · linarith

/-- Uniform actual short moments; Delta costs at most one further power of T. -/
lemma spectral_moment (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (T Δ : ℝ), 1 ≤ Δ → Δ^2 ≤ T →
    (∫ t : ℝ, ‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^n) ≤ C*T^(n+2) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortTest.exists_weighted_moment (n+1)
  refine ⟨C,hC,?_⟩
  intro T Δ hΔ hDT
  have hD0 : 0 < Δ := zero_lt_one.trans_le hΔ
  have hDT' : Δ ≤ T := by nlinarith
  have hT : 0 ≤ T := by nlinarith
  calc
    _ ≤ ∫ t : ℝ, (1+|t|)^(n+1)*‖AdmissibleShortTest.test T Δ (t : ℂ)‖ := by
      apply integral_mono (AdmissibleShortCompactWeight.integrable_envelope T hD0 n) (hb T Δ hΔ hDT').1
      intro t
      simp only [AdmissibleShortCompactWeight.spectralFactor,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ ((1+|t|)*‖AdmissibleShortTest.test T Δ (t : ℂ)‖)*(1+|t|)^n := by gcongr; linarith [abs_nonneg t]
        _ = _ := by rw [pow_succ]; ring
    _ ≤ C*Δ*T^(n+1) := (hb T Δ hΔ hDT').2
    _ ≤ C*T*T^(n+1) := by gcongr
    _ = C*T^(n+2) := by rw [show n+2=(n+1)+1 by omega,pow_succ]; ring

/-- Genuine uniform seminorms on the fixed profile, with explicit polynomial scales. -/
lemma unit_deriv_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
    (T Δ R X Y₁ Y₂ : ℝ), 1 ≤ Δ → Δ^2 ≤ T → 1 ≤ R → R⁻¹ ≤ X → X ≤ R →
      0 < Y₁ → 0 < Y₂ → ∀ (b : Bool) (u : Space),
        ‖iteratedFDeriv ℝ k (unit χ T Δ Y₁ Y₂ X b) u‖ ≤ C*R^(2*k+1)*T^(k+3) := by
  obtain ⟨C,hC,hb⟩ := ShortUniformSpatial.global_bound k
  obtain ⟨M,hM,hm⟩ := spectral_moment (k+1)
  refine ⟨(2+2/Real.pi)*C*M,by positivity,?_⟩
  intro q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b u
  have hD0 : 0 < Δ := zero_lt_one.trans_le hΔ
  have hX : 0 < X := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hXl
  have hj := dominatedJets χ T hD0 hR hXl hXu hY₁ hY₂ b
  have hi : Integrable (fun t => iteratedFDeriv ℝ k (integrand χ T Δ Y₁ Y₂ X b t) u) := by
    obtain ⟨g,hg,hb⟩ := hj.2 k
    exact hg.mono' (hj.1 k u) (Eventually.of_forall (fun t => hb t u))
  change ‖iteratedFDeriv ℝ k (fun u => ∫ t, integrand χ T Δ Y₁ Y₂ X b t u) u‖ ≤ _
  rw [iteratedFDeriv_integral_of_dominated_jets _
    (fun t => smooth_integrand χ T Δ t hY₁ hY₂ hX b) hj k u]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ t : ℝ, ((2+2/Real.pi)*C*R^(2*k+1))*(‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^(k+1)) := by
      apply integral_mono hi.norm ((AdmissibleShortCompactWeight.integrable_envelope T hD0 (k+1)).const_mul _)
      intro t
      dsimp only
      rw [norm_integrand_deriv χ T Δ t hY₁ hY₂ hX b k u]
      calc
        _ ≤ (2+2/Real.pi)*‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*(C*R^(2*k+1)*(1+|t|)^(k+1)) := by
          gcongr
          · exact coefficient_le b
          · exact hb q χ R X t Y₁ Y₂ hR hXl hXu hY₁ hY₂ b u
        _ = _ := by ring
    _ = ((2+2/Real.pi)*C*R^(2*k+1))*(∫ t : ℝ, ‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^(k+1)) := integral_const_mul _ _
    _ ≤ ((2+2/Real.pi)*C*R^(2*k+1))*(M*T^((k+1)+2)) := by gcongr; exact hm T Δ hΔ hDT
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortUniformIntegral
