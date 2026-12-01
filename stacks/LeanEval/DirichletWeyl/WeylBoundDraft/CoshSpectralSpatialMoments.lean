module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.CoshSpectralSpatialMoments
open CoupledPoissonWeight RescaledMinusJets

/-- The genuine scalar spectral moment, before any spatial differentiation. -/
def scalar (k : ℕ) (T t : ℝ) : ℂ :=
  (-2*((t : ℂ)*I))^k*PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)

def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (T Y₁ Y₂ t : ℝ)
    (u : Space) : ℂ :=
  (-2*((t : ℂ)*I))^k*CoshSpatialUnit.integrand χ T Y₁ Y₂ t u

def moment {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (T Y₁ Y₂ : ℝ)
    (u : Space) : ℂ := ∫ t : ℝ, integrand χ k T Y₁ Y₂ t u

lemma continuous_scalar (k : ℕ) (T : ℝ) : Continuous (scalar k T) := by
  exact (by fun_prop : Continuous (fun t : ℝ => (-2*((t : ℂ)*I))^k)).mul
    (CoshSpatialUnit.continuous_spectralBase T)

lemma exists_scalar_mass (k : ℕ) : ∃ M : ℝ, 0<M ∧ ∀ T : ℝ, 1≤T →
    Integrable (fun t => ‖scalar k T t‖) ∧ (∫ t : ℝ, ‖scalar k T t‖)≤M*T^k := by
  obtain ⟨M,hM,hMb⟩ := PlusCoshAmplitude.exists_gaussianHeight_moment (k+3)
  let A : ℝ := 2/Real.cos (Real.pi/4)*Real.exp (1/4)
  have hA : 0<A := by dsimp [A];exact mul_pos (div_pos (by norm_num) PlusCoshAmplitude.cos_quarter_pos) (Real.exp_pos _)
  refine ⟨2^k*A*M,by positivity,?_⟩
  intro T hT
  have hT0 : 0<T := by linarith
  have hb (t : ℝ) : ‖scalar k T t‖≤
      (2^k*A/T^4)*PlusCoshAmplitude.gaussianHeight T (k+3) t := by
    have hs : ‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖≤
        (A/T^4)*PlusCoshAmplitude.gaussianHeight T 3 t := by
      simpa [A,PlusCoshAmplitude.gaussianHeight] using PlusCoshAmplitude.spectralBase_bound hT (c := 0) ⟨le_rfl,by norm_num⟩ t
    have hp : ‖(-2*((t : ℂ)*I))^k‖≤2^k*(1+|t|)^k := by
      simp only [norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one]
      rw [← mul_pow]
      gcongr
      linarith [abs_nonneg t]
    calc
      _ ≤ (2^k*(1+|t|)^k)*((A/T^4)*PlusCoshAmplitude.gaussianHeight T 3 t) := by
        rw [scalar,norm_mul]
        exact mul_le_mul hp hs (norm_nonneg _) (by positivity)
      _ = _ := by unfold PlusCoshAmplitude.gaussianHeight;rw [pow_add];ring
  have hi : Integrable (fun t : ℝ => ‖scalar k T t‖) :=
    ((hMb T hT).1.const_mul (2^k*A/T^4)).mono' (continuous_scalar k T).norm.aestronglyMeasurable
      (Eventually.of_forall (fun t => by simpa only [norm_norm] using hb t))
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ t : ℝ, (2^k*A/T^4)*PlusCoshAmplitude.gaussianHeight T (k+3) t :=
      integral_mono hi ((hMb T hT).1.const_mul _) hb
    _ = (2^k*A/T^4)*(∫ t : ℝ, PlusCoshAmplitude.gaussianHeight T (k+3) t) := integral_const_mul _ _
    _ ≤ (2^k*A/T^4)*(M*T^(k+3+1)) := mul_le_mul_of_nonneg_left (hMb T hT).2 (by positivity)
    _ = _ := by rw [show k+3+1=k+4 by omega,pow_add];field_simp

lemma contDiff_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (T t : ℝ)
    {Y₁ Y₂ : ℝ} (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (integrand χ k T Y₁ Y₂ t) :=
  contDiff_const.mul (CoshSpatialUnit.contDiff_integrand χ T t hY₁ hY₂)

lemma exists_integrand_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (T t Y₁ Y₂ : ℝ), 0<Y₁ → 0<Y₂ →
      ∀ n≤N, ∀ u : Space, ‖iteratedFDeriv ℝ n (integrand χ k T Y₁ Y₂ t) u‖≤C*‖scalar k T t‖ := by
  obtain ⟨C,hC,hb⟩ := CoshSpatialUnit.exists_integrand_bound N
  refine ⟨C,hC,?_⟩
  intro q χ k T t Y₁ Y₂ hY₁ hY₂ n hn u
  change ‖iteratedFDeriv ℝ n (fun u => (-2*((t : ℂ)*I))^k • CoshSpatialUnit.integrand χ T Y₁ Y₂ t u) u‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((CoshSpatialUnit.contDiff_integrand χ T t hY₁ hY₂).of_le (by simp)).contDiffAt,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hb χ T t Y₁ Y₂ hY₁ hY₂ n hn u) (norm_nonneg _)).trans_eq (by rw [scalar,norm_mul];ring)

lemma dominated_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : DominatedJets (integrand χ k T Y₁ Y₂) := by
  have hm (u : Space) : Measurable (fun t => integrand χ k T Y₁ Y₂ t u) :=
    (by fun_prop : Measurable (fun t : ℝ => (-2*((t : ℂ)*I))^k)).mul (CoshSpatialUnit.measurable_integrand χ T hY₁ hY₂ u)
  refine ⟨fun n u => (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv _
    (fun u => (hm u).stronglyMeasurable) (fun t => contDiff_integrand χ k T t hY₁ hY₂) n u).aestronglyMeasurable,?_⟩
  intro n
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound n
  obtain ⟨M,hM,hMb⟩ := exists_scalar_mass k
  exact ⟨fun t => C*‖scalar k T t‖,((hMb T hT).1).const_mul C,
    fun t u => hb χ k T t Y₁ Y₂ hY₁ hY₂ n le_rfl u⟩

/-- Joint spatial smoothness comes from dominated full Fréchet derivatives of the actual integral. -/
lemma contDiff_moment {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (moment χ k T Y₁ Y₂) :=
  (hasFTaylorSeries_integral_of_dominated_jets _ (fun t => contDiff_integrand χ k T t hY₁ hY₂)
    (dominated_integrand χ k hT hY₁ hY₂).1 (dominated_integrand χ k hT hY₁ hY₂).2).contDiff

lemma exists_moment_bound (k N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ), 1≤T → 0<Y₁ → 0<Y₂ →
      ∀ n≤N, ∀ u : Space, ‖iteratedFDeriv ℝ n (moment χ k T Y₁ Y₂) u‖≤C*T^k := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound N
  obtain ⟨M,hM,hMb⟩ := exists_scalar_mass k
  refine ⟨C*M,mul_pos hC hM,?_⟩
  intro q χ T Y₁ Y₂ hT hY₁ hY₂ n hn u
  unfold moment
  rw [iteratedFDeriv_integral_of_dominated_jets _ (fun t => contDiff_integrand χ k T t hY₁ hY₂)
    (dominated_integrand χ k hT hY₁ hY₂)]
  apply (norm_integral_le_of_norm_le ((hMb T hT).1.const_mul C)
    (Eventually.of_forall (fun t => hb χ k T t Y₁ Y₂ hY₁ hY₂ n hn u))).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hMb T hT).2 hC.le).trans_eq (by ring)

lemma moment_eq_realJet {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ)
    (T Y₁ Y₂ : ℝ) (u : Space) :
    moment χ k T Y₁ Y₂ u=CoshSpatialUnit.multiplier u*
      PlusCoshMixedJets.realJet χ k 0 0 T (Y₁*first u) (Y₂*second u) 0 := by
  unfold moment integrand CoshSpatialUnit.integrand CoshSpatialUnit.weightPair
    PlusCoshMixedJets.realJet PlusCoshMixedJets.realIntegrand
  simp only [iteratedDeriv_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

end DirichletWeylBound.CoshSpectralSpatialMoments
