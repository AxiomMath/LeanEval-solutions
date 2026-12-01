module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialComplement
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSpatialComplementIdentity
open Complex Real MeasureTheory Set Filter CoupledPoissonWeight
open TriplePhaseFourier NormalizedMinusEstimate AdmissibleShortSpatialComplement
open scoped FourierTransform

/-- Literal moving stationary partition in the original variables. -/
def cutoff (s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ℂ :=
  (StationaryFrequencyCutoff.theta (StationaryComplementGeometry.parameters s (X*Real.cosh v) m):ℂ)

def retained {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ℂ :=
  cutoff s X m v*TriplePhaseIntegral.integral s (X*Real.cosh v) 1 m
    (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)

lemma continuous_cutoff (s : ℝ){X : ℝ}(hX : 0<X)(m : Fin 3→ℝ) : Continuous (cutoff s X m) := by
  apply Complex.continuous_ofReal.comp
  apply StationaryFrequencyCutoff.contDiff_theta.continuous.comp
  apply continuous_pi
  intro i
  exact continuous_const.div (continuous_const.mul Real.continuous_cosh)
    (fun v=>mul_ne_zero hX.ne' (Real.cosh_pos v).ne')

lemma norm_cutoff (s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ‖cutoff s X m v‖≤1 := by
  rw [cutoff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (StationaryFrequencyCutoff.theta_nonneg _)]
  exact StationaryFrequencyCutoff.theta_le_one _

lemma parameters_scaled {s X : ℝ}(hs : s^2=1)(hX : 0<X)(b : Fin 3→ℝ) :
    StationaryComplementGeometry.parameters s X (fun i=>s*X*b i)=b := by
  funext i
  change s*(s*X*b i)/X=b i
  field_simp
  linear_combination b i*hs

/-- The exact retained original summand is the established actual Gaussian producer after
arithmetic cubic compensation, with its genuine residual cosh phase. -/
lemma retained_compensated {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ s X : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hs : s^2=1)(hX : 0<X)
    (b : Fin 3→ℝ)(v : ℝ) :
    (TriplePhaseStationaryIntegral.cubicFactor s X b)⁻¹*
      retained χ T Δ Y₁ Y₂ s X (fun i=>s*X*b i) v=
      CoshResidualPhase.factor (X*s*(b 0*b 1*b 2)) v*
        AdmissibleShortMixedStationary.integral χ T Δ Y₁ Y₂ v s (Real.log (X*Real.cosh v))
          (WithLp.toLp 2 (AdmissibleShortResidualPhase.moving b v)) := by
  rw [AdmissibleShortMixedStationary.integral_eq χ hΔ hDT hY₁ hY₂]
  change _=CoshResidualPhase.factor (X*s*(b 0*b 1*b 2)) v*
    ((StationaryFrequencyCutoff.theta (AdmissibleShortResidualPhase.moving b v):ℂ)*
      AdmissibleShortNormalizedJets.normalized χ T Δ Y₁ Y₂ v s (AdmissibleShortResidualPhase.moving b v)
        (Real.log (X*Real.cosh v)))
  rw [retained,cutoff,moving_parameters,parameters_scaled hs hX]
  calc
    _ = (StationaryFrequencyCutoff.theta (AdmissibleShortResidualPhase.moving b v):ℂ)*
      ((TriplePhaseStationaryIntegral.cubicFactor s X b)⁻¹*
        TriplePhaseIntegral.integral s (X*Real.cosh v) 1 (fun i=>s*X*b i)
          (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)) := by ring
    _ = _ := by rw [AdmissibleShortResidualPhase.actual_compensated χ T Δ Y₁ Y₂ v s hX b];ring

lemma integrable_original {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(s X : ℝ)(m : Fin 3→ℝ) :
    Integrable (fun v : ℝ=>TriplePhaseIntegral.integral s (X*Real.cosh v) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)) := by
  simpa only [AdmissibleShortSpatialOscillatory.wave_eq] using
    (AdmissibleShortSpatialOscillatory.integrable_wave χ hΔ hDT hY₁ hY₂ s X m).integral_prod_right

lemma integrable_retained {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(s : ℝ)(m : Fin 3→ℝ) :
    Integrable (retained χ T Δ Y₁ Y₂ s X m) :=
  (integrable_original χ hΔ hDT hY₁ hY₂ s X m).bdd_mul
    (continuous_cutoff s hX m).aestronglyMeasurable (Eventually.of_forall (norm_cutoff s X m))

lemma integrable_remainder {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(s : ℝ)(m : Fin 3→ℝ) :
    Integrable (remainder χ T Δ Y₁ Y₂ s X m) :=
  (integrable_original χ hΔ hDT hY₁ hY₂ s X m).bdd_mul
    (continuous_const.sub (continuous_cutoff s hX m)).aestronglyMeasurable
    (Eventually.of_forall (fun v=>StationaryComplementGeometry.norm_complement s (X*Real.cosh v) m))

def unitRetained {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X : ℝ)(m : Fin 3→ℝ) : ℂ :=
  (Δ:ℂ)*(T:ℂ)/(Real.pi:ℂ)*∫v : ℝ,
    retained χ T Δ Y₁ Y₂ 1 X m v+retained χ T Δ Y₁ Y₂ (-1) X m v

def unitRemainder {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X : ℝ)(m : Fin 3→ℝ) : ℂ :=
  (Δ:ℂ)*(T:ℂ)/(Real.pi:ℂ)*∫v : ℝ,
    remainder χ T Δ Y₁ Y₂ 1 X m v+remainder χ T Δ Y₁ Y₂ (-1) X m v

/-- Exact decomposition of the actual PLUS Fourier transform, with both original cosine signs. -/
lemma unit_decomposition {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(m : Fin 3→ℝ) :
    FourierTransform.fourier (AdmissibleShortSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)=
      unitRetained χ T Δ Y₁ Y₂ X m+unitRemainder χ T Δ Y₁ Y₂ X m := by
  have ht := integrable_retained χ hΔ hDT hY₁ hY₂ hX
  have hr := integrable_remainder χ hΔ hDT hY₁ hY₂ hX
  rw [AdmissibleShortSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX m,
    unitRetained,unitRemainder,←mul_add]
  have hi := integral_add ((ht 1 m).add (ht (-1) m)) ((hr 1 m).add (hr (-1) m))
  simp only [Pi.add_apply] at hi
  rw [←hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  dsimp only [retained,remainder,StationaryComplementGeometry.remainder,cutoff,Pi.add_apply]
  ring

/-- The genuine complementary v-integral is arbitrarily small in spatial X. -/
theorem exists_unit_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 1≤X →
      ‖unitRemainder χ T Δ Y₁ Y₂ X m‖≤C*Δ*T*X^(-(N:ℝ)) := by
  obtain ⟨A,hA,hb⟩ := AdmissibleShortSpatialComplement.exists_bound N
  let M : ℝ := |∫v : ℝ,(Real.cosh v)^(-3/2:ℝ)|+1
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨2*A*M/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX
  have hD : 0<Δ := by linarith
  have hT : 0<T := by linarith
  have hpair (v : ℝ) : ‖remainder χ T Δ Y₁ Y₂ 1 X m v+remainder χ T Δ Y₁ Y₂ (-1) X m v‖≤
      (2*A*X^(-(N:ℝ)))*(Real.cosh v)^(-3/2:ℝ) := by
    exact (norm_add_le _ _).trans ((add_le_add
      (hb χ T Δ Y₁ Y₂ 1 X m hΔ hDT hY₁ hY₂ (by norm_num) hX v)
      (hb χ T Δ Y₁ Y₂ (-1) X m hΔ hDT hY₁ hY₂ (by norm_num) hX v)).trans_eq (by ring))
  have hi := norm_integral_le_of_norm_le
    (CoshPowerIntegrable.integrable.const_mul (2*A*X^(-(N:ℝ)))) (Eventually.of_forall hpair)
  rw [integral_const_mul] at hi
  have hmass : (∫v : ℝ,(Real.cosh v)^(-3/2:ℝ))≤M := by dsimp [M];linarith [le_abs_self (∫v : ℝ,(Real.cosh v)^(-3/2:ℝ))]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  rw [unitRemainder,norm_mul,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hD,abs_of_pos hT,abs_of_pos Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0≤Δ*T/Real.pi)).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortSpatialComplementIdentity
