module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroHyperbolic
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusSpatialIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshPowerIntegrable

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroUnitFourier
open ZeroFrequencySpatialScale TriplePhaseFourier
open scoped FourierTransform

/-- The literal MINUS zero Fourier kernel gains X⁻¹ and quadratic decay in every frequency. -/
theorem exists_minus_bound : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → (∃i,m i=0) →
      ‖𝓕 (AdmissibleShortMinusSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤
        (C*Δ*T/X)*decay m := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortZeroHyperbolic.exists_sinh_bound 2
  let K : ℝ := |∫v : ℝ,ShortSmallTail.kernel v|+1
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨A*K/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX hm
  have hD : 0<Δ := by linarith
  have hT : 0<T := by linarith
  have hb : ∀ᵐ v : ℝ,
      ‖TriplePhaseIntegral.integral 1 (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)+
        TriplePhaseIntegral.integral (-1) (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
        (2*A*decay m)*(1/(1+X*|v|)^2) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with v hv
    exact (norm_add_le _ _).trans ((add_le_add
      (ha χ T Δ Y₁ Y₂ 1 X m hΔ hDT hY₁ hY₂ (by norm_num) hX hm v hv)
      (ha χ T Δ Y₁ Y₂ (-1) X m hΔ hDT hY₁ hY₂ (by norm_num) hX hm v hv)).trans_eq (by ring))
  have hi := norm_integral_le_of_norm_le ((ShortSmallTail.integrable_scaled_kernel hX).const_mul (2*A*decay m)) hb
  rw [integral_const_mul,ShortSmallTail.integral_scaled_kernel hX] at hi
  have hmass : (∫v : ℝ,ShortSmallTail.kernel v)≤K := by dsimp [K];linarith [le_abs_self (∫v : ℝ,ShortSmallTail.kernel v)]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass hX.le) (by unfold decay;positivity))
  rw [AdmissibleShortMinusSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX m,norm_mul]
  have hn : ‖(Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)‖=Δ*T/(2*Real.pi) := by
    simp [Complex.norm_real,abs_of_pos hD,abs_of_pos hT,abs_of_pos Real.pi_pos]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity)).trans_eq (by ring)

/-- PLUS zero Fourier modes have arbitrary spatial inverse powers, before any spectral tail is discarded. -/
theorem exists_plus_bound (n : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → (∃i,m i=0) →
      ‖𝓕 (AdmissibleShortSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤
        (C*Δ*T/X^(n+2))*decay m := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortZeroHyperbolic.exists_cosh_bound (n+2)
  let K : ℝ := |∫v : ℝ,(Real.cosh v)^(-3/2:ℝ)|+1
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨2*A*K/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX hm
  have hD : 0<Δ := by linarith
  have hT : 0<T := by linarith
  have hc (v : ℝ) : 1/(Real.cosh v)^(n+2)≤(Real.cosh v)^(-3/2:ℝ) := by
    have he : -((n+2:ℕ):ℝ)≤(-3/2:ℝ) := by
      have hn : (0:ℝ)≤n := Nat.cast_nonneg n
      push_cast
      linarith
    simpa only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div] using
      Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh v) he
  have hs (s v : ℝ) (hs : s^2=1) :
      ‖TriplePhaseIntegral.integral s (X*Real.cosh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
        (A/X^(n+2)*decay m)*(Real.cosh v)^(-3/2:ℝ) := by
    apply (ha χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX hm v).trans
    calc
      _ ≤ (A/(X*Real.cosh v)^(n+2))*decay m := by
        apply mul_le_mul_of_nonneg_right _ (by unfold decay;positivity)
        exact div_le_div_of_nonneg_left hA.le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) (n+2))
      _ = (A/X^(n+2)*decay m)*(1/(Real.cosh v)^(n+2)) := by rw [mul_pow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc v) (by unfold decay;positivity)
  have hb (v : ℝ) :
      ‖TriplePhaseIntegral.integral 1 (X*Real.cosh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)+
        TriplePhaseIntegral.integral (-1) (X*Real.cosh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
        (2*A/X^(n+2)*decay m)*(Real.cosh v)^(-3/2:ℝ) :=
    (norm_add_le _ _).trans ((add_le_add (hs 1 v (by norm_num)) (hs (-1) v (by norm_num))).trans_eq (by ring))
  have hi := norm_integral_le_of_norm_le (CoshPowerIntegrable.integrable.const_mul (2*A/X^(n+2)*decay m))
    (Filter.Eventually.of_forall hb)
  rw [integral_const_mul] at hi
  have hmass : (∫v : ℝ,(Real.cosh v)^(-3/2:ℝ))≤K := by dsimp [K];linarith [le_abs_self (∫v : ℝ,(Real.cosh v)^(-3/2:ℝ))]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hmass (by unfold decay;positivity))
  rw [AdmissibleShortSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX m,norm_mul]
  have hn : ‖(Δ:ℂ)*(T:ℂ)/(Real.pi:ℂ)‖=Δ*T/Real.pi := by
    simp [Complex.norm_real,abs_of_pos hD,abs_of_pos hT,abs_of_pos Real.pi_pos]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity)).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortZeroUnitFourier
