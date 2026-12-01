module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSpatialUniformJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseUniformBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshPowerIntegrable
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSpatialIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortSpatialStationaryUnit
open Complex MeasureTheory Set Filter CoupledPoissonWeight
open TriplePhaseFourier
open scoped FourierTransform

lemma exists_signed_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 1≤X → ∀ v : ℝ,
      ‖TriplePhaseIntegral.integral s (X*Real.cosh v) 1 m (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
        C*X^(-3/2:ℝ)*(Real.cosh v)^(-3/2:ℝ) := by
  obtain ⟨A,hA,hAb⟩ := ShortSpatialUniformJets.exists_amplitude_bound 6
  obtain ⟨D,hD,hDb⟩ := TriplePhaseUniformBound.exists_bound
  refine ⟨D*A,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX v
  have hX0 : 0<X := by linarith
  have hH : 1≤X*Real.cosh v := hX.trans (le_mul_of_one_le_right hX0.le (Real.one_le_cosh v))
  have h := hDb s (X*Real.cosh v) m hs hH _
    (ShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
    (ShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v) A hA.le
    (hAb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂)
  rw [Real.mul_rpow hX0.le (Real.cosh_pos v).le] at h
  exact h.trans_eq (by ring)

/-- Spatial stationary phase gives an integrable cosh saving before integrating the original spectral variable. -/
lemma exists_large_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 1≤X →
      ‖𝓕 (ShortSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤C*Δ*T*X^(-3/2:ℝ) := by
  obtain ⟨A,hA,hAb⟩ := exists_signed_bound
  let M : ℝ := |∫ v : ℝ, (Real.cosh v)^(-3/2:ℝ)|+1
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨2*A*M/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX
  have hX0 : 0<X := by linarith
  have hΔ0 : 0<Δ := by linarith
  have hT0 : 0<T := by linarith
  have hb (v : ℝ) : ‖TriplePhaseIntegral.integral 1 (X*Real.cosh v) 1 m
      (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)+
      TriplePhaseIntegral.integral (-1) (X*Real.cosh v) 1 m
      (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
      (2*A*X^(-3/2:ℝ))*(Real.cosh v)^(-3/2:ℝ) := by
    apply (norm_add_le _ _).trans
    exact (add_le_add (hAb χ T Δ Y₁ Y₂ 1 X m hΔ hDT hY₁ hY₂ (by norm_num) hX v)
      (hAb χ T Δ Y₁ Y₂ (-1) X m hΔ hDT hY₁ hY₂ (by norm_num) hX v)).trans_eq (by ring)
  have hi := norm_integral_le_of_norm_le (CoshPowerIntegrable.integrable.const_mul (2*A*X^(-3/2:ℝ)))
    (Eventually.of_forall hb)
  rw [integral_const_mul] at hi
  have hmass : (∫ v : ℝ, (Real.cosh v)^(-3/2:ℝ))≤M := by dsimp [M];linarith [le_abs_self (∫ v : ℝ, (Real.cosh v)^(-3/2:ℝ))]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  rw [ShortSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX0 m,norm_mul,norm_div,norm_mul,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hΔ0,abs_of_pos hT0,abs_of_pos Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0≤Δ*T/Real.pi)).trans_eq (by ring)

lemma exists_trivial_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X →
      ‖𝓕 (ShortSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤C*Δ*T := by
  obtain ⟨A,hA,hAb⟩ := ShortSpatialOscillatory.exists_amplitude_bound
  let P : ℝ := |(∫ u : Space, |DyadicRescale.profile u|)|+1
  let M : ℝ := |∫ v : ℝ, ShortSmallTail.kernel v|+1
  have hP : 0<P := by dsimp [P];positivity
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨2*P*A*M/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX
  have hΔ0 : 0<Δ := by linarith
  have hT0 : 0<T := by linarith
  have hp : Integrable (fun u : Space => |DyadicRescale.profile u|) :=
    (DyadicRescale.contDiff_profile.continuous.integrable_of_hasCompactSupport DyadicRescale.compact_profile).abs
  have hpm : (∫ u : Space, |DyadicRescale.profile u|)≤P := by dsimp [P];linarith [le_abs_self (∫ u : Space, |DyadicRescale.profile u|)]
  have hs (s v : ℝ) : ‖TriplePhaseIntegral.integral s (X*Real.cosh v) 1 m
      (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤P*A*ShortSmallTail.kernel v := by
    rw [← ShortSpatialOscillatory.wave_eq]
    have hh := norm_integral_le_of_norm_le (f := ShortSpatialOscillatory.wave χ T Δ Y₁ Y₂ s X m v) (hp.mul_const (A*ShortSmallTail.kernel v))
      (Eventually.of_forall (fun u => by
        rw [ShortSpatialOscillatory.norm_wave]
        exact hAb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u))
    rw [integral_mul_const] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right hpm (by unfold ShortSmallTail.kernel;positivity)).trans_eq (by ring))
  have hb (v : ℝ) : ‖TriplePhaseIntegral.integral 1 (X*Real.cosh v) 1 m
      (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)+
      TriplePhaseIntegral.integral (-1) (X*Real.cosh v) 1 m
      (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤(2*P*A)*ShortSmallTail.kernel v :=
    (norm_add_le _ _).trans ((add_le_add (hs 1 v) (hs (-1) v)).trans_eq (by ring))
  have hi := norm_integral_le_of_norm_le (ShortSmallTail.integrable_kernel.const_mul (2*P*A)) (Eventually.of_forall hb)
  rw [integral_const_mul] at hi
  have hmass : (∫ v : ℝ, ShortSmallTail.kernel v)≤M := by dsimp [M];linarith [le_abs_self (∫ v : ℝ, ShortSmallTail.kernel v)]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  rw [ShortSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX m,norm_mul,norm_div,norm_mul,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hΔ0,abs_of_pos hT0,abs_of_pos Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0≤Δ*T/Real.pi)).trans_eq (by ring)

/-- The actual all-frequency unit Fourier bound joins the small- and large-spatial-parameter regimes. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X →
      ‖𝓕 (ShortSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤
        C*Δ*T*min 1 (X^(-3/2:ℝ)) := by
  obtain ⟨A,hA,hAb⟩ := exists_large_bound
  obtain ⟨B,hB,hBb⟩ := exists_trivial_bound
  refine ⟨A+B,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX
  have hΔ0 : 0<Δ := by linarith
  have hT0 : 0<T := by linarith
  by_cases hlarge : 1≤X
  · rw [min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hlarge (by norm_num))]
    exact (hAb χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hlarge).trans (by gcongr;linarith)
  · rw [min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX (le_of_not_ge hlarge) (by norm_num)),mul_one]
    exact (hBb χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX).trans (by gcongr;linarith)

end DirichletWeylBound.ShortSpatialStationaryUnit
