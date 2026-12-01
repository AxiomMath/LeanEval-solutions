module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialUniformJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseUniformBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhResonanceKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusSpatialIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortMinusSpatialUnit
open Complex MeasureTheory Set Filter CoupledPoissonWeight
open TriplePhaseFourier
open scoped FourierTransform

lemma exists_trivial_spatial_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → ∀ v : ℝ,
      ‖TriplePhaseIntegral.integral s (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤C := by
  obtain ⟨A,hA,hAb⟩ := AdmissibleShortSpatialOscillatory.exists_amplitude_bound
  let P : ℝ := |(∫ u : Space, |DyadicRescale.profile u|)|+1
  have hP : 0<P := by dsimp [P];positivity
  refine ⟨P*A,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ v
  have hp : Integrable (fun u : Space => |DyadicRescale.profile u|) :=
    (DyadicRescale.contDiff_profile.continuous.integrable_of_hasCompactSupport DyadicRescale.compact_profile).abs
  have hpm : (∫ u : Space, |DyadicRescale.profile u|)≤P := by dsimp [P];linarith [le_abs_self (∫ u : Space, |DyadicRescale.profile u|)]
  have hk : ShortSmallTail.kernel v≤1 := by
    unfold ShortSmallTail.kernel
    exact (div_le_one (by positivity)).mpr (by nlinarith [abs_nonneg v])
  rw [← AdmissibleShortMinusSpatialOscillatory.wave_eq]
  have hh := norm_integral_le_of_norm_le (f := AdmissibleShortMinusSpatialOscillatory.wave χ T Δ Y₁ Y₂ s X m v) (hp.mul_const A)
    (Eventually.of_forall (fun u => by
      rw [AdmissibleShortMinusSpatialOscillatory.norm_wave]
      exact (hAb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hA.le hk) (abs_nonneg _))))
  rw [integral_mul_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hpm hA.le)

/-- True spatial stationary phase away from the sinh resonance, and compact trivial control at it. -/
lemma exists_signed_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → ∀ v : ℝ,
      ‖TriplePhaseIntegral.integral s (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
        C*SinhResonanceKernel.kernel (X*v) := by
  obtain ⟨A,hA,hAb⟩ := AdmissibleShortSpatialUniformJets.exists_amplitude_bound 6
  obtain ⟨D,hD,hDb⟩ := TriplePhaseUniformBound.exists_bound
  obtain ⟨B,hB,hBb⟩ := exists_trivial_spatial_bound
  refine ⟨4*(D*A+B),by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX v
  have he : SinhResonanceKernel.kernel (X*v)=SinhResonanceKernel.kernel (X*|v|) := by
    simp only [SinhResonanceKernel.kernel,abs_mul,abs_of_pos hX,abs_abs]
  rw [he]
  have hz : 0≤X*|v| := mul_nonneg hX.le (abs_nonneg v)
  by_cases hl : 1≤X*|v|
  · have hH : X*|v|≤X*|Real.sinh v| := mul_le_mul_of_nonneg_left (SinhResonanceKernel.abs_le_abs_sinh v) hX.le
    let σ : ℝ := if 0≤Real.sinh v then s else -s
    have hσ : σ^2=1 := by dsimp [σ];split <;> simpa using hs
    have heq : σ*(X*|Real.sinh v|)=s*(X*Real.sinh v) := by
      dsimp [σ]
      split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)];ring
    have hi := hDb σ (X*|Real.sinh v|) m hσ (hl.trans hH) _
      (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
      (AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v) A hA.le
      (hAb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂)
    have hieq : TriplePhaseIntegral.integral σ (X*|Real.sinh v|) 1 m
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)=
        TriplePhaseIntegral.integral s (X*Real.sinh v) 1 m
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) := by
      unfold TriplePhaseIntegral.integral
      rw [heq]
    rw [hieq] at hi
    have hpow : (X*|Real.sinh v|)^(-3/2:ℝ)≤(X*|v|)^(-3/2:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hH (by norm_num)
    have hb := (SinhResonanceKernel.large hl)
    apply hi.trans
    calc
      _ ≤ D*A*(4*SinhResonanceKernel.kernel (X*|v|)) :=
        mul_le_mul_of_nonneg_left (hpow.trans hb) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hB.le (SinhResonanceKernel.nonneg (X*|v|))]
  · have hb := SinhResonanceKernel.small hz (le_of_not_ge hl)
    apply (hBb χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ v).trans
    nlinarith [mul_le_mul_of_nonneg_left hb hB.le,
      mul_nonneg (mul_nonneg hD.le hA.le) (SinhResonanceKernel.nonneg (X*|v|))]

/-- The full sinh resonance has width X⁻¹; this saving is uniform at all frequencies. -/
lemma exists_large_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X →
      ‖𝓕 (AdmissibleShortMinusSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤C*Δ*T/X := by
  obtain ⟨A,hA,hAb⟩ := exists_signed_bound
  let M : ℝ := |∫ v : ℝ, SinhResonanceKernel.kernel v|+1
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨A*M/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX
  have hΔ0 : 0<Δ := by linarith
  have hT0 : 0<T := by linarith
  have hb (v : ℝ) : ‖TriplePhaseIntegral.integral 1 (X*Real.sinh v) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)+
      TriplePhaseIntegral.integral (-1) (X*Real.sinh v) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
      (2*A)*SinhResonanceKernel.kernel (X*v) := by
    apply (norm_add_le _ _).trans
    exact (add_le_add (hAb χ T Δ Y₁ Y₂ 1 X m hΔ hDT hY₁ hY₂ (by norm_num) hX v)
      (hAb χ T Δ Y₁ Y₂ (-1) X m hΔ hDT hY₁ hY₂ (by norm_num) hX v)).trans_eq (by ring)
  have hi := norm_integral_le_of_norm_le ((SinhResonanceKernel.integrable_scaled hX).const_mul (2*A))
    (Eventually.of_forall hb)
  rw [integral_const_mul,SinhResonanceKernel.integral_scaled hX] at hi
  have hmass : (∫ v : ℝ, SinhResonanceKernel.kernel v)≤M := by dsimp [M];linarith [le_abs_self (∫ v : ℝ, SinhResonanceKernel.kernel v)]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass hX.le) (by positivity))
  rw [AdmissibleShortMinusSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX m,norm_mul]
  have hn : ‖(Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)‖=Δ*T/(2*Real.pi) := by
    simp [Complex.norm_real,abs_of_pos hΔ0,abs_of_pos hT0,abs_of_pos Real.pi_pos]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0≤Δ*T/(2*Real.pi))).trans_eq (by ring)

lemma exists_trivial_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X →
      ‖𝓕 (AdmissibleShortMinusSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤C*Δ*T := by
  obtain ⟨A,hA,hAb⟩ := AdmissibleShortSpatialOscillatory.exists_amplitude_bound
  let P : ℝ := |(∫ u : Space, |DyadicRescale.profile u|)|+1
  let M : ℝ := |∫ v : ℝ, ShortSmallTail.kernel v|+1
  have hP : 0<P := by dsimp [P];positivity
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨P*A*M/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX
  have hΔ0 : 0<Δ := by linarith
  have hT0 : 0<T := by linarith
  have hp : Integrable (fun u : Space => |DyadicRescale.profile u|) :=
    (DyadicRescale.contDiff_profile.continuous.integrable_of_hasCompactSupport DyadicRescale.compact_profile).abs
  have hpm : (∫ u : Space, |DyadicRescale.profile u|)≤P := by dsimp [P];linarith [le_abs_self (∫ u : Space, |DyadicRescale.profile u|)]
  have hs (s v : ℝ) : ‖TriplePhaseIntegral.integral s (X*Real.sinh v) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤P*A*ShortSmallTail.kernel v := by
    rw [← AdmissibleShortMinusSpatialOscillatory.wave_eq]
    have hh := norm_integral_le_of_norm_le (f := AdmissibleShortMinusSpatialOscillatory.wave χ T Δ Y₁ Y₂ s X m v) (hp.mul_const (A*ShortSmallTail.kernel v))
      (Eventually.of_forall (fun u => by
        rw [AdmissibleShortMinusSpatialOscillatory.norm_wave]
        exact hAb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u))
    rw [integral_mul_const] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right hpm (by unfold ShortSmallTail.kernel;positivity)).trans_eq (by ring))
  have hb (v : ℝ) : ‖TriplePhaseIntegral.integral 1 (X*Real.sinh v) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)+
      TriplePhaseIntegral.integral (-1) (X*Real.sinh v) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤(2*P*A)*ShortSmallTail.kernel v :=
    (norm_add_le _ _).trans ((add_le_add (hs 1 v) (hs (-1) v)).trans_eq (by ring))
  have hi := norm_integral_le_of_norm_le (ShortSmallTail.integrable_kernel.const_mul (2*P*A)) (Eventually.of_forall hb)
  rw [integral_const_mul] at hi
  have hmass : (∫ v : ℝ, ShortSmallTail.kernel v)≤M := by dsimp [M];linarith [le_abs_self (∫ v : ℝ, ShortSmallTail.kernel v)]
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  rw [AdmissibleShortMinusSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX m,norm_mul]
  have hn : ‖(Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)‖=Δ*T/(2*Real.pi) := by
    simp [Complex.norm_real,abs_of_pos hΔ0,abs_of_pos hT0,abs_of_pos Real.pi_pos]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0≤Δ*T/(2*Real.pi))).trans_eq (by ring)

/-- The actual all-frequency unit Fourier bound joins the small- and large-spatial-parameter regimes. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (m : Fin 3 → ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X →
      ‖𝓕 (AdmissibleShortMinusSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤
        C*Δ*T*min 1 (X^(-1:ℝ)) := by
  obtain ⟨A,hA,hAb⟩ := exists_large_bound
  obtain ⟨B,hB,hBb⟩ := exists_trivial_bound
  refine ⟨A+B,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX
  have hΔ0 : 0<Δ := by linarith
  have hT0 : 0<T := by linarith
  by_cases hlarge : 1≤X
  · rw [min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hlarge (by norm_num))]
    have hb := hAb χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX
    rw [Real.rpow_neg_one,←div_eq_mul_inv]
    exact hb.trans (by gcongr;linarith)
  · rw [min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX (le_of_not_ge hlarge) (by norm_num)),mul_one]
    exact (hBb χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX).trans (by gcongr;linarith)

end DirichletWeylBound.AdmissibleShortMinusSpatialUnit
