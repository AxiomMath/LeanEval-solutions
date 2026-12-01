module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSpatialOscillatory
open Complex MeasureTheory Set Filter CoupledPoissonWeight TriplePhaseIntegral
open scoped ContDiff Topology

def wave {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ)
    (m : Fin 3 → ℝ) (v : ℝ) (u : Space) : ℂ :=
  Complex.exp (I*(2*Real.pi:ℝ)*(TriplePhaseGeometry.phase (s*(X*Real.cosh v)) m u : ℂ))*
    AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u

lemma wave_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ)
    (m : Fin 3 → ℝ) (v : ℝ) :
    (∫ u : Space, wave χ T Δ Y₁ Y₂ s X m v u) =
      integral s (X*Real.cosh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) := by
  simp only [wave,TriplePhaseIntegral.integral,div_one]

lemma norm_wave {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ)
    (m : Fin 3 → ℝ) (v : ℝ) (u : Space) :
    ‖wave χ T Δ Y₁ Y₂ s X m v u‖ = ‖AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u‖ := by
  rw [wave,norm_mul,Complex.norm_exp]
  simp

lemma continuous_wave {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (s X : ℝ) (m : Fin 3 → ℝ) :
    Continuous (fun p : Space × ℝ => wave χ T Δ Y₁ Y₂ s X m p.2 p.1) := by
  apply Continuous.mul _ (AdmissibleShortSpatialAmplitude.continuous_joint χ hΔ hDT hY₁ hY₂)
  have h : Continuous (fun p : Space × ℝ => TriplePhaseGeometry.phase (s*(X*Real.cosh p.2)) m p.1) := by
    unfold TriplePhaseGeometry.phase TriplePhaseGeometry.height
    fun_prop
  exact (continuous_const.mul (Complex.continuous_ofReal.comp h)).cexp

lemma exists_amplitude_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ → ∀ u : Space,
        ‖AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u‖ ≤
          |DyadicRescale.profile u| *(C*ShortSmallTail.kernel v) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortCoshAmplitude.exists_amplitude_schwartz 2 0
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u
  rw [AdmissibleShortSpatialAmplitude.amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [iteratedDeriv_zero,pow_zero,mul_one,ShortSmallTail.kernel,div_eq_mul_inv,one_mul] using
    hb χ T Δ (Y₁*AdmissibleShortSpatialAmplitude.coordinate 0 u)
      (Y₂*(AdmissibleShortSpatialAmplitude.coordinate 1 u*AdmissibleShortSpatialAmplitude.coordinate 2 u)) v
      hΔ hDT (mul_pos hY₁ (AdmissibleShortSpatialAmplitude.coordinate_pos 0 u))
      (mul_pos hY₂ (mul_pos (AdmissibleShortSpatialAmplitude.coordinate_pos 1 u) (AdmissibleShortSpatialAmplitude.coordinate_pos 2 u)))

/-- True absolute integrability in spatial and cosh variables, before interchanging them. -/
lemma integrable_wave {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (s X : ℝ) (m : Fin 3 → ℝ) :
    Integrable (fun p : Space × ℝ => wave χ T Δ Y₁ Y₂ s X m p.2 p.1) := by
  obtain ⟨C,hC,hb⟩ := exists_amplitude_bound
  have hi : Integrable (fun u : Space => |DyadicRescale.profile u|) :=
    (DyadicRescale.contDiff_profile.continuous.integrable_of_hasCompactSupport DyadicRescale.compact_profile).abs
  apply (hi.mul_prod (ShortSmallTail.integrable_kernel.const_mul C)).mono'
    (continuous_wave χ hΔ hDT hY₁ hY₂ s X m).aestronglyMeasurable
  filter_upwards [] with p
  rw [norm_wave]
  exact hb χ T Δ Y₁ Y₂ p.2 hΔ hDT hY₁ hY₂ p.1

lemma integral_swap {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (X : ℝ) (m : Fin 3 → ℝ) :
    (∫ u : Space, ∫ v : ℝ, wave χ T Δ Y₁ Y₂ 1 X m v u + wave χ T Δ Y₁ Y₂ (-1) X m v u) =
      ∫ v : ℝ, integral 1 (X*Real.cosh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) +
        integral (-1) (X*Real.cosh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) := by
  rw [integral_integral_swap ((integrable_wave χ hΔ hDT hY₁ hY₂ 1 X m).add
    (integrable_wave χ hΔ hDT hY₁ hY₂ (-1) X m))]
  apply integral_congr_ae
  filter_upwards [] with v
  have hi (s : ℝ) : Integrable (wave χ T Δ Y₁ Y₂ s X m v) := by
    have h := TriplePhaseIntegral.integrable_integrand s (X*Real.cosh v) 1 m
      (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
      (AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v)
    change Integrable (fun u : Space => Complex.exp (I*(2*Real.pi:ℝ)*
      (TriplePhaseGeometry.phase (s*(X*Real.cosh v)) m u : ℂ))*
        AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u)
    simpa only [div_one] using h
  rw [integral_add (hi 1) (hi (-1)),wave_eq,wave_eq]

end DirichletWeylBound.AdmissibleShortSpatialOscillatory
