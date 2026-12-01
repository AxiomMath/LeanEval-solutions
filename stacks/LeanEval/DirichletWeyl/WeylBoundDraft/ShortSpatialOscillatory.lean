module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSpatialSlices
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortSpatialOscillatory
open Complex MeasureTheory Set Filter CoupledPoissonWeight TriplePhaseIntegral
open scoped ContDiff Topology

def wave {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ)
    (m : Fin 3 → ℝ) (v : ℝ) (u : Space) : ℂ :=
  Complex.exp (I*(2*Real.pi:ℝ)*(TriplePhaseGeometry.phase (s*(X*Real.cosh v)) m u : ℂ))*
    ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u

lemma wave_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ)
    (m : Fin 3 → ℝ) (v : ℝ) :
    (∫ u : Space, wave χ T Δ Y₁ Y₂ s X m v u) =
      integral s (X*Real.cosh v) 1 m (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) := by
  simp only [wave,TriplePhaseIntegral.integral,div_one]

lemma norm_wave {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ)
    (m : Fin 3 → ℝ) (v : ℝ) (u : Space) :
    ‖wave χ T Δ Y₁ Y₂ s X m v u‖ = ‖ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u‖ := by
  rw [wave,norm_mul,Complex.norm_exp]
  simp

lemma continuous_wave {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (s X : ℝ) (m : Fin 3 → ℝ) :
    Continuous (fun p : Space × ℝ => wave χ T Δ Y₁ Y₂ s X m p.2 p.1) := by
  apply Continuous.mul _ (ShortSpatialAmplitude.continuous_joint χ hΔ hDT hY₁ hY₂)
  have h : Continuous (fun p : Space × ℝ => TriplePhaseGeometry.phase (s*(X*Real.cosh p.2)) m p.1) := by
    unfold TriplePhaseGeometry.phase TriplePhaseGeometry.height
    fun_prop
  exact (continuous_const.mul (Complex.continuous_ofReal.comp h)).cexp

lemma exists_amplitude_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ → ∀ u : Space,
        ‖ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u‖ ≤
          |DyadicRescale.profile u| *(C*ShortSmallTail.kernel v) := by
  obtain ⟨C,hC,hb⟩ := ShortCoshAmplitude.exists_amplitude_schwartz 2 0
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u
  rw [ShortSpatialAmplitude.amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [iteratedDeriv_zero,pow_zero,mul_one,ShortSmallTail.kernel,div_eq_mul_inv,one_mul] using
    hb χ T Δ (Y₁*ShortSpatialAmplitude.coordinate 0 u)
      (Y₂*(ShortSpatialAmplitude.coordinate 1 u*ShortSpatialAmplitude.coordinate 2 u)) v
      hΔ hDT (mul_pos hY₁ (ShortSpatialAmplitude.coordinate_pos 0 u))
      (mul_pos hY₂ (mul_pos (ShortSpatialAmplitude.coordinate_pos 1 u) (ShortSpatialAmplitude.coordinate_pos 2 u)))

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
      ∫ v : ℝ, integral 1 (X*Real.cosh v) 1 m (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) +
        integral (-1) (X*Real.cosh v) 1 m (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) := by
  rw [integral_integral_swap ((integrable_wave χ hΔ hDT hY₁ hY₂ 1 X m).add
    (integrable_wave χ hΔ hDT hY₁ hY₂ (-1) X m))]
  apply integral_congr_ae
  filter_upwards [] with v
  have hi (s : ℝ) : Integrable (wave χ T Δ Y₁ Y₂ s X m v) := by
    have h := TriplePhaseIntegral.integrable_integrand s (X*Real.cosh v) 1 m
      (ShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
      (ShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v)
    change Integrable (fun u : Space => Complex.exp (I*(2*Real.pi:ℝ)*
      (TriplePhaseGeometry.phase (s*(X*Real.cosh v)) m u : ℂ))*
        ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u)
    simpa only [div_one] using h
  rw [integral_add (hi 1) (hi (-1)),wave_eq,wave_eq]

/-- The actual signed short amplitude now satisfies genuine spatial integration by parts. -/
theorem exists_signed_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ) (m : Fin 3 → ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ → s^2=1 → 0 < X → s*m 0 ≤ 0 → ∀ v : ℝ,
      ‖integral s (X*Real.cosh v) 1 m (ShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖ ≤
        C*ShortSmallTail.kernel v*(1/X)^N := by
  obtain ⟨A,hA,hAb⟩ := ShortSpatialSlices.exists_slice_bound N
  obtain ⟨D,hD,hDb⟩ := TriplePhaseIntegral.exists_nonstationary_bound N
  refine ⟨D*A,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX hm v
  have hc : 0 < X*Real.cosh v := mul_pos hX (Real.cosh_pos v)
  have h := hDb s (X*Real.cosh v) 1 m hs hc one_ne_zero hm _
    (ShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
    (ShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v)
    (A/(1+|v|)^2) (by positivity)
    (hAb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂)
  apply h.trans
  rw [abs_one]
  have he : 1/(2*Real.pi*(X*Real.cosh v)) ≤ 1/X := by
    apply one_div_le_one_div_of_le hX
    nlinarith [Real.one_le_cosh v,Real.pi_gt_three]
  calc
    _ ≤ D*(A/(1+|v|)^2)*(1/X)^N := by gcongr
    _ = _ := by unfold ShortSmallTail.kernel; ring

end DirichletWeylBound.ShortSpatialOscillatory
