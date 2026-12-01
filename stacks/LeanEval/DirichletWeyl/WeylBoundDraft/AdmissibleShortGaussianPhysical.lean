module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianPath

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianPhysical
open AdmissibleShortGaussianAmplitude AdmissibleShortGaussianParameters AdmissibleShortGaussianPath

lemma norm_zero_parameter_jet (F : ℝ → Param → ℂ) (p : Param) (u : ℝ) (J : ℕ) :
    ‖iteratedFDeriv ℝ J (fun u => iteratedFDeriv ℝ 0 (F u) p) u‖ =
      ‖iteratedFDeriv ℝ J (fun u => F u p) u‖ := by
  exact (continuousMultilinearCurryFin0 ℝ Param ℂ).symm.norm_iteratedFDeriv_comp_left
    (fun u => F u p) u J

/-- The genuine corrected Gaussian packet along the actual cosh and Delta-scaled spectral path. -/
def physical {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ X : ℝ) (a : Fin 3 → ℝ) (v : ℝ) : ℂ :=
  AdmissibleShortGaussianBound.packet χ j l m σ s T Δ b Y₁ Y₂ (Real.log (X*Real.cosh v))
    (parameters v a (Δ*v))

lemma contDiff_physical {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ : ℝ) {s T Δ b X : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T)
    (hb : |b| ≤ T) (hX : 0<X) (Y₁ Y₂ : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (physical χ j l m σ s T Δ b Y₁ Y₂ X a) := by
  have hu : ContDiff ℝ ∞ (fun v => Real.log (X*Real.cosh v)) :=
    (contDiff_const.mul Real.contDiff_cosh).log (fun v => (mul_pos hX (Real.cosh_pos v)).ne')
  have hp : ContDiff ℝ ∞ (fun v => parameters v a (Δ*v)) := by
    have he : (fun v => parameters v a (Δ*v))=(fun v => v • velocity Δ+parameters 0 a 0) :=
      funext (fun v => parameters_affine Δ v a)
    rw [he]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hc := (AdmissibleShortGaussianBound.contDiff_packet χ j l m σ hs hΔ hDT hb Y₁ Y₂).comp (hu.prodMk hp)
  change ContDiff ℝ ∞ (fun v => AdmissibleShortGaussianBound.packet χ j l m σ s T Δ b Y₁ Y₂
    (Real.log (X*Real.cosh v)) (parameters v a (Δ*v)))
  simpa only [Function.comp_def] using hc

/-- Physical v-differentiation retains the sharp spatial saving and arbitrary Delta*v decay.
The only derivative cost is one explicit factor Delta. -/
theorem exists_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M j l m : ℕ) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b Y₁ Y₂ X : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 1 ≤ X → a∈A →
      ∀ v∈Icc v₀ v₁,
      ‖physical χ j l m σ s T Δ b Y₁ Y₂ X a v‖ ≤ C*X^(-3/2 : ℝ)/(1+Δ*|v|)^M ∧
      ‖deriv (physical χ j l m σ s T Δ b Y₁ Y₂ X a) v‖ ≤ C*Δ*X^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
  obtain ⟨C₀,hC₀,h₀⟩ := AdmissibleShortGaussianParameters.exists_bound v₀ v₁ hA M 0 0 j l m
  obtain ⟨C₁,hC₁,h₁⟩ := AdmissibleShortGaussianParameters.exists_bound v₀ v₁ hA M 1 0 j l m
  obtain ⟨C₂,hC₂,h₂⟩ := AdmissibleShortGaussianParameters.exists_bound v₀ v₁ hA M 0 1 j l m
  refine ⟨C₀+C₁+2*C₂,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ X a hσ hs hΔ hDT hbt hX ha v hv
  have hΔ0 : 0<Δ := by linarith
  have hX0 : 0<X := by linarith
  have hDT' : Δ ≤ T := by nlinarith
  have hXc : 1 ≤ X*Real.cosh v := hX.trans (cosh_scale_ge hX0.le v)
  have hrpow : (X*Real.cosh v)^(-3/2 : ℝ) ≤ X^(-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hX0 (cosh_scale_ge hX0.le v) (by norm_num)
  let F := AdmissibleShortGaussianBound.packet χ j l m σ s T Δ b Y₁ Y₂
  let p := parameters v a (Δ*v)
  let u := Real.log (X*Real.cosh v)
  have hb₀ := h₀ χ σ s T Δ b Y₁ Y₂ v (Δ*v) a hσ hs hΔ hDT hbt hv ha (X*Real.cosh v) hXc
  have hb₁ := h₁ χ σ s T Δ b Y₁ Y₂ v (Δ*v) a hσ hs hΔ hDT hbt hv ha (X*Real.cosh v) hXc
  have hb₂ := h₂ χ σ s T Δ b Y₁ Y₂ v (Δ*v) a hσ hs hΔ hDT hbt hv ha (X*Real.cosh v) hXc
  simp only [norm_iteratedFDeriv_zero,abs_mul,abs_of_pos hΔ0] at hb₀ hb₂
  rw [norm_zero_parameter_jet] at hb₁
  simp only [norm_iteratedFDeriv_one,abs_mul,abs_of_pos hΔ0] at hb₁ hb₂
  have hb₁' : ‖fderiv ℝ (fun u => F u p) u‖ ≤ C₁*X^(-3/2 : ℝ)/(1+Δ*|v|)^M :=
    hb₁.trans (by gcongr)
  have hb₂' : ‖fderiv ℝ (F u) p‖ ≤ C₂*X^(-3/2 : ℝ)/(1+Δ*|v|)^M :=
    hb₂.trans (by gcongr)
  constructor
  · exact hb₀.trans (by gcongr; linarith)
  · have hF := AdmissibleShortGaussianBound.contDiff_packet χ j l m σ hs hΔ hDT' hbt.le Y₁ Y₂
    have h := ProductDerivativeBound.norm_deriv_comp_le
      (hF.differentiable (by simp) (u,p)) (hasDerivAt_log_cosh hX0 v) (hasDerivAt_parameters Δ v a)
    change ‖deriv (physical χ j l m σ s T Δ b Y₁ Y₂ X a) v‖ ≤ _ at h
    apply h.trans
    calc
      _ ≤ (C₁*X^(-3/2 : ℝ)/(1+Δ*|v|)^M)*1+
          (C₂*X^(-3/2 : ℝ)/(1+Δ*|v|)^M)*(2*Δ) :=
        add_le_add (mul_le_mul hb₁' (abs_sinh_div_cosh_le v) (abs_nonneg _) (by positivity))
          (mul_le_mul hb₂' (norm_velocity hΔ) (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        have hxp : 0 < X^(-3/2 : ℝ) := Real.rpow_pos_of_pos hX0 _
        have hd : 0 < (1+Δ*|v|)^M := by positivity
        apply (le_div_iff₀ hd).mpr
        field_simp
        nlinarith

end DirichletWeylBound.AdmissibleShortGaussianPhysical
