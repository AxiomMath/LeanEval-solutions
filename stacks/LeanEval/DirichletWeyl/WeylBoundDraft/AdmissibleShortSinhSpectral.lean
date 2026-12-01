module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSinhSpectralBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCoshRepresentation
public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusBesselTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology
namespace DirichletWeylBound.AdmissibleShortSinhSpectral
open AdmissibleShortCoshRepresentation (density continuous_density integrable_density exists_density_bound)
open BesselSinhSpectralBound

/-- Literal original short MINUS integrand, with both original GL₂ weights. -/
def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x t : ℝ) : ℂ :=
  MinusBesselTransform.integrand (fun u => AdmissibleShortTest.test T Δ (u : ℂ)) x t*
    GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂

/-- The full-real short MINUS normalization requested by the original spectral formula. -/
def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x : ℝ) : ℂ :=
  (2/(Real.pi : ℂ))*∫ t : ℝ, integrand χ T Δ y₁ y₂ x t

lemma integrand_eq_density {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x t : ℝ) :
    integrand χ T Δ y₁ y₂ x t=density χ T Δ y₁ y₂ t*
      (BesselK.K (I*(2*t : ℝ)) x*(Real.sinh (Real.pi*t) : ℂ)) := by
  unfold integrand density MinusBesselTransform.integrand
  ring

lemma integrable_weighted_density {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    Integrable (fun t : ℝ => ‖density χ T Δ y₁ y₂ t‖*(1+|t|)) := by
  obtain ⟨C,hC,hc⟩ := exists_density_bound
  obtain ⟨M,hM,hm⟩ := AdmissibleShortTest.exists_weighted_moment 2
  have hi := ((hm T Δ hΔ hDT).1).const_mul C
  have hcd := continuous_density χ T Δ hy₁ hy₂
  apply hi.mono' (by fun_prop : Continuous (fun t : ℝ => ‖density χ T Δ y₁ y₂ t‖*(1+|t|))).aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (C*((1+|t|)*‖AdmissibleShortTest.test T Δ (t : ℂ)‖))*(1+|t|) :=
      mul_le_mul_of_nonneg_right (hc χ T Δ y₁ y₂ t hy₁ hy₂) (by positivity)
    _ = _ := by ring

lemma integrable_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x θ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) (hθ : 0≤θ) (hθ' : θ≤Real.pi/2) :
    Integrable (fun t : ℝ => density χ T Δ y₁ y₂ t*multiplier θ x t) := by
  apply ((integrable_weighted_density χ hΔ hDT hy₁ hy₂).const_mul (boundConstant x)).mono'
    ((continuous_density χ T Δ hy₁ hy₂).mul (continuous_multiplier hx θ)).aestronglyMeasurable
  filter_upwards [] with t
  change ‖density χ T Δ y₁ y₂ t*multiplier θ x t‖≤_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_multiplier_le hx hθ hθ' t) (norm_nonneg _)).trans_eq (by ring)

lemma integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    Integrable (integrand χ T Δ y₁ y₂ x) := by
  have h := integrable_spectral χ hΔ hDT hy₁ hy₂ hx (by positivity : (0 : ℝ)≤Real.pi/2) le_rfl
  apply h.congr
  filter_upwards [] with t
  rw [multiplier_boundary,integrand_eq_density]

lemma tendsto_spectral {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    Tendsto (fun θ : ℝ => ∫ t : ℝ, density χ T Δ y₁ y₂ t*multiplier θ x t)
      (𝓝[<] (Real.pi/2)) (𝓝 (∫ t : ℝ, integrand χ T Δ y₁ y₂ x t)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => boundConstant x*(‖density χ T Δ y₁ y₂ t‖*(1+|t|)))
  · filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by positivity : (0 : ℝ)<Real.pi/2)).filter_mono nhdsWithin_le_nhds] with θ hθ hθ0
    exact (integrable_spectral χ hΔ hDT hy₁ hy₂ hx hθ0.le hθ.le).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by positivity : (0 : ℝ)<Real.pi/2)).filter_mono nhdsWithin_le_nhds] with θ hθ hθ0
    exact Eventually.of_forall (fun t => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_multiplier_le hx hθ0.le hθ.le t) (norm_nonneg _)).trans_eq (by ring))
  · exact (integrable_weighted_density χ hΔ hDT hy₁ hy₂).const_mul (boundConstant x)
  · exact Eventually.of_forall (fun t => by rw [integrand_eq_density]; exact (tendsto_multiplier x t).const_mul _)

end DirichletWeylBound.AdmissibleShortSinhSpectral
