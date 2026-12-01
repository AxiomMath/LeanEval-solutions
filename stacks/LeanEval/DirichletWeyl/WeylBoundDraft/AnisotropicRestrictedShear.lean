module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicShear

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicRestrictedShear
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin PhaseIntegralShear

/-- The original shear preserves product measure for any scalar-frequency measure. -/
lemma measurePreserving_equivalence (ν : Measure ℝ) [SFinite ν] (r : ℝ) :
    MeasurePreserving (AnisotropicShear.equivalence r)
      (ν.prod (volume : Measure Space)) (ν.prod volume) := by
  have h := (MeasurePreserving.id ν).skew_product
    (μc := (volume : Measure Space)) (μd := volume)
    (g:=fun y (t : Space) => translate t (r*y)) (by unfold translate;fun_prop) ?_
  · exact h
  · filter_upwards [] with y
    exact (measurePreserving_add_right (volume : Measure Space) ((r*y) • direction)).map_eq

/-- Exact scalar-measure spectrum; restricted Lebesgue measure gives the literal tail. -/
def spectrum (ν : Measure ℝ) (K : Space → ℝ → ℂ) (t : Space) : ℂ :=
  ∫y : ℝ,K (translate t (-y)) y ∂ν

/-- Shear and Fubini preserve absolute mass before the scalar integral is taken.
The conclusion controls the true spectrum, including a hard spectral tail. -/
theorem integrable_mass (ν : Measure ℝ) [SFinite ν] (K : Space → ℝ → ℂ)
    (hi : Integrable (fun p : Space×ℝ => K p.1 p.2) (volume.prod ν)) :
    Integrable (spectrum ν K) ∧
    (∫t : Space,‖spectrum ν K t‖)≤∫p : Space×ℝ,‖K p.1 p.2‖ ∂volume.prod ν := by
  let R : ℝ×Space → ℂ := fun p => K p.2 p.1
  let L : ℝ×Space → ℂ := fun p => K (translate p.2 (-p.1)) p.1
  have hR : Integrable R (ν.prod volume) := hi.swap
  have he : R ∘ AnisotropicShear.equivalence (-1)=L := by
    funext p
    simp [R,L,AnisotropicShear.equivalence]
  have hL : Integrable L (ν.prod volume) := by
    rw [←he]
    exact (measurePreserving_equivalence ν (-1)).integrable_comp_of_integrable hR
  have hspec : Integrable (spectrum ν K) := hL.integral_prod_right
  refine ⟨hspec,?_⟩
  calc
    _ ≤ ∫t : Space,∫y : ℝ,‖L (y,t)‖ ∂ν :=
      integral_mono hspec.norm hL.norm.integral_prod_right (fun t=>norm_integral_le_integral_norm _)
    _ = ∫p : ℝ×Space,‖L p‖ ∂ν.prod volume := (integral_prod_symm _ hL.norm).symm
    _ = ∫p : ℝ×Space,‖R p‖ ∂ν.prod volume := by
      have hn : (fun p=>‖L p‖)=(fun p=>‖R p‖) ∘ AnisotropicShear.equivalence (-1) := by rw [←he];rfl
      rw [hn]
      exact (measurePreserving_equivalence ν (-1)).integral_comp' (fun p : ℝ×Space => ‖R p‖)
    _ = _ := integral_prod_swap (fun p : Space×ℝ => ‖K p.1 p.2‖)

end DirichletWeylBound.AnisotropicRestrictedShear
