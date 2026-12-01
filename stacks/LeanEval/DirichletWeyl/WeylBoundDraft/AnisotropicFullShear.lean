module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicShear

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicFullShear
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin PhaseIntegralShear

/-- The exact shear preserves the full Lebesgue product measure. -/
lemma measurePreserving_equivalence (r : ℝ) : MeasurePreserving (AnisotropicShear.equivalence r)
    ((volume : Measure ℝ).prod (volume : Measure Space))
    ((volume : Measure ℝ).prod (volume : Measure Space)) := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (μc := (volume : Measure Space)) (μd := volume)
    (g:=fun y (t : Space) => translate t (r*y)) (by unfold translate;fun_prop) ?_
  · exact h
  · filter_upwards [] with y
    exact (measurePreserving_add_right (volume : Measure Space) ((r*y) • direction)).map_eq

/-- The actual transverse spectrum obtained by retaining the extra y integral. -/
def spectrum (K : Space → ℝ → ℂ) (V : ℝ) (t : Space) : ℂ :=
  (V:ℂ)⁻¹*∫y : ℝ,K (translate t (-y)) y

lemma integrable_spectrum (K : Space → ℝ → ℂ) (H : Space → ℂ) (V : ℝ)
    (hi : Integrable (fun p : Space×ℝ => K p.1 p.2*H (translate p.1 p.2))) :
    Integrable (fun t : Space => spectrum K V t*H t) := by
  let R : ℝ×Space → ℂ := fun p => K p.2 p.1*H (translate p.2 p.1)
  let L : ℝ×Space → ℂ := fun p => K (translate p.2 (-p.1)) p.1*H p.2
  have hR : Integrable R ((volume : Measure ℝ).prod volume) := hi.swap
  have he : R ∘ AnisotropicShear.equivalence (-1)=L := by
    funext p
    simp [R,L,AnisotropicShear.equivalence,translate_translate]
  have hL : Integrable L ((volume : Measure ℝ).prod volume) := by
    rw [←he]
    exact (measurePreserving_equivalence (-1)).integrable_comp_of_integrable hR
  have h := hL.integral_prod_right.const_mul (V:ℂ)⁻¹
  simpa only [spectrum,L,integral_mul_const,mul_assoc] using h

/-- Exact untruncated shear/Fubini exchange. Its integrability premise concerns the actual
product and is discharged by the transverse-envelope nonprincipal estimate. -/
theorem integral_spectrum (K : Space → ℝ → ℂ) (H : Space → ℂ) (V : ℝ)
    (hi : Integrable (fun p : Space×ℝ => K p.1 p.2*H (translate p.1 p.2))) :
    (∫t : Space,spectrum K V t*H t)=(V:ℂ)⁻¹*
      ∫p : Space×ℝ,K p.1 p.2*H (translate p.1 p.2) := by
  let R : ℝ×Space → ℂ := fun p => K p.2 p.1*H (translate p.2 p.1)
  let L : ℝ×Space → ℂ := fun p => K (translate p.2 (-p.1)) p.1*H p.2
  have hR : Integrable R ((volume : Measure ℝ).prod volume) := hi.swap
  have he : R ∘ AnisotropicShear.equivalence (-1)=L := by
    funext p
    simp [R,L,AnisotropicShear.equivalence,translate_translate]
  have hL : Integrable L ((volume : Measure ℝ).prod volume) := by
    rw [←he]
    exact (measurePreserving_equivalence (-1)).integrable_comp_of_integrable hR
  have hint : (∫p : ℝ×Space,L p ∂(volume : Measure ℝ).prod volume)=
      ∫p : ℝ×Space,R p ∂(volume : Measure ℝ).prod volume := by
    rw [←he]
    exact (measurePreserving_equivalence (-1)).integral_comp' R
  calc
    _ = (V:ℂ)⁻¹*∫t : Space,∫y : ℝ,L (y,t) := by
      simp only [spectrum,L,integral_mul_const,integral_const_mul,mul_assoc]
    _ = (V:ℂ)⁻¹*∫p : ℝ×Space,L p ∂(volume : Measure ℝ).prod volume := by
      rw [integral_prod_symm _ hL]
    _ = (V:ℂ)⁻¹*∫p : ℝ×Space,R p ∂(volume : Measure ℝ).prod volume := by rw [hint]
    _ = _ := by rw [←integral_prod_swap];rfl

end DirichletWeylBound.AnisotropicFullShear
