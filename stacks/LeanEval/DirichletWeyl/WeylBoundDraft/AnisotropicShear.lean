module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicHExchange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicShear
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin PhaseIntegralShear

/-- A shear fixes y, so its original restricted measure is preserved exactly. -/
def equivalence (r : ℝ) : (ℝ×Space) ≃ᵐ (ℝ×Space) where
  toFun p := (p.1,translate p.2 (r*p.1))
  invFun p := (p.1,translate p.2 (-r*p.1))
  left_inv := by intro p;ext <;> simp [translate_translate]
  right_inv := by intro p;ext <;> simp [translate_translate]
  measurable_toFun := by
    change Measurable (fun p : ℝ×Space => (p.1,translate p.2 (r*p.1)))
    unfold translate
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ×Space => (p.1,translate p.2 (-r*p.1)))
    unfold translate
    fun_prop

lemma measurePreserving_equivalence (U r : ℝ) : MeasurePreserving (equivalence r)
    ((volume.restrict (Icc (-U) U)).prod (volume : Measure Space))
    ((volume.restrict (Icc (-U) U)).prod (volume : Measure Space)) := by
  have h := (MeasurePreserving.id (volume.restrict (Icc (-U) U))).skew_product
    (μc := (volume : Measure Space)) (μd := volume)
    (g:=fun y (t : Space) => translate t (r*y)) (by unfold translate;fun_prop) ?_
  · exact h
  · filter_upwards [] with y
    exact (measurePreserving_add_right (volume : Measure Space) ((r*y) • direction)).map_eq

/-- The actual transverse spectrum obtained by retaining the extra y integral. -/
def spectrum (K : Space → ℝ → ℂ) (V U : ℝ) (t : Space) : ℂ :=
  (V:ℂ)⁻¹*∫y in Icc (-U) U,K (translate t (-y)) y

lemma integrable_spectrum (K : Space → ℝ → ℂ) (H : Space → ℂ) (V U : ℝ)
    (hi : Integrable (fun p : Space×ℝ => K p.1 p.2*H (translate p.1 p.2)) (AnisotropicHExchange.measure U)) :
    Integrable (fun t : Space => spectrum K V U t*H t) := by
  let R : ℝ×Space → ℂ := fun p => K p.2 p.1*H (translate p.2 p.1)
  let L : ℝ×Space → ℂ := fun p => K (translate p.2 (-p.1)) p.1*H p.2
  have hR : Integrable R ((volume.restrict (Icc (-U) U)).prod volume) := hi.swap
  have he : R ∘ equivalence (-1)=L := by
    funext p
    simp [R,L,equivalence,translate_translate]
  have hL : Integrable L ((volume.restrict (Icc (-U) U)).prod volume) := by
    rw [←he]
    exact (measurePreserving_equivalence U (-1)).integrable_comp_of_integrable hR
  have h := hL.integral_prod_right.const_mul (V:ℂ)⁻¹
  simpa only [spectrum,L,integral_mul_const,mul_assoc] using h

/-- Exact finite-y shear/Fubini exchange. Its integrability premise concerns the actual
product and is discharged by the transverse-envelope nonprincipal estimate. -/
theorem integral_spectrum (K : Space → ℝ → ℂ) (H : Space → ℂ) (V U : ℝ)
    (hi : Integrable (fun p : Space×ℝ => K p.1 p.2*H (translate p.1 p.2)) (AnisotropicHExchange.measure U)) :
    (∫t : Space,spectrum K V U t*H t)=(V:ℂ)⁻¹*
      ∫p : Space×ℝ,K p.1 p.2*H (translate p.1 p.2) ∂AnisotropicHExchange.measure U := by
  let R : ℝ×Space → ℂ := fun p => K p.2 p.1*H (translate p.2 p.1)
  let L : ℝ×Space → ℂ := fun p => K (translate p.2 (-p.1)) p.1*H p.2
  have hR : Integrable R ((volume.restrict (Icc (-U) U)).prod volume) := hi.swap
  have he : R ∘ equivalence (-1)=L := by
    funext p
    simp [R,L,equivalence,translate_translate]
  have hL : Integrable L ((volume.restrict (Icc (-U) U)).prod volume) := by
    rw [←he]
    exact (measurePreserving_equivalence U (-1)).integrable_comp_of_integrable hR
  have hint : (∫p : ℝ×Space,L p ∂(volume.restrict (Icc (-U) U)).prod volume)=
      ∫p : ℝ×Space,R p ∂(volume.restrict (Icc (-U) U)).prod volume := by
    rw [←he]
    exact (measurePreserving_equivalence U (-1)).integral_comp' R
  calc
    _ = (V:ℂ)⁻¹*∫t : Space,∫y in Icc (-U) U,L (y,t) := by
      simp only [spectrum,L,integral_mul_const,integral_const_mul,mul_assoc]
    _ = (V:ℂ)⁻¹*∫p : ℝ×Space,L p ∂(volume.restrict (Icc (-U) U)).prod volume := by
      rw [integral_prod_symm _ hL]
    _ = (V:ℂ)⁻¹*∫p : ℝ×Space,R p ∂(volume.restrict (Icc (-U) U)).prod volume := by rw [hint]
    _ = _ := by rw [←integral_prod_swap];rfl

end DirichletWeylBound.AnisotropicShear
