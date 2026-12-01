module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalHyperbolicCoordinates
open Complex UpperHalfPlane MeasureTheory PoincareUnfolding

/-- Exact image of the entire upper half-plane in Cartesian coordinates. -/
theorem coe_univ : UpperHalfPlane.coe '' (Set.univ : Set ℍ) =
    Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioi (0:ℝ)) := by
  ext z
  constructor
  · rintro ⟨w,_,rfl⟩
    exact ⟨Set.mem_univ _,w.im_pos⟩
  · intro hz
    exact ⟨⟨z,hz.2⟩,Set.mem_univ _,rfl⟩

/-- The genuine integrability statement needed for Fubini in unrestricted x coordinates. -/
theorem integrable_coordinates (f : ℍ → ℂ) (hf : Integrable f) :
    Integrable (fun p : ℝ × ℝ => complexLift f (⟨p.1,p.2⟩:ℂ))
      (volume.prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
  have hi := (hyperbolic_integrableOn_iff f Set.univ MeasurableSet.univ).mp
    (show IntegrableOn f Set.univ from by simpa using hf)
  rw [coe_univ] at hi
  have hp : IntegrableOn (fun p : ℝ × ℝ => complexLift f (⟨p.1,p.2⟩ : ℂ))
      (Set.univ ×ˢ Set.Ioi (0:ℝ)) := by
    have h := (Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (f := complexLift f) (s := Set.univ ×ˢ Set.Ioi (0:ℝ))).mp
    apply h
    simpa only [MeasurableEquiv.image_symm] using hi
  simpa only [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.restrict_univ] using hp

/-- Full genuine dx dy / y² identity, with no continuity requirement on the integrable input. -/
theorem integral_coordinates (f : ℍ → ℂ) (hf : Integrable f) :
    (∫ z : ℍ, f z) = ∫ y in Set.Ioi (0:ℝ), ∫ x : ℝ, complexLift f (⟨x,y⟩:ℂ) := by
  have h := hyperbolic_setIntegral f Set.univ MeasurableSet.univ
  rw [setIntegral_univ, coe_univ] at h
  rw [h]
  have he := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (complexLift f)
    (Set.univ ×ˢ Set.Ioi (0:ℝ))
  rw [MeasurableEquiv.image_symm] at he
  rw [he]
  change (∫ p : ℝ × ℝ in Set.univ ×ˢ Set.Ioi (0:ℝ),
    complexLift f (⟨p.1,p.2⟩:ℂ)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact integral_prod_symm _ (integrable_coordinates f hf)

end DirichletWeylBound.OriginalHyperbolicCoordinates
