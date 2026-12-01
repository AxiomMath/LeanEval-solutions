module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HorocycleFundamentalDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HorocycleIntegral
open UpperHalfPlane Complex MeasureTheory Set PoincareUnfolding HorocycleFundamentalDomain

lemma coe_strip (L : ℝ) : UpperHalfPlane.coe '' strip L =
    Complex.measurableEquivRealProd ⁻¹' (Ico (0:ℝ) L ×ˢ Ioi (0:ℝ)) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨hw,w.im_pos⟩
  · intro hz
    exact ⟨⟨z,hz.2⟩,hz.1,rfl⟩

lemma integrable_coordinates (L : ℝ) (f : ℍ → ℂ) (hf : IntegrableOn f (strip L)) :
    Integrable (fun p : ℝ×ℝ => complexLift f (⟨p.1,p.2⟩:ℂ))
      ((volume.restrict (Ico (0:ℝ) L)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hi := (hyperbolic_integrableOn_iff f (strip L) (measurable_strip L)).mp hf
  rw [coe_strip] at hi
  have hp : IntegrableOn (fun p : ℝ×ℝ => complexLift f (⟨p.1,p.2⟩:ℂ))
      (Ico (0:ℝ) L ×ˢ Ioi (0:ℝ)) := by
    have h := (Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (f:=complexLift f) (s:=Ico (0:ℝ) L ×ˢ Ioi (0:ℝ))).mp
    apply h
    simpa only [MeasurableEquiv.image_symm] using hi
  simpa only [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] using hp

/-- Genuine dx dy/y² Fubini on a full-height strip of the exact specified width. -/
lemma integral_coordinates (L : ℝ) (f : ℍ → ℂ) (hf : IntegrableOn f (strip L)) :
    (∫z in strip L, f z) = ∫y in Ioi (0:ℝ), ∫x in Ico (0:ℝ) L,
      complexLift f (⟨x,y⟩:ℂ) := by
  rw [hyperbolic_setIntegral f (strip L) (measurable_strip L),coe_strip]
  have he := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (complexLift f)
    (Ico (0:ℝ) L ×ˢ Ioi (0:ℝ))
  rw [MeasurableEquiv.image_symm] at he
  rw [he]
  change (∫p : ℝ×ℝ in Ico (0:ℝ) L ×ˢ Ioi (0:ℝ), complexLift f (⟨p.1,p.2⟩:ℂ)) = _
  rw [Measure.volume_eq_prod,←Measure.prod_restrict]
  exact integral_prod_symm _ (integrable_coordinates L f hf)

end DirichletWeylBound.HorocycleIntegral
