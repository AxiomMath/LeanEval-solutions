module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PlaneHyperbolicAE
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

/-- Cartesian coordinates map genuine hyperbolic volume absolutely continuously into flat half-plane volume. -/
theorem coordinates_quasiMeasurePreserving :
    QuasiMeasurePreserving (fun z : UpperHalfPlane => (z.re,z.im)) volume
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
  have hp : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hc := Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (measurableSet_lt measurable_const measurable_snd : MeasurableSet {p : ℝ × ℝ | 0 < p.2})
  have hr : Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | 0 < p.2} =
      Set.range UpperHalfPlane.coe := by
    ext z
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
    · rintro ⟨w,rfl⟩
      exact w.im_pos
  rw [hr] at hc
  have h := hc.comp hp
  apply h.quasiMeasurePreserving.mono_left
  rw [UpperHalfPlane.volume_def]
  exact withDensity_absolutelyContinuous _ _

/-- A plane AE identity pulls back to actual hyperbolic volume. -/
theorem of_plane {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ p ∂volume.restrict {p : ℝ × ℝ | 0 < p.2}, P p) :
    ∀ᵐ z : UpperHalfPlane ∂volume, P (z.re,z.im) :=
  coordinates_quasiMeasurePreserving.ae h

/-- Continuous functions equal hyperbolically AE are equal everywhere. -/
theorem eq_of_ae {F G : UpperHalfPlane → ℂ} (h : F =ᵐ[volume] G)
    (hF : Continuous F) (hG : Continuous G) : F = G := by
  let : ((volume : Measure ℂ).comap UpperHalfPlane.coe).IsOpenPosMeasure :=
    IsOpenPosMeasure.comap volume UpperHalfPlane.isOpenEmbedding_coe
  have hm : Measurable (fun z : UpperHalfPlane =>
      (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ≥0∞)) := by fun_prop
  rw [UpperHalfPlane.volume_def] at h
  have hd := (ae_withDensity_iff hm).mp h
  apply MeasureTheory.Measure.eq_of_ae_eq (μ := (volume : Measure ℂ).comap UpperHalfPlane.coe) _ hF hG
  filter_upwards [hd] with z hz
  apply hz
  have hp : (0 : ℝ≥0) < NNReal.mk z.im z.im_pos.le := z.im_pos
  positivity

end DirichletWeylBound.PlaneHyperbolicAE
