module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactCoordinateAE
open MeasureTheory
open scoped ENNReal NNReal

/-- Hyperbolic and flat upstairs null sets agree because the actual density is everywhere positive. -/
theorem ae_flat_of_hyperbolic {P : UpperHalfPlane → Prop}
    (h : ∀ᵐ z ∂volume, P z) : ∀ᵐ z ∂(volume : Measure ℂ).comap UpperHalfPlane.coe, P z := by
  rw [UpperHalfPlane.volume_def] at h
  have hm : Measurable (fun z : UpperHalfPlane =>
      (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ≥0∞)) := by fun_prop
  have hh := (ae_withDensity_iff hm).mp h
  filter_upwards [hh] with z hz
  apply hz
  have hp : (0 : ℝ≥0) < NNReal.mk z.im z.im_pos.le := z.im_pos
  positivity

/-- Actual hyperbolic a.e. identities pass to flat coordinates on ANY measurable upstairs set. -/
theorem ofComplex {P : UpperHalfPlane → Prop} (h : ∀ᵐ z ∂volume, P z)
    (K : Set UpperHalfPlane) :
    ∀ᵐ w ∂volume.restrict (UpperHalfPlane.coe '' K), P (UpperHalfPlane.ofComplex w) := by
  have hh := ae_flat_of_hyperbolic h
  have hm : ∀ᵐ w ∂((volume : Measure ℂ).comap UpperHalfPlane.coe).map UpperHalfPlane.coe,
      P (UpperHalfPlane.ofComplex w) :=
    UpperHalfPlane.measurableEmbedding_coe.ae_map_iff.mpr (by
      simpa only [UpperHalfPlane.ofComplex_apply] using hh)
  rw [UpperHalfPlane.measurableEmbedding_coe.map_comap] at hm
  exact hm.filter_mono (ae_mono (Measure.restrict_mono (Set.image_subset_range _ _) le_rfl))

end DirichletWeylBound.CompactCoordinateAE
