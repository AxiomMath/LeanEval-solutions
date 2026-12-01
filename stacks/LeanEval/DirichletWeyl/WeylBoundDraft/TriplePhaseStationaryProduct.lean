module
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open MeasureTheory
namespace DirichletWeylBound.TriplePhaseStationaryProduct

abbrev Vector := EuclideanSpace ℝ (Fin 3)

lemma integral_product (f : Fin 3 → ℝ → ℂ) :
    (∫ x : Vector, ∏ i, f i (x i))=∏ i, ∫ t : ℝ, f i t := by
  have hm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) := PiLp.volume_preserving_toLp (Fin 3)
  rw [← hm.integral_comp' (fun x : Vector => ∏ i, f i (x i))]
  exact integral_fintype_prod_volume_eq_prod f

lemma integrable_product {f : Fin 3 → ℝ → ℂ} (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Vector => ∏ i, f i (x i)) := by
  exact (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable (Integrable.fintype_prod hf)

end DirichletWeylBound.TriplePhaseStationaryProduct
