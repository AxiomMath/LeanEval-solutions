module

import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedMomentUniqueness
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SignedMomentUniqueness
open MeasureTheory Set BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

omit [PolishSpace X] in
/-- Actual positive-minus-negative density integration, with no finiteness assumption on the base measure. -/
lemma density_difference (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ) (a : X →ᵇ ℝ) :
    (∫ x, a x ∂μ.withDensity (fun x => ENNReal.ofReal (f x))) -
      (∫ x, a x ∂μ.withDensity (fun x => ENNReal.ofReal (-f x))) =
        ∫ x, a x * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hneg : AEMeasurable (fun x => ENNReal.ofReal (-f x)) μ :=
    hf.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hneg
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rw [← integral_sub (hf.pos_part.mul_bdd a.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall a.norm_coe_le_norm))
    (hf.neg_part.mul_bdd a.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall a.norm_coe_le_norm))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    by_cases h : 0 ≤ f x
    · rw [max_eq_left h, max_eq_right (by linarith : -f x ≤ 0)]
      ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith : 0 ≤ -f x)]
      ring)

/-- Integrable signed densities with zero moments in a bounded injective coordinate vanish a.e. -/
lemma ae_zero (r : X →ᵇ ℝ) (hr : Function.Injective r) (μ : Measure X) (f : X → ℝ)
    (hf : Integrable f μ) (hm : ∀ n : ℕ, (∫ x, r x ^ n * f x ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  let P := μ.withDensity (fun x => ENNReal.ofReal (f x))
  let N := μ.withDensity (fun x => ENNReal.ofReal (-f x))
  let : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have he : P = N := by
    apply BoundedMomentUniqueness.measure_eq r hr
    intro n
    apply sub_eq_zero.mp
    exact (density_difference μ f hf (r ^ n)).trans (hm n)
  have hae : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ] (fun x => ENNReal.ofReal (-f x)) := by
    apply (withDensity_eq_iff hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      hf.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal ?_).mp he
    have hfin := measure_ne_top P univ
    simpa only [P, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hfin
  filter_upwards [hae] with x hx
  have ht := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal'] at ht
  change f x = 0
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h, max_eq_right (by linarith : -f x ≤ 0)] at ht
    exact ht
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith : 0 ≤ -f x)] at ht
    linarith

end DirichletWeylBound.SignedMomentUniqueness
