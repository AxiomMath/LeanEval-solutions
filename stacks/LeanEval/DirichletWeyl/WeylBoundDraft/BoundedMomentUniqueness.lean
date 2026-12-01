module

import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BoundedMomentUniqueness
open MeasureTheory Set BoundedContinuousFunction Polynomial

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

omit [PolishSpace X] in
/-- Polynomial tests in a bounded continuous coordinate are determined by its scalar moments. -/
lemma polynomial_integral_eq (r : X →ᵇ ℝ) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ n : ℕ, (∫ x, r x ^ n ∂μ) = ∫ x, r x ^ n ∂ν) (p : ℝ[X]) :
    (∫ x, (aeval r p) x ∂μ) = ∫ x, (aeval r p) x ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, BoundedContinuousFunction.add_apply]
      rw [integral_add ((aeval r p).integrable μ) ((aeval r q).integrable μ),
        integral_add ((aeval r p).integrable ν) ((aeval r q).integrable ν), hp, hq]
  | monomial n a =>
      simp only [aeval_monomial]
      change (∫ x, a * r x ^ n ∂μ) = ∫ x, a * r x ^ n ∂ν
      rw [integral_const_mul, integral_const_mul, hm]

/-- An injective bounded continuous real coordinate determines finite measures by its moments. -/
lemma measure_eq (r : X →ᵇ ℝ) (hr : Function.Injective r)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ n : ℕ, (∫ x, r x ^ n ∂μ) = ∫ x, r x ^ n ∂ν) : μ = ν := by
  let A : StarSubalgebra ℝ (X →ᵇ ℝ) :=
    { toSubalgebra := (aeval r).range
      star_mem' := by
        intro a ha
        have he : star a = a := by ext x; simp
        rwa [he] }
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A) ?_ ?_
  · intro x y hxy
    use r
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    refine ⟨⟨r, ?_, rfl⟩, fun h => hxy (hr h)⟩
    exact ⟨Polynomial.X, by simp⟩
  · intro a ha
    obtain ⟨p, rfl⟩ := ha
    exact polynomial_integral_eq r hm p

end DirichletWeylBound.BoundedMomentUniqueness
