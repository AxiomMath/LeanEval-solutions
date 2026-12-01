module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianPositiveCoordinate
open Set MeasureTheory BoundedContinuousFunction

abbrev Positive := Ioi (0 : ℝ)

instance polishPositive : PolishSpace Positive := isOpen_Ioi.polishSpace

lemma continuous_coordinate : Continuous (fun x : Positive => Real.exp (-(x.val ^ 2))) := by fun_prop

lemma coordinate_bound (x : Positive) : ‖Real.exp (-(x.val ^ 2))‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

/-- A bounded continuous injective coordinate on the original positive x-axis. -/
@[expose] def coordinate : Positive →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => Real.exp (-(x.val ^ 2))) continuous_coordinate 1 coordinate_bound

lemma coordinate_apply (x : Positive) : coordinate x = Real.exp (-(x.val ^ 2)) := rfl

lemma coordinate_injective : Function.Injective coordinate := by
  intro x y h
  apply Subtype.ext
  have he : -(x.val ^ 2) = -(y.val ^ 2) := Real.exp_injective h
  have hx : 0 < x.val := x.property
  have hy : 0 < y.val := y.property
  nlinarith

lemma power_weight (n : ℕ) (x : ℝ) :
    Real.exp (-(x ^ 2)) ^ n * Real.exp (-(x ^ 2)) = Real.exp (-((n : ℝ) + 1) * x ^ 2) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

instance openPosPositive : ((volume : Measure ℝ).comap (Subtype.val : Positive → ℝ)).IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap (volume : Measure ℝ) isOpen_Ioi.isOpenEmbedding_subtypeVal

end DirichletWeylBound.GaussianPositiveCoordinate
