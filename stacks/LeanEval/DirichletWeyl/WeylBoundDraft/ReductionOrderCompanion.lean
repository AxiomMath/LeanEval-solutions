module
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.ReductionOrderCompanion
open MeasureTheory Set
open scoped Topology

def primitive (f : ℝ → ℂ) (Y y : ℝ) : ℂ := ∫ u in Y..y, (f u^2)⁻¹
def companion (f : ℝ → ℂ) (Y y : ℝ) : ℂ := f y*primitive f Y y
def companion1 (f f1 : ℝ → ℂ) (Y y : ℝ) : ℂ := f1 y*primitive f Y y+(f y)⁻¹

lemma continuousOn_inverse_sq {f f1 : ℝ → ℂ} {Y : ℝ}
    (hf : ∀ y, Y ≤ y → HasDerivAt f (f1 y) y)
    (hn : ∀ y, Y ≤ y → f y ≠ 0) : ContinuousOn (fun y => (f y^2)⁻¹) (Ici Y) := by
  have hc : ContinuousOn f (Ici Y) := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  exact (hc.pow 2).inv₀ (fun y hy => pow_ne_zero _ (hn y hy))

lemma hasDerivAt_primitive {f f1 : ℝ → ℂ} {Y y : ℝ}
    (hf : ∀ y, Y ≤ y → HasDerivAt f (f1 y) y)
    (hn : ∀ y, Y ≤ y → f y ≠ 0) (hy : Y < y) :
    HasDerivAt (primitive f Y) (f y^2)⁻¹ y := by
  have hc := continuousOn_inverse_sq hf hn
  have hi : IntervalIntegrable (fun u => (f u^2)⁻¹) volume Y y := by
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [uIcc_of_le hy.le]
    exact fun u hu => hu.1
  apply intervalIntegral.integral_hasDerivAt_right hi
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (hc.mono (fun u hu => le_of_lt hu)) y hy
  · exact hc.continuousAt (Ici_mem_nhds hy)

lemma hasDerivAt_companion {f f1 : ℝ → ℂ} {Y y : ℝ}
    (hf : ∀ y, Y ≤ y → HasDerivAt f (f1 y) y)
    (hn : ∀ y, Y ≤ y → f y ≠ 0) (hy : Y < y) :
    HasDerivAt (companion f Y) (companion1 f f1 Y y) y := by
  refine ((hf y hy.le).mul (hasDerivAt_primitive hf hn hy)).congr_deriv ?_
  have := hn y hy.le
  simp only [companion1]
  field_simp

lemma hasDerivAt_companion1 {f f1 V : ℝ → ℂ} {Y y : ℝ}
    (hf : ∀ y, Y ≤ y → HasDerivAt f (f1 y) y)
    (hf1 : ∀ y, Y < y → HasDerivAt f1 (V y*f y) y)
    (hn : ∀ y, Y ≤ y → f y ≠ 0) (hy : Y < y) :
    HasDerivAt (companion1 f f1 Y) (V y*companion f Y y) y := by
  refine (((hf1 y hy).mul (hasDerivAt_primitive hf hn hy)).add ((hf y hy.le).inv (hn y hy.le))).congr_deriv ?_
  simp only [companion]
  ring

lemma wronskian {f f1 : ℝ → ℂ} {Y y : ℝ} (hn : f y ≠ 0) :
    f y*companion1 f f1 Y y-f1 y*companion f Y y=1 := by
  dsimp [companion,companion1]
  field_simp
  ring

end DirichletWeylBound.ReductionOrderCompanion
