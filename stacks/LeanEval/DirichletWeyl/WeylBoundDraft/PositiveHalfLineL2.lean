module
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedL2Multiplier
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveHalfLineL2
open Complex MeasureTheory Set
abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def negativeWeight (t : ℝ) : ℂ := if t≤0 then 1 else 0

lemma measurable_negativeWeight : Measurable negativeWeight := by
  exact measurable_const.piecewise measurableSet_Iic measurable_const

lemma norm_negativeWeight (t : ℝ) : ‖negativeWeight t‖≤1 := by
  unfold negativeWeight
  split <;> simp

/-- The actual indicator multiplier of the nonpositive frequency half-line. -/
def negativePart : H→L[ℂ] H :=
  BoundedL2Multiplier.operator volume negativeWeight measurable_negativeWeight.aestronglyMeasurable
    zero_le_one norm_negativeWeight

lemma negativePart_ae (F : H) : (negativePart F : ℝ→ℂ)=ᵐ[volume] fun t=>negativeWeight t*F t :=
  BoundedL2Multiplier.operator_ae volume negativeWeight measurable_negativeWeight.aestronglyMeasurable
    zero_le_one norm_negativeWeight F

/-- Genuine positive-half-line Lebesgue L2, specified by an actual frequency multiplier kernel. -/
def space : Submodule ℂ H := LinearMap.ker negativePart.toLinearMap

lemma mem_space_iff (F : H) : F∈space ↔ ∀ᵐ t ∂volume,t≤0 → F t=0 := by
  change negativePart F=0 ↔ _
  constructor
  · intro h
    filter_upwards [negativePart_ae F,Lp.coeFn_zero (E:=ℂ) (p:=(2:ENNReal)) (μ:=(volume:Measure ℝ))] with t ht hz
    change (0 : H) t=(0:ℂ) at hz
    intro hle
    rw [h,hz,negativeWeight,ite_eq_left hle,one_mul] at ht
    exact ht.symm
  · intro h
    apply Lp.ext
    filter_upwards [negativePart_ae F,h,Lp.coeFn_zero (E:=ℂ) (p:=(2:ENNReal)) (μ:=(volume:Measure ℝ))] with t ht hh hz
    change (0 : H) t=(0:ℂ) at hz
    rw [ht,hz,negativeWeight]
    split
    · rw [hh (by assumption),mul_zero]
    · rw [zero_mul]

lemma closed_space : IsClosed (space : Set H) := negativePart.isClosed_ker

instance : CompleteSpace space := closed_space.completeSpace_coe

lemma zero_nonpositive (F : space) : ∀ᵐ t ∂volume,t≤0 → F.val t=0 :=
  (mem_space_iff F.val).mp F.property

end DirichletWeylBound.PositiveHalfLineL2
