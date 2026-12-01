module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedL2Multiplier
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveFrequencyL2
open Complex MeasureTheory Set
open scoped ComplexConjugate
abbrev H := Lp ℂ 2 (volume : Measure ℝ)

@[expose] def symbol (t : ℝ) : ℂ := if t ≤ 0 then 1 else 0
lemma measurable_symbol : Measurable symbol :=
  measurable_const.ite measurableSet_Iic measurable_const
lemma norm_symbol (t : ℝ) : ‖symbol t‖ ≤ 1 := by
  unfold symbol
  split_ifs <;> norm_num

@[expose] def negative : H →L[ℂ] H :=
  BoundedL2Multiplier.operator volume symbol measurable_symbol.aestronglyMeasurable
    (by norm_num) norm_symbol
lemma negative_ae (F : H) : (negative F : ℝ → ℂ) =ᵐ[volume] fun t => symbol t * F t :=
  BoundedL2Multiplier.operator_ae _ _ _ _ _ F

/-- Positive-frequency classes, with the irrelevant frequency zero removed. -/
@[expose] def space : Submodule ℂ H := negative.ker
instance instCompleteSpace : CompleteSpace space := negative.isClosed_ker.isComplete.completeSpace_coe

lemma mem_iff (F : H) : F ∈ space ↔ ∀ᵐ t ∂volume, t ≤ 0 → F t = 0 := by
  constructor
  · intro h
    have he : negative F = 0 := h
    filter_upwards [negative_ae F,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure ℝ))] with t ht hz
    intro ht0
    simp only [he,hz,symbol,ite_eq_left ht0,one_mul,Pi.zero_apply] at ht
    exact ht.symm
  · intro h
    change negative F = 0
    apply Lp.ext
    filter_upwards [negative_ae F,h,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure ℝ))] with t ht hh hz
    rw [ht,hz,symbol]
    split_ifs with ht0
    · simp [hh ht0]
    · simp

lemma nonpositive_zero (F : space) : ∀ᵐ t ∂volume, t ≤ 0 → (F:H) t = 0 :=
  (mem_iff F).mp F.property

@[expose] def positivePart : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - negative
lemma positivePart_ae (F : H) : (positivePart F : ℝ → ℂ) =ᵐ[volume]
    fun t => if 0 < t then F t else 0 := by
  filter_upwards [Lp.coeFn_sub F (negative F),negative_ae F] with t ht hn
  change (F-negative F) t = _
  rw [ht,Pi.sub_apply,hn,symbol]
  by_cases hp : 0<t
  · simp [hp,not_le.mpr hp]
  · simp [hp,le_of_not_gt hp]

lemma positivePart_mem (F : H) : positivePart F ∈ space := by
  rw [mem_iff]
  filter_upwards [positivePart_ae F] with t ht ht0
  simp [ht,not_lt.mpr ht0]

/-- Actual restriction of a full-line L2 class to its positive frequencies. -/
@[expose] def truncate : H →L[ℂ] space :=
  positivePart.codRestrict space positivePart_mem
lemma truncate_ae (F : H) : ((truncate F : space) : H) = positivePart F := rfl

lemma inner_truncate (F : H) (G : space) :
    inner ℂ (truncate F) G = inner ℂ F (G:H) := by
  change inner ℂ (positivePart F) (G:H) = _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [positivePart_ae F,nonpositive_zero G] with t ht hg
  rw [ht]
  by_cases hp : 0<t
  · simp [hp]
  · simp [hp,hg (le_of_not_gt hp)]

lemma truncate_self (F : space) : truncate (F:H) = F := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [positivePart_ae (F:H),nonpositive_zero F] with t ht hz
  change positivePart (F:H) t = (F:H) t
  rw [ht]
  split_ifs with hp
  · rfl
  · exact (hz (le_of_not_gt hp)).symm

/-- The exact bilinear positive-frequency pairing of two full L2 classes. -/
lemma inner_truncate_pair (F G : H) : inner ℂ (truncate F) (truncate G) =
    ∫ t in Ioi (0:ℝ), inner ℂ (F t) (G t) := by
  change inner ℂ (positivePart F) (positivePart G) = _
  rw [L2.inner_def,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [positivePart_ae F,positivePart_ae G] with t hf hg
  rw [hf,hg]
  by_cases hp : 0<t
  · simp [Set.indicator,Set.mem_Ioi,hp]
  · simp [Set.indicator,Set.mem_Ioi,hp]

/-- The actual positive-frequency mass, retaining the ambient Lebesgue normalization. -/
lemma norm_truncate_sq (F : H) : ‖truncate F‖^2 = ∫ t in Ioi (0:ℝ), ‖F t‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  change (inner ℂ (positivePart F) (positivePart F)).re = _
  rw [L2.inner_def]
  change RCLike.re (∫ t : ℝ, inner ℂ (positivePart F t) (positivePart F t)) = _
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) _ _),←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [positivePart_ae F] with t ht
  rw [ht]
  by_cases hp : 0<t
  · simp only [Set.indicator,Set.mem_Ioi,ite_eq_left hp,←norm_sq_eq_re_inner (𝕜:=ℂ)]
  · simp [Set.indicator,Set.mem_Ioi,hp]

end DirichletWeylBound.PositiveFrequencyL2
