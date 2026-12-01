module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHalfLineL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AngularBaseMultiplier
open Complex MeasureTheory PositiveHalfLineL2
open scoped ContDiff

/-- The actual base-resolvent multiplier for the logarithmic operator -D²+1/4. -/
def weight (t : ℝ) : ℂ := (((5/4:ℝ)+t^2)⁻¹ : ℝ)

lemma denominator_pos (t : ℝ) : 0<(5/4:ℝ)+t^2 := by positivity

lemma smooth_weight : ContDiff ℝ ∞ weight := by
  unfold weight
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.inv
  · fun_prop
  · intro t
    exact ne_of_gt (denominator_pos t)

lemma norm_weight (t : ℝ) : ‖weight t‖≤1 := by
  rw [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (inv_le_one₀ (denominator_pos t)).mpr
  nlinarith [sq_nonneg t]

/-- Multiplication on the original Lebesgue L2 equivalence classes. -/
def full : H→L[ℂ] H := BoundedL2Multiplier.operator volume weight
  smooth_weight.continuous.aestronglyMeasurable zero_le_one norm_weight

lemma full_ae (F : H) : (full F : ℝ→ℂ)=ᵐ[volume] fun t=>weight t*F t :=
  BoundedL2Multiplier.operator_ae volume weight smooth_weight.continuous.aestronglyMeasurable
    zero_le_one norm_weight F

lemma full_mem (F : space) : full F.val∈space := by
  apply (mem_space_iff _).mpr
  filter_upwards [full_ae F.val,zero_nonpositive F] with t ht hz
  intro hle
  rw [ht,hz hle,mul_zero]

/-- The same literal multiplier on genuine positive-half-line L2. -/
def operator : space→L[ℂ] space :=
  (full.comp space.subtypeL).codRestrict space full_mem

lemma operator_ae (F : space) : ((operator F).val : ℝ→ℂ)=ᵐ[volume] fun t=>weight t*F.val t :=
  full_ae F.val

lemma weight_neg (t : ℝ) : weight (-t)=weight t := by simp only [weight,neg_sq]

end DirichletWeylBound.AngularBaseMultiplier
