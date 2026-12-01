module
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedL2Multiplier
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HalfLineL2Damping
open Complex MeasureTheory Set

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

/-- A contractive extension of the one-sided exponential weight to the whole real line. -/
@[expose] def weight (R σ x : ℝ) : ℂ := (Real.exp (σ * (min x R - R)) : ℂ)

lemma continuous_weight (R σ : ℝ) : Continuous (weight R σ) := by
  unfold weight
  fun_prop

lemma norm_weight_le (R σ : ℝ) (hσ : 0 ≤ σ) (x : ℝ) : ‖weight R σ x‖ ≤ 1 := by
  rw [weight, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hσ (sub_nonpos.mpr (min_le_right _ _))

/-- Genuine bounded L² damping. -/
def operator (R σ : ℝ) (hσ : 0 ≤ σ) : H →L[ℂ] H :=
  BoundedL2Multiplier.operator volume (weight R σ) (continuous_weight R σ).aestronglyMeasurable
    zero_le_one (norm_weight_le R σ hσ)

lemma operator_ae (R σ : ℝ) (hσ : 0 ≤ σ) (F : H) :
    (operator R σ hσ F : ℝ → ℂ) =ᵐ[volume] fun x => weight R σ x * F x :=
  BoundedL2Multiplier.operator_ae _ _ _ _ _ _

lemma weight_of_le (R σ x : ℝ) (hx : x ≤ R) :
    weight R σ x = (Real.exp (σ * (x-R)) : ℂ) := by
  rw [weight, min_eq_left hx]

/-- The actual one-sided exponential lies in L² for positive damping. -/
lemma memLp_exponential (R σ : ℝ) (hσ : 0 < σ) :
    MemLp ((Iic R).indicator (fun x : ℝ => (Real.exp (σ * (x-R)) : ℂ))) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet]
  have hm : AEStronglyMeasurable (fun x : ℝ => (Real.exp (σ * (x-R)) : ℂ))
      (volume.restrict (Iic R)) := by apply Continuous.aestronglyMeasurable; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := (integrableOn_exp_mul_Iic (a := 2*σ) (by positivity) R).mul_const
    (Real.exp (-(2*σ)*R))
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- A supported original L² profile becomes L¹ after positive exponential damping. -/
theorem integrable_damped (R σ : ℝ) (hσ : 0 < σ) (F : H)
    (hF : ∀ᵐ x ∂volume, R < x → F x = 0) :
    Integrable (fun x => weight R σ x * F x) volume := by
  have hi := (memLp_exponential R σ hσ).integrable_mul (Lp.memLp F)
  apply hi.congr
  filter_upwards [hF] with x hx
  by_cases hle : x ≤ R
  · simp [hle, weight_of_le R σ x hle]
  · have hz := hx (lt_of_not_ge hle)
    simp [hz]

lemma operator_integrable (R σ : ℝ) (hσ : 0 < σ) (F : H)
    (hF : ∀ᵐ x ∂volume, R < x → F x = 0) :
    Integrable (operator R σ hσ.le F : ℝ → ℂ) volume :=
  (integrable_damped R σ hσ F hF).congr (operator_ae R σ hσ.le F).symm

lemma operator_exponential_ae (R σ : ℝ) (hσ : 0 ≤ σ) (F : H)
    (hF : ∀ᵐ x ∂volume, R < x → F x = 0) :
    (operator R σ hσ F : ℝ → ℂ) =ᵐ[volume]
      fun x => (Real.exp (σ * (x-R)) : ℂ) * F x := by
  filter_upwards [operator_ae R σ hσ F, hF] with x hx hfx
  rw [hx]
  by_cases hle : x ≤ R
  · rw [weight_of_le R σ x hle]
  · rw [hfx (lt_of_not_ge hle), mul_zero, mul_zero]

end DirichletWeylBound.HalfLineL2Damping
