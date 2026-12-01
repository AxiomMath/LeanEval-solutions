module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CriticalGammaPrefactor
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveEisensteinDensity
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickePrefactorDensity
open Complex EisensteinCriticalDomain FrickeEisensteinCoefficient
variable {q : ℕ} [NeZero q]

/-- Exact cusp-zero norm, valid even when the total denominator vanishes. -/
theorem norm_sq (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖prefactor χ (criticalPoint t)‖^2=
      4*Real.cosh (Real.pi*t)/((q:ℝ)*‖((χ⁻¹)^2).LFunction (1+2*I*t)‖^2) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have harg : 2*criticalPoint t=1+2*I*(t:ℂ) := by unfold criticalPoint; ring
  unfold prefactor
  rw [harg]
  unfold criticalPoint
  convert CriticalGammaPrefactor.norm_sq hq t (((χ⁻¹)^2).LFunction (1+2*I*t)) using 1
  all_goals simp only [Complex.ofReal_natCast]

/-- The hyperbolic normalization cancels exactly, without a hidden Gamma or Gauss factor. -/
theorem normalized_norm_sq (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖prefactor χ (criticalPoint t)‖^2/Real.cosh (Real.pi*t)=
      4/((q:ℝ)*‖((χ⁻¹)^2).LFunction (1+2*I*t)‖^2) := by
  rw [norm_sq,div_div]
  exact mul_div_mul_right _ _ (Real.cosh_pos _).ne'

/-- Uniform lower normalization for the actual imprimitive inverse-square denominator.
No primitivity or odd-conductor hypothesis is required. -/
theorem lower_bound (η : ℝ) (hη : 0<η) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ^2≠1 →
      ∀ t : ℝ, c*(q:ℝ)^(-1:ℝ)*((q:ℝ)*(1+|t|))^(-η) ≤
        ‖prefactor χ (criticalPoint t)‖^2/Real.cosh (Real.pi*t) := by
  obtain ⟨D,hD,hbound⟩ := PrimitiveEisensteinDensity.nonprincipal_denominator_bound η hη
  refine ⟨4/D,by positivity,?_⟩
  intro q _ χ hχ t
  have hi : (χ⁻¹)^2≠1 := by simpa only [inv_pow,inv_ne_one] using hχ
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hQ : 0<(q:ℝ)*(1+|t|) := by positivity
  have hline : EisensteinDensity.linePoint t=1+2*I*(t:ℂ) := by
    unfold EisensteinDensity.linePoint
    push_cast
    ring
  have hden := hbound q ((χ⁻¹)^2) hi t
  have hnonzero := PrimitiveEisensteinDensity.linePoint_LFunction_ne_zero ((χ⁻¹)^2) hi t
  rw [hline] at hden hnonzero
  have hpos : 0<‖((χ⁻¹)^2).LFunction (1+2*I*(t:ℂ))‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hnonzero)
  rw [normalized_norm_sq]
  calc
    _ = (4/(q:ℝ))*(1/(D*((q:ℝ)*(1+|t|))^η)) := by
      rw [Real.rpow_neg_one,Real.rpow_neg hQ.le]
      ring
    _ ≤ (4/(q:ℝ))*(1/‖((χ⁻¹)^2).LFunction (1+2*I*(t:ℂ))‖^2) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos hden) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.FrickePrefactorDensity
