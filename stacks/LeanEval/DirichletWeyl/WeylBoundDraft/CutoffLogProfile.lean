module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHeightCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CutoffLogProfile
open Complex MeasureTheory PositiveHeightCutoff PositiveComplexL2Tests
open NonquadraticLogarithmicChannel OriginalChannelProjection
open scoped ComplexConjugate

lemma height_mul (N : ℕ) (s : ℂ) (y : ℝ) : (y:ℂ)*power N (s-1) y=power N s y := by
  by_cases hc : cutoff N y=0
  · simp [power,hc]
  have hy : 0 < y := (one_div_pos.mpr (radius_pos N)).trans_le (support_cutoff N hc).1
  rw [power_eq N (s-1) hy,power_eq N s hy,Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hy.ne'),Complex.cpow_one]
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']

/-- The true physical dy profile whose normalized original Poincare image is the cutoff height power. -/
def test (N : ℕ) (s : ℂ) : space :=
  ofBounds (power N (s-1)) (continuous_power N (s-1))
    (one_div_pos.mpr (radius_pos N)) (support_power N (s-1))

lemma lift_test (N : ℕ) (s : ℂ) (r : ℝ) :
    LogarithmicL2Functions.lift (test N s).val r =
      (cutoff N (Real.exp r):ℂ)*Complex.exp ((s-1/2)*(r:ℂ)) := by
  change (Real.exp (r/2):ℂ)*power N (s-1) (Real.exp r)=_
  rw [power_eq N (s-1) (Real.exp_pos r),Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'),← Complex.ofReal_log (Real.exp_pos r).le,
    Real.log_exp,Complex.ofReal_exp]
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- An actual logarithmic L² class; compactness supplies its integrability. -/
def logClass (N : ℕ) (s : ℂ) : LogarithmicL2Unitary.K :=
  LogarithmicL2Unitary.equiv (toLp (test N s))

lemma logClass_ae (N : ℕ) (s : ℂ) :
    (logClass N s : ℝ → ℂ) =ᵐ[volume]
      fun r => (cutoff N (Real.exp r):ℂ)*Complex.exp ((s-1/2)*(r:ℂ)) := by
  have h := (LogarithmicL2Unitary.equiv_ae (toLp (test N s))).trans
    (LogarithmicL2Functions.ae_lift (toLp_ae (test N s)))
  exact h.trans (ae_of_all _ (lift_test N s))

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The actual channel image is the literal cutoff Poincare vector, with its exact y normalization. -/
theorem channel_logClass (N : ℕ) (s : ℂ) :
    channel χ hχ (logClass N s) = PoincareDomainL2.value χ 0 (power N s)
      (continuous_power N s) (one_div_pos.mpr (radius_pos N)) (support_power N s) := by
  rw [logClass,channel_test]
  apply Lp.ext
  apply (PositivePoincareLinear.normalized_ae χ (test N s)).trans
  have he : (fun y : ℝ => (y:ℂ)*(test N s).val y) = power N s := by
    funext y
    exact height_mul N s y
  rw [he]
  exact (PoincareDomainL2.value_ae χ 0 (power N s) (continuous_power N s)
    (one_div_pos.mpr (radius_pos N)) (support_power N s)).symm

/-- Every original quotient vector has an exact, absolutely convergent cutoff logarithmic pairing. -/
theorem inner_logClass (F : CompactQuotientL2.DomainL2 q) (N : ℕ) (s : ℂ) :
    inner ℂ F (PoincareDomainL2.value χ 0 (power N s)
      (continuous_power N s) (one_div_pos.mpr (radius_pos N)) (support_power N s)) =
      ∫ r : ℝ, (cutoff N (Real.exp r):ℂ)*Complex.exp ((s-1/2)*(r:ℂ))*
        conj (restriction χ hχ F r) := by
  rw [← channel_logClass χ hχ N s,← IsometricChannelProjection.inner_restriction,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [logClass_ae N s] with r hr
  rw [RCLike.inner_apply,hr]
  rfl

end DirichletWeylBound.CutoffLogProfile
