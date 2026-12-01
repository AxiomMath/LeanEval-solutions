module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicTestProfiles
public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedIncompleteLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactLogCuspTests
open Complex MeasureTheory Set LogarithmicTestProfiles
open scoped ContDiff

/-- Literal real smooth compact logarithmic functions; their packets generate a complex span. -/
def Test := {g : ℝ → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g}

lemma bounds (g : Test) : ∃ a b : ℝ, Function.support g.val ⊆ Icc a b :=
  compact_bounds g.property.2

/-- The actual normalized height test corresponding to a compact logarithmic test. -/
def toHeight (g : Test) : PositiveTestSpace.space :=
  LogarithmicTestProfiles.test g.val g.property.1 (bounds g).choose_spec.choose_spec

lemma toHeight_apply (g : Test) (y : ℝ) : (toHeight g).val y = seed g.val y := rfl

lemma lift_toHeight (g : Test) :
    LogarithmicL2Functions.lift (fun y : ℝ => (y:ℂ)*((toHeight g).val y:ℂ)) =
      fun r => (g.val r:ℂ) := lift_height_seed g.val

lemma height_exp (g : Test) (r : ℝ) :
    Real.exp r * (toHeight g).val (Real.exp r) = Real.exp (-r/2)*g.val r := by
  have h := congrArg Complex.re (congrFun (lift_toHeight g) r)
  simp only [LogarithmicL2Functions.lift, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at h
  have hw : Real.exp (-r/2)*Real.exp (r/2)=1 := by
    rw [← Real.exp_add]
    rw [show -r/2+r/2=0 by ring, Real.exp_zero]
  calc
    _ = (Real.exp (-r/2)*Real.exp (r/2)) * (Real.exp r * (toHeight g).val (Real.exp r)) := by rw [hw,one_mul]
    _ = Real.exp (-r/2)*g.val r := by rw [mul_assoc,h]

/-- The logarithmic function of an original density-cancelled real height test. -/
def ofHeight (φ : PositiveTestSpace.space) : Test :=
  ⟨fun r => Real.exp (r/2)*(Real.exp r*φ.val (Real.exp r)), by
    exact (Real.contDiff_exp.comp (contDiff_id.div_const 2)).mul
      (Real.contDiff_exp.mul (φ.property.1.comp Real.contDiff_exp)), by
    have h := (LogarithmicL2Tests.compact_lift (NormalizedIncompleteLaplacian.profile φ)).comp_left
      (show Complex.re 0=0 from rfl)
    simpa only [Function.comp_def, LogarithmicL2Functions.lift,
      NormalizedIncompleteLaplacian.profile_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero] using h⟩

lemma ofHeight_apply (φ : PositiveTestSpace.space) (r : ℝ) :
    (ofHeight φ).val r = Real.exp (r/2)*(Real.exp r*φ.val (Real.exp r)) := rfl

/-- Every frozen positive-height test occurs exactly in the compact-log parametrization. -/
theorem toHeight_ofHeight (φ : PositiveTestSpace.space) : toHeight (ofHeight φ)=φ := by
  apply Subtype.ext
  funext y
  by_cases hy : 0<y
  · have h := congrArg Complex.re (congrFun (lift_toHeight (ofHeight φ)) (Real.log y))
    simp only [LogarithmicL2Functions.lift, Real.exp_log hy, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      ofHeight_apply] at h
    exact mul_left_cancel₀ hy.ne' (mul_left_cancel₀ (Real.exp_ne_zero _) h)
  · have h₁ : y ∉ tsupport (toHeight (ofHeight φ)).val :=
      fun h => hy ((toHeight (ofHeight φ)).property.2.2 h)
    have h₂ : y ∉ tsupport φ.val := fun h => hy (φ.property.2.2 h)
    exact (image_eq_zero_of_notMem_tsupport h₁).trans (image_eq_zero_of_notMem_tsupport h₂).symm

lemma toHeight_surjective : Function.Surjective toHeight := fun φ => ⟨ofHeight φ,toHeight_ofHeight φ⟩

end DirichletWeylBound.CompactLogCuspTests
