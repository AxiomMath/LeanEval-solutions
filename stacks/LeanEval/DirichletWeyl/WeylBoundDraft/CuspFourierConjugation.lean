module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierPairing
public import Mathlib.Analysis.Calculus.Deriv.Star

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspFourierConjugation
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open CuspScaling CuspFourierPhase CuspFourierPairing CuspFourierMode
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q]

/-- The weak-pairing coefficient is exactly the conjugate of the literal negative-phase mode. -/
theorem conjugateMode_eq (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) (y : ℝ) :
    conjugateMode n (fun z => representative χ f (scaling q σ • z)) y =
      conj (mode χ f σ n y) := by
  unfold conjugateMode mode
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← integral_conj,
    integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [weightedPull, map_mul, conj_phase, neg_neg, CuspBandRestriction.pull]

/-- Conjugation preserves actual compact positive-height test support. -/
theorem conj_support {η : ℝ → ℂ} (hc : HasCompactSupport η)
    (hp : tsupport η ⊆ Set.Ioi (0:ℝ)) :
    HasCompactSupport (fun y => conj (η y)) ∧
      tsupport (fun y => conj (η y)) ⊆ Set.Ioi (0:ℝ) := by
  have he : Function.support (fun y => conj (η y)) = Function.support η := by
    ext y
    simp only [Function.mem_support, starRingEnd_apply, star_ne_zero]
  have ht : tsupport (fun y => conj (η y)) = tsupport η := congrArg closure he
  exact ⟨by simpa only [HasCompactSupport, ht] using hc, ht ▸ hp⟩

/-- The second real derivative commutes with complex conjugation. -/
theorem second_conj (η : ℝ → ℂ) :
    deriv (deriv (fun y => conj (η y))) = fun y => conj (deriv (deriv η) y) := by
  simp only [starRingEnd_apply, deriv.star']

end DirichletWeylBound.CuspFourierConjugation
