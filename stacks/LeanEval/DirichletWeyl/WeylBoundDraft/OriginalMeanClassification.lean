module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspMeanEquation
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMeanLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEulerClassification
public import Mathlib.Analysis.Complex.RealDeriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalMeanClassification
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus AutomorphicVariationalResolvent CuspScaling CuspNebentypus
open HorizontalMeanPairing CompactPositiveTest
open scoped ContDiff
variable {q : ℕ} [NeZero q]

theorem real_second (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) :
    deriv (deriv (fun x => (η x : ℂ))) = fun x => ((deriv (deriv η) x : ℝ) : ℂ) := by
  have he : deriv (fun x => (η x : ℂ)) = fun x => ((deriv η x : ℝ) : ℂ) := by
    funext x
    exact ((hη.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv
  rw [he]
  funext x
  have hd : ContDiff ℝ ∞ (deriv η) := by simpa using hη.deriv'
  exact ((hd.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv

theorem weight_real (η : ℝ → ℝ) (x : ℝ) (v : ℂ) :
    weight (fun y => (η y : ℂ)) x * v = (η x / x^2) • v := by
  simp only [weight, Complex.real_smul, div_eq_mul_inv, one_mul]
  push_cast
  ring

/-- The original full R6 mean satisfies the real-test equation used by the proved classifier. -/
theorem weak_six (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (i : RationalCuspAtlas.Orbits q) (hi : Singular χ (RationalCuspAtlas.matrix i))
    (η : ℝ → ℝ) (hη : Good η) :
    (∫ y in Set.Ioi (0:ℝ), (deriv (deriv η) y - 6*η y/y^2) •
      mean (fun z => representative χ (resolvent (character χ) (norm_character χ) 6 (by norm_num) f)
        (scaling q (RationalCuspAtlas.matrix i) • z)) y) = 0 := by
  let u := resolvent (character χ) (norm_character χ) 6 (by norm_num) f
  let m := mean (fun z => representative χ u (scaling q (RationalCuspAtlas.matrix i) • z))
  have hm := OriginalMeanLocal.locallyIntegrableOn χ u (RationalCuspAtlas.matrix i)
  have hs : tsupport (fun y => (η y : ℂ)) = tsupport η := by
    change closure {x | (η x : ℂ) ≠ 0} = closure {x | η x ≠ 0}
    congr 1
    ext x
    simp
  have hc : HasCompactSupport (fun y => (η y : ℂ)) := by
    change IsCompact (tsupport (fun y => (η y : ℂ)))
    rw [hs]
    exact hη.2.1
  have h := OriginalCuspMeanEquation.homogeneous χ 6 (by norm_num) f hf i hi
    (fun y => (η y : ℂ)) hc (hs ▸ hη.2.2) (Complex.ofRealCLM.contDiff.comp hη.1)
  change (6:ℂ) * (∫ y in Set.Ioi (0:ℝ), weight (fun y => (η y : ℂ)) y * m y) -
    (∫ y in Set.Ioi (0:ℝ), deriv (deriv (fun y => (η y : ℂ))) y * m y) = 0 at h
  simp_rw [weight_real, real_second η hη.1, ← Complex.real_smul] at h
  have hd : Good (deriv (deriv η)) := by
    have hd1 : ContDiff ℝ ∞ (deriv η) := by simpa using hη.1.deriv'
    exact ⟨by simpa using hd1.deriv', hη.2.1.deriv.deriv,
      tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hη.2.2)⟩
  have hi1 := (PositiveTestSpace.integrable_pair hm hd).integrableOn (s := Set.Ioi (0:ℝ))
  have hi2 := (PositiveTestSpace.integrable_pair hm (div_pow_good hη 2)).integrableOn (s := Set.Ioi (0:ℝ))
  change (∫ y in Set.Ioi (0:ℝ), (deriv (deriv η) y - 6*η y/y^2) • m y) = 0
  have he (y : ℝ) : (deriv (deriv η) y - 6*η y/y^2) • m y =
      deriv (deriv η) y • m y - (6:ℂ) * ((η y/y^2) • m y) := by
    simp only [Complex.real_smul]
    push_cast
    ring
  simp_rw [he]
  rw [integral_sub hi1 (hi2.const_mul (6:ℂ)), integral_const_mul]
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

/-- Actual global classification of the literal cusp mean of the original full R6. -/
theorem classify_six (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (i : RationalCuspAtlas.Orbits q) (hi : Singular χ (RationalCuspAtlas.matrix i)) :
    ∃ A B : ℂ,
      mean (fun z => representative χ (resolvent (character χ) (norm_character χ) 6 (by norm_num) f)
        (scaling q (RationalCuspAtlas.matrix i) • z))
      =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] WeakEulerClassification.model A B := by
  exact WeakEulerClassification.classify (OriginalMeanLocal.locallyIntegrableOn χ _ _)
    (weak_six χ f hf i hi)

end DirichletWeylBound.OriginalMeanClassification
