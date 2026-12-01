module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterConcreteGenerators

@[expose] public section

/-!
# Bianchi words for the sister holonomy generators

This file identifies the two concrete `m003` holonomy matrices with literal
words in the three generators of the Eisenstein Bianchi presentation.  At
the special-linear level each word differs from the chosen holonomy lift by
the central matrix `s²`; projectively the words are therefore exact.
-/

namespace Submission.Section7SisterHolonomyBianchiWords

open Matrix
open Submission.BianchiPresentationGenerators
open Submission.Section7SisterConcreteGenerators
open Submission.Section7SisterFiniteIndex
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleMappingTorusPresentation

noncomputable section

/-- The holonomy generator `C`, written in the Bianchi lift generators. -/
def holonomyCWordLift : SL3 :=
  xLift⁻¹ * yLift * zLift * yLift * xLift⁻¹ * zLift * yLift *
    xLift * zLift * yLift * xLift

/-- The stable-letter holonomy `T`, written in the Bianchi lift generators. -/
def holonomyTWordLift : SL3 :=
  xLift⁻¹ * zLift * yLift * xLift⁻¹ * zLift * yLift * xLift *
    zLift * xLift⁻¹ * yLift * zLift * xLift

theorem omega_pow_four : omega ^ 4 = -omega := by
  calc
    omega ^ 4 = omega ^ 3 * omega := by ring
    _ = -omega := by rw [omega_cube]; ring

theorem omega_pow_five : omega ^ 5 = 1 - omega := by
  calc
    omega ^ 5 = omega ^ 3 * omega ^ 2 := by ring
    _ = 1 - omega := by rw [omega_cube, omega_sq]; ring

theorem omega_pow_six : omega ^ 6 = 1 := by
  calc
    omega ^ 6 = (omega ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omega_cube]; ring

theorem omega_pow_seven : omega ^ 7 = omega := by
  calc
    omega ^ 7 = omega ^ 6 * omega := by ring
    _ = omega := by rw [omega_pow_six]; ring

theorem holonomyCWordLift_eq_central_mul :
    holonomyCWordLift = s ^ 2 * holonomyCLift := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [holonomyCWordLift, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_pow, xLift_inv_coe, xLift_coe,
      yLift_coe, zLift_coe, s_coe, holonomyCLift_coe,
      holonomyCMatrix, pow_succ, Matrix.mul_apply] <;>
    ring_nf <;>
    simp [omega_sq, omega_cube, omega_pow_four, omega_pow_five,
      omega_pow_six, omega_pow_seven] <;> ring

theorem holonomyTWordLift_eq_central_mul :
    holonomyTWordLift = s ^ 2 * holonomyTLift := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [holonomyTWordLift, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_pow, xLift_inv_coe, xLift_coe,
      yLift_coe, zLift_coe, s_coe, holonomyTLift_coe,
      holonomyTMatrix, pow_succ, Matrix.mul_apply] <;>
    ring_nf <;>
    simp [omega_sq, omega_cube, omega_pow_four, omega_pow_five,
      omega_pow_six, omega_pow_seven] <;> ring

/-- The same `C` word in the projective Bianchi group. -/
def holonomyCWord : PSL3 :=
  x⁻¹ * y * z * y * x⁻¹ * z * y * x * z * y * x

/-- The same `T` word in the projective Bianchi group. -/
def holonomyTWord : PSL3 :=
  x⁻¹ * z * y * x⁻¹ * z * y * x * z * x⁻¹ * y * z * x

theorem project_holonomyCWordLift :
    project holonomyCWordLift = project holonomyCLift := by
  rw [holonomyCWordLift_eq_central_mul, map_mul, map_pow]
  change S ^ 2 * project holonomyCLift = project holonomyCLift
  rw [S_sq, one_mul]

theorem project_holonomyTWordLift :
    project holonomyTWordLift = project holonomyTLift := by
  rw [holonomyTWordLift_eq_central_mul, map_mul, map_pow]
  change S ^ 2 * project holonomyTLift = project holonomyTLift
  rw [S_sq, one_mul]

theorem holonomyCWord_eq :
    holonomyCWord = project holonomyCLift := by
  change project holonomyCWordLift = project holonomyCLift
  exact project_holonomyCWordLift

theorem holonomyTWord_eq :
    holonomyTWord = project holonomyTLift := by
  change project holonomyTWordLift = project holonomyTLift
  exact project_holonomyTWordLift

/-- The second free-fibre generator is the conjugate `T⁻¹ C T`. -/
def holonomyBWord : PSL3 :=
  holonomyTWord⁻¹ * holonomyCWord * holonomyTWord

theorem holonomyC_coe_eq_word :
    (holonomyC : PSL3) = holonomyCWord := by
  exact holonomyCWord_eq.symm

theorem holonomyT_coe_eq_word :
    (holonomyT : PSL3) = holonomyTWord := by
  exact holonomyTWord_eq.symm

theorem holonomyB_coe_eq_word :
    ((holonomyT⁻¹ * holonomyC * holonomyT : sisterSubgroup) : PSL3) =
      holonomyBWord := by
  change (holonomyT : PSL3)⁻¹ * (holonomyC : PSL3) *
      (holonomyT : PSL3) = holonomyBWord
  rw [holonomyC_coe_eq_word, holonomyT_coe_eq_word]
  rfl

/-- The concrete fibre restriction sends the first free generator to `C`. -/
theorem cyclicCoverToHolonomy_fibreGeneratorA :
    cyclicCoverToHolonomy
        (SemidirectProduct.inl fibreGeneratorA) = holonomyC := by
  change cyclicCoverToHolonomy
      (mappingTorusPresentedGroupEquivCyclicCover presentedA) = holonomyC
  simp [cyclicCoverToHolonomy, mappingTorusPresentedToHolonomy,
    mappingTorusGeneratorToHolonomy]

/-- The concrete fibre restriction sends the second free generator to
`T⁻¹ C T`. -/
theorem cyclicCoverToHolonomy_fibreGeneratorB :
    cyclicCoverToHolonomy
        (SemidirectProduct.inl fibreGeneratorB) =
      holonomyT⁻¹ * holonomyC * holonomyT := by
  change cyclicCoverToHolonomy
      (mappingTorusPresentedGroupEquivCyclicCover presentedB) = _
  simp [cyclicCoverToHolonomy, mappingTorusPresentedToHolonomy,
    mappingTorusGeneratorToHolonomy]

end

end Submission.Section7SisterHolonomyBianchiWords
