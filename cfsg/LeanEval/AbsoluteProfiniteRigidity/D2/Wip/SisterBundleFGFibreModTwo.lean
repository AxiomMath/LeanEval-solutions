module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleFGFibreCompletion

@[expose] public section

open Group

namespace Submission.SisterBundleFGFibreCompletion

open AbsoluteProfiniteRigidity
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleIndexTwoCompletionEpimorphism
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleProfiniteBase
open Submission.Section7PowerAbelianizationWitness

/-- The finitely generated fibre intersection has at most four mod-two homology
classes under a completion epimorphism from the sister bundle. -/
theorem fibreIntersection_modTwo_card_le_four_of_fg
    (J : Subgroup (CyclicCoverGroup 1)) [Group.FG (fibreIntersection J)]
    (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range)
    (P : profiniteCompletion (CyclicCoverGroup 1) →* profiniteCompletion J)
    (hPcontinuous : Continuous P)
    (hPsurjective : Function.Surjective P) :
    Nat.card (ModPowerAbelianization (fibreIntersection J) 2) ≤ 4 := by
  have : Finite (ModPowerAbelianization FibreGroup 2) :=
    modPowerAbelianization_finite FibreGroup (by norm_num)
  have : Finite (ModPowerAbelianization (fibreIntersection J) 2) :=
    modPowerAbelianization_finite (fibreIntersection J) (by norm_num)
  obtain ⟨F, hFc, hFs⟩ :=
    exists_continuous_surjective_completionFibreIntersectionMap_of_fg
      J d hd himage P hPcontinuous hPsurjective
  exact (modPowerAbelianization_card_le_of_continuous_completionEpi F hFc hFs).trans
    fibreGroup_modTwo_card_le_four

end Submission.SisterBundleFGFibreCompletion
