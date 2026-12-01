module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterFibreRankTwoFromCompletion
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterFibreFiniteInvariant
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CorrespondingSisterModelFromDichotomy
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterModelCompletionEpi

@[expose] public section

/-! Rank two for the literal fibre of the represented sister intersection. -/

namespace Submission.Section7SisterFibreRankTwo

open Group
open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionCorrespondence
open Submission.SisterFibreRankTwoFromCompletion
open Submission.Section7CorrespondingSisterModelFromDichotomy
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7RelativeSisterModelTransport
open Submission.Section7SisterCommutativeImageObstruction
open Submission.Section7SisterCyclicKernel
open Submission.Section7SisterDegreeSplitting
open Submission.Section7SisterDegreeKernelFinite
open Submission.Section7SisterFibreFiniteInvariant
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterModelCompletionEpi
open Submission.Section7SisterNoncyclicFibre
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleFGFibreCompletion
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleProfiniteBase

noncomputable section

/-- The literal represented sister fibre is rank two, using the actual
low-index bound and normal-index-five model selector. -/
theorem representedSisterIntersection_fibre_rankTwo
    {Lambda : Type} [Group Lambda] [Group.FG Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (hselect : NormalIndexFiveModTwoRankFiveSelectsModel12F) :
    let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
    Nonempty (fibreIntersection K ≃* FreeGroup (Fin 2)) := by
  dsimp only
  let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
  obtain ⟨hfg, hnoncyclic, _⟩ :=
    representedSisterIntersection_fibre_finite_invariant_data e rho hinfinite hlow
  let : Group.FG (fibreIntersection K) := hfg
  have hdegree := nonzeroDegree_of_not_twoHomology K
    (representedSisterIntersection_not_isMulCommutative e rho hinfinite hlow)
    (representedSisterIntersection_not_twoHomology e rho hlow)
  obtain ⟨P, hPc, hPs⟩ := exists_continuous_surjective_completionModelIntersectionMap
    e rho ((correspondingSisterModelInput_of_intersection_dichotomy
      hlow hselect) Lambda e rho hinfinite)
  exact fibreIntersection_rankTwo_of_completionEpi K hnoncyclic hdegree P hPc hPs

end

end Submission.Section7SisterFibreRankTwo
