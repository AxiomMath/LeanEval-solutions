module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CosetStabilizerBridge
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCosetRelabelling
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondence
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoCompletionSeparation

@[expose] public section

/-!
# Completion equivalence from the sister coset model

The three explicit Bianchi generators determine the full coset action.  Thus
any index-twelve subgroup whose relabelled action is the distinguished sister
model is abstractly isomorphic to the sister subgroup, and hence has the same
profinite completion as its degree-one cyclic-cover presentation.
-/

namespace Submission.Section7SisterCompletionEquivalence

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.Section7CosetStabilizerBridge
open Submission.Section7LowIndexModels
open Submission.Section7SisterCosetRelabelling
open Submission.Section7SisterFiniteIndex
open Submission.FiniteIndexCompletionCorrespondence
open Submission.SisterBundleIndexTwoCompletionSeparation
open Submission.SisterBundleMappingTorus

noncomputable section

/-- Two subgroups carrying the same degree-twelve Bianchi generator model
have equivalent profinite completions after identifying the target subgroup
with the degree-one sister cyclic cover. -/
noncomputable def completionEquivCyclicCoverOneOfModel12F
    (H K : Subgroup PSL3)
    (eH : (PSL3 ⧸ H) ≃ Fin 12)
    (eK : (PSL3 ⧸ K) ≃ Fin 12)
    (hHx : relabelledCosetAction H eH x = model12F.x)
    (hHy : relabelledCosetAction H eH y = model12F.y)
    (hHz : relabelledCosetAction H eH z = model12F.z)
    (hKx : relabelledCosetAction K eK x = model12F.x)
    (hKy : relabelledCosetAction K eK y = model12F.y)
    (hKz : relabelledCosetAction K eK z = model12F.z)
    (eTarget : K ≃* CyclicCoverGroup 1) :
    profiniteCompletion H ≃ₜ* profiniteCompletion (CyclicCoverGroup 1) := by
  let eHK : H ≃* K :=
    subgroupMulEquivOfSameRelabelledGenerators
      bianchi_generators H K eH eK (by
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl
        · exact hHx.trans hKx.symm
        · exact hHy.trans hKy.symm
        · exact hHz.trans hKz.symm)
  exact completionContinuousMulEquivOfMulEquiv (eHK.trans eTarget)

/-- The concrete sister coset calculation discharges the second copy of the
`model12F` hypotheses. -/
noncomputable def completionEquivCyclicCoverOneOfHasModel12F
    (H : Subgroup PSL3) (hH : HasModel12FCosetAction H)
    (eSister : sisterSubgroup ≃* CyclicCoverGroup 1) :
    profiniteCompletion H ≃ₜ* profiniteCompletion (CyclicCoverGroup 1) :=
  completionContinuousMulEquivOfMulEquiv
    ((Classical.choice
      (nonempty_subgroupMulEquivSisterSubgroupOfModel12F H hH)).trans
        eSister)

/-- Evaluator-facing specialization to the subgroup pulled back by finite
index completion correspondence.  The only remaining source-side input is
the finite coset certificate selecting `model12F`. -/
noncomputable def correspondingSisterCompletionEquivOfModel12F
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3)
    (hH : HasModel12FCosetAction
      (correspondingFiniteIndexSubgroup e rho
        (sisterSubgroup.subgroupOf rho.range)))
    (eSister : sisterSubgroup ≃* CyclicCoverGroup 1) :
    profiniteCompletion
        (correspondingFiniteIndexSubgroup e rho
          (sisterSubgroup.subgroupOf rho.range)) ≃ₜ*
      profiniteCompletion (CyclicCoverGroup 1) :=
  completionEquivCyclicCoverOneOfHasModel12F _ hH eSister

end

end Submission.Section7SisterCompletionEquivalence
