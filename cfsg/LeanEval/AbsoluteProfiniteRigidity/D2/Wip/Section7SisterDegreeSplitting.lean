module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.InfiniteCyclicRangeSplitting
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCyclicKernel

@[expose] public section

/-! Actual positive-degree splittings of arbitrary sister subgroups. -/

open Group

namespace Submission.Section7SisterDegreeSplitting

open Submission.InfiniteCyclicRangeSplitting
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterCyclicKernel
open Submission.Section7SisterIntersectionRightHomSplit
open Submission.SisterBundleMappingTorus

noncomputable section

variable (K : Subgroup (CyclicCoverGroup 1))
variable (hdegree : ¬ K ≤ (SemidirectProduct.rightHom :
  CyclicCoverGroup 1 →* Multiplicative ℤ).ker)

include hdegree

theorem subgroupDegree_range_infinite : Infinite (subgroupDegree K).range :=
  restrictedRightHom_range_infinite K hdegree

/-- The selected stable letter maps to the positive generator of the degree image. -/
def sisterStableLetter : K := by
  letI := subgroupDegree_range_infinite K hdegree
  exact stableLetter (subgroupDegree K)

def sisterPositiveDegree : ℕ := by
  letI := subgroupDegree_range_infinite K hdegree
  exact positiveDegree (subgroupDegree K)

theorem sisterPositiveDegree_pos : 0 < sisterPositiveDegree K hdegree := by
  let := subgroupDegree_range_infinite K hdegree
  exact positiveDegree_pos (subgroupDegree K)

theorem sisterStableLetter_degree :
    (sisterStableLetter K hdegree : CyclicCoverGroup 1).right =
      Multiplicative.ofAdd (sisterPositiveDegree K hdegree : ℤ) := by
  let := subgroupDegree_range_infinite K hdegree
  exact stableLetter_degree (subgroupDegree K)

theorem sisterStableLetter_generates_degreeImage :
    Subgroup.zpowers (sisterStableLetter K hdegree : CyclicCoverGroup 1).right =
      (subgroupDegree K).range := by
  let := subgroupDegree_range_infinite K hdegree
  exact stableLetter_zpowers_range (subgroupDegree K)

/-- The action is on the literal kernel of the original restricted degree. -/
def sisterKernelMonodromy : MulAut (subgroupDegree K).ker := by
  letI := subgroupDegree_range_infinite K hdegree
  exact kernelMonodromy (subgroupDegree K)

abbrev SisterDegreeSemidirect :=
  (subgroupDegree K).ker ⋊[zpowersHom (MulAut (subgroupDegree K).ker)
    (sisterKernelMonodromy K hdegree)] Multiplicative ℤ

/-- Every nonzero-degree sister subgroup is a free-kernel mapping torus,
without a finite-generation or finite-index assumption. -/
def sisterDegreeSemidirectEquiv : K ≃* SisterDegreeSemidirect K hdegree := by
  letI := subgroupDegree_range_infinite K hdegree
  exact degreeSemidirectEquiv (subgroupDegree K)

theorem sisterDegreeSemidirect_fg [Group.FG K] :
    Group.FG (SisterDegreeSemidirect K hdegree) :=
  Group.fg_of_surjective (f := (sisterDegreeSemidirectEquiv K hdegree).toMonoidHom)
    (sisterDegreeSemidirectEquiv K hdegree).surjective

theorem sisterDegreeSemidirect_hasTwo_iff :
    HasTwoIntegralHomologyDirections (SisterDegreeSemidirect K hdegree) ↔
      HasTwoIntegralHomologyDirections K := by
  constructor
  · exact hasTwoIntegralHomologyDirections_of_mulEquiv
      (sisterDegreeSemidirectEquiv K hdegree).symm
  · exact hasTwoIntegralHomologyDirections_of_mulEquiv
      (sisterDegreeSemidirectEquiv K hdegree)

end

end Submission.Section7SisterDegreeSplitting
