module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SemidirectFibreIntersection
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleProfiniteBase
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterNoncyclicFibre

@[expose] public section

/-! The actual sister fibre intersection and its inner-twisted monodromy invariance. -/

namespace Submission.Section7SisterFibreInvariantData

open Submission.SemidirectFibreIntersection
open Submission.Section7SisterCyclicKernel
open Submission.Section7SisterNoncyclicFibre
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleProfiniteBase

noncomputable section

/-- The original restricted degree kernel equals the literal fibre intersection,
up to the canonical left-coordinate equivalence. -/
def degreeKernelEquivFibreIntersection (K : Subgroup (CyclicCoverGroup 1)) :
    (subgroupDegree K).ker ≃* fibreIntersection K :=
  kernelEquivFibreSubgroup K

/-- A subgroup element acts on its fibre intersection by its exact inner twist. -/
theorem fibreIntersection_map_fibreConjugation
    (K : Subgroup (CyclicCoverGroup 1)) (s : CyclicCoverGroup 1) (hs : s ∈ K) :
    (fibreIntersection K).map (fibreConjugation s).toMonoidHom = fibreIntersection K :=
  fibreSubgroup_map_fibreConjugation K s hs

/-- With a specified integral degree, the action is the corresponding positive
or zero natural monodromy power, preceded by conjugation by the fibre component. -/
theorem fibreIntersection_map_twisted_monodromy
    (K : Subgroup (CyclicCoverGroup 1)) (s : CyclicCoverGroup 1) (hs : s ∈ K)
    (d : ℕ) (hdegree : s.right = Multiplicative.ofAdd (d : ℤ)) :
    (fibreIntersection K).map
      (MulAut.conj s.left * sisterMonodromyAut ^ d).toMonoidHom = fibreIntersection K := by
  have hψ : fibreConjugation s = MulAut.conj s.left * sisterMonodromyAut ^ d := by
    simp only [fibreConjugation, hdegree, zpowersHom_apply, pow_one, toAdd_ofAdd, zpow_natCast]
  rw [← hψ]
  exact fibreIntersection_map_fibreConjugation K s hs

/-- The literal fibre intersection is finitely generated whenever the original
restricted degree kernel is finitely generated. -/
theorem fibreIntersection_fg_of_degreeKernel_fg
    (K : Subgroup (CyclicCoverGroup 1)) [Group.FG (subgroupDegree K).ker] :
    Group.FG (fibreIntersection K) :=
  fibreSubgroup_fg_of_kernel_fg K

/-- The literal fibre intersection of a noncommutative sister subgroup is noncyclic. -/
theorem fibreIntersection_not_isCyclic
    (K : Subgroup (CyclicCoverGroup 1)) (hK : ¬ IsMulCommutative K) :
    ¬ IsCyclic (fibreIntersection K) :=
  fibreSubgroup_not_isCyclic_of_kernel_not_isCyclic K (degreeKernel_not_isCyclic K hK)

end

end Submission.Section7SisterFibreInvariantData
