module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterFibreInvariantData
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterDegreeKernelFinite

@[expose] public section

/-! Genuine finite-generation and invariance data for the represented sister fibre. -/

namespace Submission.Section7SisterFibreFiniteInvariant

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterCommutativeImageObstruction
open Submission.Section7SisterCyclicKernel
open Submission.Section7SisterDegreeSplitting
open Submission.Section7SisterDegreeKernelFinite
open Submission.Section7SisterFibreInvariantData
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionFibreReduction
open Submission.Section7SisterNoncyclicFibre
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleProfiniteBase

noncomputable section

/-- A noncommutative subgroup with at most one integral homology direction
cannot be contained in the free fibre. -/
theorem nonzeroDegree_of_not_twoHomology
    (K : Subgroup (CyclicCoverGroup 1)) (hK : ¬ IsMulCommutative K)
    (hnot : ¬ HasTwoIntegralHomologyDirections K) :
    ¬ K ≤ (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Multiplicative ℤ).ker := by
  intro hzero
  let : IsFreeGroup K := isFreeGroup_of_le_fibreKernel K hzero
  exact hnot (hasTwoIntegralHomologyDirections_of_isFreeGroup_of_not_mul_commutative K hK)

/-- The actual literal fibre intersection is FG, using the checked Laurent
homology argument and the genuine normalized degree splitting. -/
theorem fibreIntersection_fg_of_not_twoHomology
    (K : Subgroup (CyclicCoverGroup 1)) [Group.FG K]
    (hdegree : ¬ K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker)
    (hnot : ¬ HasTwoIntegralHomologyDirections K) :
    Group.FG (fibreIntersection K) := by
  let : Group.FG (subgroupDegree K).ker := degreeKernel_fg_of_not_twoHomology K hdegree hnot
  exact fibreIntersection_fg_of_degreeKernel_fg K

/-- Nonzero degree supplies a positive monodromy power that preserves the
literal fibre intersection, with its actual inner twist. -/
theorem exists_positive_twisted_monodromy
    (K : Subgroup (CyclicCoverGroup 1))
    (hdegree : ¬ K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    ∃ d : ℕ, 0 < d ∧ ∃ u : FibreGroup,
      (fibreIntersection K).map (MulAut.conj u * sisterMonodromyAut ^ d).toMonoidHom =
        fibreIntersection K := by
  refine ⟨sisterPositiveDegree K hdegree, sisterPositiveDegree_pos K hdegree,
    (sisterStableLetter K hdegree : CyclicCoverGroup 1).left, ?_⟩
  exact fibreIntersection_map_twisted_monodromy K
    (sisterStableLetter K hdegree) (sisterStableLetter K hdegree).property
    (sisterPositiveDegree K hdegree) (sisterStableLetter_degree K hdegree)

/-- Exact input data for the remaining rank-two invariant-subgroup theorem:
FG and noncyclic fibre, invariant under an inner twist of a positive power. -/
theorem fibreIntersection_finite_invariant_data
    (K : Subgroup (CyclicCoverGroup 1)) [Group.FG K]
    (hK : ¬ IsMulCommutative K)
    (hnot : ¬ HasTwoIntegralHomologyDirections K) :
    Group.FG (fibreIntersection K) ∧ ¬ IsCyclic (fibreIntersection K) ∧
      ∃ d : ℕ, 0 < d ∧ ∃ u : FibreGroup,
        (fibreIntersection K).map (MulAut.conj u * sisterMonodromyAut ^ d).toMonoidHom =
          fibreIntersection K := by
  have hdegree := nonzeroDegree_of_not_twoHomology K hK hnot
  exact ⟨fibreIntersection_fg_of_not_twoHomology K hdegree hnot,
    fibreIntersection_not_isCyclic K hK, exists_positive_twisted_monodromy K hdegree⟩

/-- For the actual represented image, all invariant-subgroup premises are
produced from completion correspondence and the checked low-index bound.
No finite-index, FG-kernel, or compact-core premise is assumed. -/
theorem representedSisterIntersection_fibre_finite_invariant_data
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hlow : AmbientLowIndexModPowerBound PSL3 12) :
    let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
    Group.FG (fibreIntersection K) ∧ ¬ IsCyclic (fibreIntersection K) ∧
      ∃ d : ℕ, 0 < d ∧ ∃ u : FibreGroup,
        (fibreIntersection K).map (MulAut.conj u * sisterMonodromyAut ^ d).toMonoidHom =
          fibreIntersection K := by
  dsimp only
  let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
  let : Group.FG K := cyclicCoverModelIntersection_fg rho.range inferInstance
  exact fibreIntersection_finite_invariant_data K
    (representedSisterIntersection_not_isMulCommutative e rho hinfinite hlow)
    (representedSisterIntersection_not_twoHomology e rho hlow)

end

end Submission.Section7SisterFibreFiniteInvariant
