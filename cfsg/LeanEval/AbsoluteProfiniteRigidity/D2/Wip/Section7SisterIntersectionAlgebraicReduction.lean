module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7BettiHomologyConverse
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterConcreteGenerators
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionCompactCore
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

@[expose] public section

/-!
# Algebraic reduction of the sister-intersection Betti bound

This file records the part of the compact-core argument that follows only
from the explicit free-by-cyclic model of the sister group.  In particular,
a subgroup contained in the free-fibre kernel is canonically isomorphic to
a subgroup of the rank-two free group.  Nielsen--Schreier and the preceding
free-group homology calculation then give the required Betti bound as soon
as that subgroup is noncommutative.

For arbitrary sister intersections, the last theorem packages the exact
remaining subgroup-structure assertion after transporting through a
bijective concrete holonomy map.  Importantly, that assertion retains all
of the exceptional finite-extension hypotheses; it makes no false claim
about cyclic infinite-index subgroups of a free-by-cyclic group.
-/

open Group

namespace Submission.Section7SisterIntersectionAlgebraicReduction

open Submission.BianchiPresentationGenerators
open Submission.Section7BettiHomology
open Submission.Section7BettiHomologyConverse
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterConcreteGenerators
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterIntersectionCompactCore
open Submission.SisterBundleMappingTorus

noncomputable section

universe u

/-- The literal integral-Betti consequence of being a finitely generated,
noncommutative free group. -/
theorem two_le_integralFirstBettiNumber_of_isFreeGroup_of_not_mul_commutative
    (G : Type u) [Group G] [Group.FG G] [IsFreeGroup G]
    (hcomm : ¬ IsMulCommutative G) :
    2 ≤ integralFirstBettiNumber G :=
  two_le_integralFirstBettiNumber_of_hasTwoIntegralHomologyDirections G
    (hasTwoIntegralHomologyDirections_of_isFreeGroup_of_not_mul_commutative
      G hcomm)

/-- Pull a subgroup of the sister mapping-torus group back along the
canonical inclusion of its free fibre. -/
def fibrePreimageSubgroup (K : Subgroup (CyclicCoverGroup 1)) :
    Subgroup FibreGroup :=
  Subgroup.comap SemidirectProduct.inl K

/-- A subgroup contained in the kernel of the mapping-torus projection is
canonically isomorphic to its pullback in the free fibre. -/
def fibreContainedMulEquiv (K : Subgroup (CyclicCoverGroup 1))
    (hK : K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    K ≃* fibrePreimageSubgroup K where
  toFun x := by
    refine ⟨x.1.left, ?_⟩
    change SemidirectProduct.inl x.1.left ∈ K
    have hxright : x.1.right = 1 := by
      exact hK x.2
    have hx : SemidirectProduct.inl x.1.left = x.1 := by
      apply SemidirectProduct.ext
      · simp
      · simpa using hxright.symm
    rw [hx]
    exact x.2
  invFun x := ⟨SemidirectProduct.inl x.1, x.2⟩
  left_inv x := by
    apply Subtype.ext
    have hxright : x.1.right = 1 := by
      exact hK x.2
    apply SemidirectProduct.ext
    · simp
    · simpa using hxright.symm
  right_inv x := by
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    change (x.1 * y.1).left = x.1.left * y.1.left
    rw [SemidirectProduct.mul_left]
    have hxright : x.1.right = 1 := by
      exact hK x.2
    rw [hxright]
    simp

/-- Nielsen--Schreier, transported through the preceding explicit
equivalence: every fibre-contained subgroup is free. -/
theorem isFreeGroup_of_le_fibreKernel
    (K : Subgroup (CyclicCoverGroup 1))
    (hK : K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    IsFreeGroup K := by
  letI : IsFreeGroup (fibrePreimageSubgroup K) :=
    subgroupIsFreeOfIsFree (fibrePreimageSubgroup K)
  exact IsFreeGroup.ofMulEquiv (fibreContainedMulEquiv K hK).symm

/-- A noncommutative subgroup contained in the free fibre has two integral
homology directions.  No finite-generation hypothesis is needed here. -/
theorem hasTwoIntegralHomologyDirections_of_le_fibreKernel_of_not_mul_commutative
    (K : Subgroup (CyclicCoverGroup 1))
    (hK : K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker)
    (hcomm : ¬ IsMulCommutative K) :
    HasTwoIntegralHomologyDirections K := by
  letI : IsFreeGroup K := isFreeGroup_of_le_fibreKernel K hK
  exact
    hasTwoIntegralHomologyDirections_of_isFreeGroup_of_not_mul_commutative
      K hcomm

/-- Finitely generated, noncommutative fibre-contained subgroups have
integral first Betti number at least two. -/
theorem two_le_integralFirstBettiNumber_of_le_fibreKernel_of_not_mul_commutative
    (K : Subgroup (CyclicCoverGroup 1)) [Group.FG K]
    (hK : K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker)
    (hcomm : ¬ IsMulCommutative K) :
    2 ≤ integralFirstBettiNumber K :=
  two_le_integralFirstBettiNumber_of_hasTwoIntegralHomologyDirections K
    (hasTwoIntegralHomologyDirections_of_le_fibreKernel_of_not_mul_commutative
      K hK hcomm)

/-- Turn bijectivity of the concrete holonomy homomorphism into the group
equivalence used to transport subgroups. -/
def cyclicCoverHolonomyMulEquiv
    (hbij : Function.Bijective cyclicCoverToHolonomy) :
    CyclicCoverGroup 1 ≃* sisterSubgroup :=
  MulEquiv.ofBijective cyclicCoverToHolonomy hbij

/-- The sister intersection transported into the explicit free-by-cyclic
model by a bijective concrete holonomy map. -/
def cyclicCoverModelIntersection
    (hbij : Function.Bijective cyclicCoverToHolonomy)
    (L : Subgroup PSL3) : Subgroup (CyclicCoverGroup 1) :=
  Subgroup.map (cyclicCoverHolonomyMulEquiv hbij).symm.toMonoidHom
    (L.subgroupOf sisterSubgroup)

/-- The exact remaining subgroup-structure premise in the explicit sister
model.  It is deliberately restricted to the intersections arising from
the exceptional finite-extension branch: arbitrary cyclic infinite-index
subgroups are free but have first Betti number one. -/
def ExceptionalCyclicCoverIntersectionsAreNoncommutativeFree
    (hbij : Function.Bijective cyclicCoverToHolonomy) : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      IsFreeGroup (cyclicCoverModelIntersection hbij L) ∧
        ¬ IsMulCommutative (cyclicCoverModelIntersection hbij L)

/-- Once the honest subgroup-structure premise holds in the explicit
free-by-cyclic model, all remaining transport and homology steps prove the
literal compact-core Betti conclusion for the fixed sister subgroup. -/
theorem exceptionalSisterIntersectionsHaveBettiTwo_of_cyclicCoverModel
    (hbij : Function.Bijective cyclicCoverToHolonomy)
    (hstructure :
      ExceptionalCyclicCoverIntersectionsAreNoncommutativeFree hbij) :
    ExceptionalSisterIntersectionsHaveBettiTwo sisterSubgroup := by
  intro L hfg hinfinite hproper hindex hexceptional
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection hbij L
  obtain ⟨hfree, hnoncomm⟩ :=
    hstructure L hfg hinfinite hproper hindex hexceptional
  letI : IsFreeGroup K := hfree
  have htwoK : HasTwoIntegralHomologyDirections K :=
    hasTwoIntegralHomologyDirections_of_isFreeGroup_of_not_mul_commutative
      K hnoncomm
  have htwoJ : HasTwoIntegralHomologyDirections J := by
    exact hasTwoIntegralHomologyDirections_of_mulEquiv
      (((cyclicCoverHolonomyMulEquiv hbij).symm.subgroupMap J).symm)
      htwoK
  letI : Group.FG J :=
    sisterIntersection_fg L sisterSubgroup hfg inferInstance
  exact
    two_le_integralFirstBettiNumber_of_hasTwoIntegralHomologyDirections
      J htwoJ

/-- Fully algebraic conversion of the explicit-model premise into the
bounded-index compact-core interface used by Section 7. -/
theorem infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_twelve_of_cyclicCoverModel
    (hbij : Function.Bijective cyclicCoverToHolonomy)
    (hstructure :
      ExceptionalCyclicCoverIntersectionsAreNoncommutativeFree hbij) :
    InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12 :=
  infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_twelve_of_sister_betti
    sisterSubgroup inferInstance sisterSubgroup_index_le_twelve
    (exceptionalSisterIntersectionsHaveBettiTwo_of_cyclicCoverModel
      hbij hstructure)

end

end Submission.Section7SisterIntersectionAlgebraicReduction
