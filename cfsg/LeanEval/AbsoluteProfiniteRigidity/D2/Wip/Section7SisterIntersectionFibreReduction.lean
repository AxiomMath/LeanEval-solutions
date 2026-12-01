module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterHolonomyFaithful
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionAlgebraicReduction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7FreeCompactCore
public import Mathlib.LinearAlgebra.FreeModule.Int

@[expose] public section

/-!
# The exact fibre residual for exceptional sister intersections

The concrete sister holonomy identifies the sister subgroup with its
free-by-cyclic model.  This file transports all group-theoretic hypotheses
on an exceptional ambient subgroup to its intersection in that model.

The existing Nielsen--Schreier argument then proves freeness as soon as the
intersection lies in the free fibre.  Noncommutativity is kept as a separate
residual: neither infinitude nor finite index alone transfers it from the
ambient subgroup to the intersection.
-/

open Group

namespace Submission.Section7SisterIntersectionFibreReduction

open Submission.BianchiPresentationGenerators
open Submission.Section7FreeCompactCore
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionCompactCore
open Submission.SisterBundleMappingTorus

noncomputable section

universe u

/-- A commutative free group has at most one free generator.  Two distinct
generators could otherwise be sent to the two noncommuting adjacent
transpositions in `Equiv.Perm (Fin 3)`. -/
theorem generators_subsingleton_of_isFreeGroup_of_mul_commutative
    (G : Type u) [Group G] [IsFreeGroup G]
    (hcomm : IsMulCommutative G) :
    Subsingleton (IsFreeGroup.Generators G) := by
  classical
  constructor
  intro i j
  by_contra hij
  let X := IsFreeGroup.Generators G
  let f : X → Equiv.Perm (Fin 3) := fun x ↦
    if x = i then Equiv.swap 0 1
    else if x = j then Equiv.swap 1 2
    else 1
  let F : FreeGroup X →* Equiv.Perm (Fin 3) := FreeGroup.lift f
  let e : G ≃* FreeGroup X := IsFreeGroup.toFreeGroup G
  have hcG := hcomm.is_comm.comm
    (e.symm (FreeGroup.of i)) (e.symm (FreeGroup.of j))
  have hc : FreeGroup.of i * FreeGroup.of j =
      FreeGroup.of j * FreeGroup.of i := by
    simpa only [map_mul, e.apply_symm_apply] using congrArg e hcG
  have hp : f i * f j = f j * f i := by
    simpa only [F, map_mul, FreeGroup.lift_apply_of] using congrArg F hc
  have hp0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hp
  simp [f, Ne.symm hij, Equiv.swap_apply_def] at hp0

/-- A free group is cyclic whenever its multiplication is commutative. -/
theorem isCyclic_of_isFreeGroup_of_mul_commutative
    (G : Type u) [Group G] [IsFreeGroup G]
    (hcomm : IsMulCommutative G) : IsCyclic G := by
  let X := IsFreeGroup.Generators G
  letI : Subsingleton X :=
    generators_subsingleton_of_isFreeGroup_of_mul_commutative G hcomm
  have hcyc : IsCyclic (FreeGroup X) := by
    rcases isEmpty_or_nonempty X with hempty | hnonempty
    · letI : IsEmpty X := hempty
      letI : Subsingleton (FreeGroup X) := inferInstance
      exact inferInstance
    · letI : Nonempty X := hnonempty
      letI : Unique X :=
        uniqueOfSubsingleton (Classical.choice hnonempty)
      exact FreeGroup.instIsCyclicOfUnique
  letI : IsCyclic (FreeGroup X) := hcyc
  let e : FreeGroup X ≃* G := (IsFreeGroup.toFreeGroup G).symm
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

/-- The rank-two integral lattice is not cyclic. -/
theorem not_isCyclic_finTwoMultiplicativeInt :
    ¬ IsCyclic (Fin 2 → Multiplicative ℤ) := by
  intro hcyc
  letI : IsCyclic (Fin 2 → Multiplicative ℤ) := hcyc
  let e : (Fin 2 → Multiplicative ℤ) ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
    (MulEquiv.funMultiplicative (Fin 2) ℤ).symm.trans
      ((AddEquiv.toMultiplicative
        (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv).trans
          (MulEquiv.prodMultiplicative ℤ ℤ))
  letI : IsCyclic (Multiplicative ℤ × Multiplicative ℤ) :=
    isCyclic_of_surjective e.toMonoidHom e.surjective
  exact (not_isCyclic_prod_of_infinite_nontrivial
    (Multiplicative ℤ) (Multiplicative ℤ)) inferInstance

/-- A finite-index subgroup of a free group with two integral homology
directions cannot be commutative.  Its image in `ℤ²` still has finite
index, while a commutative free group and hence every one of its images is
cyclic. -/
theorem finiteIndex_subgroup_not_mul_commutative_of_isFreeGroup_of_twoDirections
    (G : Type u) [Group G] [IsFreeGroup G]
    (H : Subgroup G) [H.FiniteIndex]
    (htwo : HasTwoIntegralHomologyDirections G) :
    ¬ IsMulCommutative H := by
  intro hcomm
  letI : IsFreeGroup H := subgroupIsFreeOfIsFree H
  letI : IsCyclic H :=
    isCyclic_of_isFreeGroup_of_mul_commutative H hcomm
  rcases htwo with ⟨q, hq⟩
  let e : Multiplicative (Fin 2 → ℤ) ≃*
      (Fin 2 → Multiplicative ℤ) :=
    MulEquiv.funMultiplicative (Fin 2) ℤ
  let r : G →* (Fin 2 → Multiplicative ℤ) :=
    e.toMonoidHom.comp (q.comp (Abelianization.of : G →* Abelianization G))
  have hr : Function.Surjective r :=
    e.surjective.comp (hq.comp QuotientGroup.mk_surjective)
  let P : Subgroup (Fin 2 → Multiplicative ℤ) := Subgroup.map r H
  have hPdvd : P.index ∣ H.index :=
    Subgroup.index_map_dvd H hr
  have hP0 : P.index ≠ 0 := by
    intro hzero
    apply Subgroup.FiniteIndex.index_ne_zero (H := H)
    exact Nat.eq_zero_of_zero_dvd (hzero ▸ hPdvd)
  have hPcyc : IsCyclic P := by
    exact isCyclic_of_surjective (r.subgroupMap H)
      (MonoidHom.subgroupMap_surjective r H)
  letI : IsCyclic P := hPcyc
  obtain ⟨eP⟩ := Int.subgroup_index_ne_zero_iff.mp hP0
  have hfull : IsCyclic (Fin 2 → Multiplicative ℤ) :=
    isCyclic_of_surjective eP.toMonoidHom eP.surjective
  exact not_isCyclic_finTwoMultiplicativeInt hfull

/-- The transported sister intersection is finitely generated whenever the
ambient subgroup is finitely generated. -/
theorem cyclicCoverModelIntersection_fg
    (L : Subgroup PSL3) (hfg : Group.FG L) :
    Group.FG
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L) := by
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  have hJ : Group.FG J :=
    sisterIntersection_fg L sisterSubgroup hfg inferInstance
  let e := cyclicCoverHolonomyMulEquiv cyclicCoverToHolonomy_bijective
  let eJ : J ≃*
      Subgroup.map e.symm.toMonoidHom J := e.symm.subgroupMap J
  change Group.FG (Subgroup.map e.symm.toMonoidHom J)
  exact Group.fg_of_surjective (f := eJ.toMonoidHom) eJ.surjective

/-- The transported sister intersection is infinite whenever the ambient
subgroup is infinite. -/
theorem cyclicCoverModelIntersection_infinite
    (L : Subgroup PSL3) (hinfinite : Infinite L) :
    Infinite
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L) := by
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  have hJ : Infinite J :=
    sisterIntersection_infinite L sisterSubgroup hinfinite inferInstance
  letI : Infinite J := hJ
  let e := cyclicCoverHolonomyMulEquiv cyclicCoverToHolonomy_bijective
  let eJ : J ≃*
      Subgroup.map e.symm.toMonoidHom J := e.symm.subgroupMap J
  change Infinite (Subgroup.map e.symm.toMonoidHom J)
  exact Infinite.of_injective eJ eJ.injective

/-- Infinite ambient index is preserved by taking the sister intersection
and transporting it through the concrete holonomy equivalence. -/
theorem cyclicCoverModelIntersection_index_eq_zero
    (L : Subgroup PSL3) (hindex : L.index = 0) :
    (cyclicCoverModelIntersection
      cyclicCoverToHolonomy_bijective L).index = 0 := by
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  have hJ : J.index = 0 :=
    sisterIntersection_index_eq_zero L sisterSubgroup hindex inferInstance
  let e := cyclicCoverHolonomyMulEquiv cyclicCoverToHolonomy_bijective
  change (Subgroup.map e.symm.toMonoidHom J).index = 0
  calc
    (Subgroup.map e.symm.toMonoidHom J).index = J.index := by
      exact Subgroup.index_map_equiv J e.symm
    _ = 0 := hJ

/-- In particular, the transported intersection is a proper subgroup of the
free-by-cyclic sister model. -/
theorem cyclicCoverModelIntersection_ne_top
    (L : Subgroup PSL3) (hindex : L.index = 0) :
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L ≠ ⊤ := by
  intro htop
  have hzero := cyclicCoverModelIntersection_index_eq_zero L hindex
  rw [htop] at hzero
  simp at hzero

/-- The first exact residual: every exceptional transported intersection
lands in the kernel of the mapping-torus projection. -/
def ExceptionalCyclicCoverIntersectionsLieInFibre : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L ≤
        (SemidirectProduct.rightHom :
          CyclicCoverGroup 1 →* Multiplicative ℤ).ker

/-- The second exact residual: every such transported intersection is
noncommutative. -/
def ExceptionalCyclicCoverIntersectionsAreNoncommutative : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      ¬ IsMulCommutative
        (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L)

/-- Fibre containment alone supplies the entire freeness half of the desired
exceptional-intersection statement. -/
theorem exceptionalCyclicCoverIntersectionsAreFree_of_lieInFibre
    (hfibre : ExceptionalCyclicCoverIntersectionsLieInFibre) :
    ∀ L : Subgroup PSL3,
      Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
        (Subsingleton (Abelianization L) ∨
          Nat.card (Abelianization L) = 3) →
        IsFreeGroup
          (cyclicCoverModelIntersection
            cyclicCoverToHolonomy_bijective L) := by
  intro L hfg hinfinite hproper hindex hexceptional
  exact isFreeGroup_of_le_fibreKernel _
    (hfibre L hfg hinfinite hproper hindex hexceptional)

/-- The two sharply isolated residual claims imply the exact structure input
consumed by the algebraic compact-core reduction. -/
theorem exceptionalCyclicCoverIntersectionsAreNoncommutativeFree
    (hfibre : ExceptionalCyclicCoverIntersectionsLieInFibre)
    (hnoncomm : ExceptionalCyclicCoverIntersectionsAreNoncommutative) :
    ExceptionalCyclicCoverIntersectionsAreNoncommutativeFree
      cyclicCoverToHolonomy_bijective := by
  intro L hfg hinfinite hproper hindex hexceptional
  exact ⟨
    exceptionalCyclicCoverIntersectionsAreFree_of_lieInFibre hfibre
      L hfg hinfinite hproper hindex hexceptional,
    hnoncomm L hfg hinfinite hproper hindex hexceptional⟩

/-- The single free-subgroup geometric input already implies the exact
noncommutative-free structure statement in the concrete sister model.
Freeness descends to the finite-index sister intersection by
Nielsen--Schreier, while its noncommutativity follows from the finite-index
rank-two argument above. -/
theorem exceptionalCyclicCoverIntersectionsAreNoncommutativeFree_of_areFree
    (hfree : InfiniteIndexExceptionalSubgroupsAreFree) :
    ExceptionalCyclicCoverIntersectionsAreNoncommutativeFree
      cyclicCoverToHolonomy_bijective := by
  intro L hfg hinfinite hproper hindex hexceptional
  letI : Infinite L := hinfinite
  letI : IsFreeGroup L :=
    hfree L hfg hinfinite hproper hindex hexceptional
  let H : Subgroup L := sisterSubgroup.subgroupOf L
  letI : H.FiniteIndex :=
    Subgroup.instFiniteIndex_subgroupOf sisterSubgroup L
  letI : IsFreeGroup H := subgroupIsFreeOfIsFree H
  have htwoL : HasTwoIntegralHomologyDirections L :=
    hasTwoIntegralHomologyDirections_of_isFreeGroup_of_exceptional_abelianization
      L hexceptional
  have hnoncommH : ¬ IsMulCommutative H :=
    finiteIndex_subgroup_not_mul_commutative_of_isFreeGroup_of_twoDirections
      L H htwoL
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  let eHJ : H ≃* J := subgroupOfSwapMulEquiv L sisterSubgroup
  letI : IsFreeGroup J := IsFreeGroup.ofMulEquiv eHJ
  have hnoncommJ : ¬ IsMulCommutative J := by
    intro hcommJ
    apply hnoncommH
    constructor
    constructor
    intro a b
    apply eHJ.injective
    simpa only [map_mul] using hcommJ.is_comm.comm (eHJ a) (eHJ b)
  let e := cyclicCoverHolonomyMulEquiv cyclicCoverToHolonomy_bijective
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
  let eJ : J ≃* K := e.symm.subgroupMap J
  have hfreeK : IsFreeGroup K := IsFreeGroup.ofMulEquiv eJ
  have hnoncommK : ¬ IsMulCommutative K := by
    intro hcommK
    apply hnoncommJ
    constructor
    constructor
    intro a b
    apply eJ.injective
    simpa only [map_mul] using hcommK.is_comm.comm (eJ a) (eJ b)
  exact ⟨hfreeK, hnoncommK⟩

/-- The corrected structure alternative for exceptional sister
intersections.  Besides the noncommutative free case it retains the
rank-two abelian cusp case, which also has the required two integral
homology directions. -/
def ExceptionalCyclicCoverIntersectionsAreFreeOrRankTwoAbelian
    (hbij : Function.Bijective
      Submission.Section7SisterConcreteGenerators.cyclicCoverToHolonomy) :
    Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      (IsFreeGroup (cyclicCoverModelIntersection hbij L) ∧
          ¬ IsMulCommutative (cyclicCoverModelIntersection hbij L)) ∨
        Nonempty (cyclicCoverModelIntersection hbij L ≃*
          Multiplicative (Fin 2 → ℤ))

/-- The multiplicative form of `ℤ²` has two integral homology
directions. -/
theorem hasTwoIntegralHomologyDirections_multiplicative_finTwoInt :
    HasTwoIntegralHomologyDirections (Multiplicative (Fin 2 → ℤ)) := by
  exact ⟨Abelianization.equivOfComm.symm.toMonoidHom,
    Abelianization.equivOfComm.symm.surjective⟩

/-- Any abstract group isomorphic to `ℤ²` has two integral homology
directions. -/
theorem hasTwoIntegralHomologyDirections_of_mulEquiv_finTwoInt
    {G : Type u} [Group G]
    (e : G ≃* Multiplicative (Fin 2 → ℤ)) :
    HasTwoIntegralHomologyDirections G := by
  have hcomm : IsMulCommutative G := by
    constructor
    constructor
    intro a b
    apply e.injective
    simpa only [map_mul] using mul_comm (e a) (e b)
  letI : IsMulCommutative G := hcomm
  letI : CommGroup G := IsMulCommutative.instCommGroup
  exact ⟨e.toMonoidHom.comp Abelianization.equivOfComm.symm.toMonoidHom,
    e.surjective.comp Abelianization.equivOfComm.symm.surjective⟩

/-- Either branch of the corrected structure alternative gives the direct
two-homology conclusion for every exceptional sister intersection. -/
theorem exceptionalSisterIntersectionsHaveTwoHomology_of_cyclicCoverModel_dichotomy
    (hbij : Function.Bijective
      Submission.Section7SisterConcreteGenerators.cyclicCoverToHolonomy)
    (hstructure :
      ExceptionalCyclicCoverIntersectionsAreFreeOrRankTwoAbelian hbij) :
    ExceptionalSisterIntersectionsHaveTwoHomology sisterSubgroup := by
  intro L hfg hinfinite hproper hindex hexceptional
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection hbij L
  have htwoK : HasTwoIntegralHomologyDirections K := by
    rcases hstructure L hfg hinfinite hproper hindex hexceptional with
      hfreecase | hrank
    · rcases hfreecase with ⟨hfree, hnoncomm⟩
      letI : IsFreeGroup K := hfree
      exact
        hasTwoIntegralHomologyDirections_of_isFreeGroup_of_not_mul_commutative
          K hnoncomm
    · rcases hrank with ⟨eK⟩
      exact hasTwoIntegralHomologyDirections_of_mulEquiv_finTwoInt eK
  exact hasTwoIntegralHomologyDirections_of_mulEquiv
    (((cyclicCoverHolonomyMulEquiv hbij).symm.subgroupMap J).symm)
    htwoK

/-- The corrected explicit-model dichotomy supplies the exact bounded
compact-core interface consumed by the rest of Section 7. -/
theorem infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_twelve_of_cyclicCoverModel_dichotomy
    (hbij : Function.Bijective
      Submission.Section7SisterConcreteGenerators.cyclicCoverToHolonomy)
    (hstructure :
      ExceptionalCyclicCoverIntersectionsAreFreeOrRankTwoAbelian hbij) :
    InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12 :=
  infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_twelve_of_sister
    sisterSubgroup inferInstance sisterSubgroup_index_le_twelve
    (exceptionalSisterIntersectionsHaveTwoHomology_of_cyclicCoverModel_dichotomy
      hbij hstructure)

end

end Submission.Section7SisterIntersectionFibreReduction
