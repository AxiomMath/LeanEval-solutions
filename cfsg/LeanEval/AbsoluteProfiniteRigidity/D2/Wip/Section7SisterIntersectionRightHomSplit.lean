module

public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.Transfer
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionFibreReduction

@[expose] public section

/-!
# The mapping-torus-degree split in the compact-core branch

For the transported sister intersection there are two algebraic cases.  If
the mapping-torus degree vanishes, the subgroup lies in the rank-two free
fibre and Nielsen--Schreier applies.  If it does not vanish, restriction of
the degree map already makes the subgroup's abelianization infinite.  This
file packages those unconditional parts and isolates only the genuine
geometric upgrade from one homology direction to two.
-/

open Group

namespace Submission.Section7SisterIntersectionRightHomSplit

open Submission.BianchiPresentationGenerators
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterConcreteGenerators
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionCompactCore
open Submission.Section7SisterIntersectionFibreReduction
open Submission.SisterBundleMappingTorus

noncomputable section

/-- The automorphism group of an infinite cyclic group has two elements. -/
theorem mulAut_natCard_eq_two_of_infinite_isCyclic
    (C : Type*) [Group C] [Infinite C] [IsCyclic C] :
    Nat.card (MulAut C) = 2 := by
  let eC : C ≃* Multiplicative ℤ :=
    (intCyclicMulEquiv : Multiplicative ℤ ≃* C).symm
  calc
    Nat.card (MulAut C) = Nat.card (MulAut (Multiplicative ℤ)) :=
      Nat.card_congr (MulAut.congr eC)
    _ = Nat.card (Multiplicative (AddAut ℤ)) :=
      Nat.card_congr (MulAutMultiplicative ℤ)
    _ = Nat.card (AddAut ℤ) := rfl
    _ = 2 := by
      rw [Nat.card_eq_fintype_card]
      exact Int.card_fintype_addEquiv

/-- An infinite cyclic finite-index subgroup contained in the center forces
the ambient abelianization to be infinite. -/
theorem abelianization_infinite_of_infinite_cyclic_central_finiteIndex
    {G : Type*} [Group G]
    (C : Subgroup G) [C.FiniteIndex] [Infinite C] [IsCyclic C]
    (hcentral : C ≤ Subgroup.center G) :
    Infinite (Abelianization G) := by
  have hcenter : (Subgroup.center G).FiniteIndex :=
    Subgroup.finiteIndex_of_le hcentral
  letI : (Subgroup.center G).FiniteIndex := hcenter
  let t : G →* Subgroup.center G := MonoidHom.transferCenterPow G
  let r : C →* t.range := t.rangeRestrict.comp C.subtype
  have hn : (Subgroup.center G).index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  have hr : Function.Injective r := by
    intro x y hxy
    have ht : t (x : G) = t (y : G) := by
      exact congrArg Subtype.val hxy
    have ht' : ((t (x : G) : Subgroup.center G) : G) =
        ((t (y : G) : Subgroup.center G) : G) :=
      congrArg Subtype.val ht
    have hp : (x : G) ^ (Subgroup.center G).index =
        (y : G) ^ (Subgroup.center G).index := by
      simpa only [t, MonoidHom.transferCenterPow_apply] using ht'
    have hpC : x ^ (Subgroup.center G).index =
        y ^ (Subgroup.center G).index := by
      exact Subtype.ext hp
    let e : C ≃* Multiplicative ℤ :=
      (intCyclicMulEquiv : Multiplicative ℤ ≃* C).symm
    apply e.injective
    refine (Commute.all (e x) (e y)).eq_of_pow_eq_pow hn ?_
    simpa only [map_pow] using congrArg e hpC
  have hrange : Infinite t.range := Infinite.of_injective r hr
  letI : Infinite t.range := hrange
  letI : IsMulCommutative t.range := by
    constructor
    constructor
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp a.1.2 (b : G)).symm
  letI : CommGroup t.range := IsMulCommutative.instCommGroup
  let q : Abelianization G →* t.range :=
    Abelianization.lift t.rangeRestrict
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨g, rfl⟩ := t.rangeRestrict_surjective z
    exact ⟨Abelianization.of g,
      Abelianization.lift_apply_of t.rangeRestrict g⟩
  exact Infinite.of_surjective q hq

/-- A nontrivial conjugation action on an infinite cyclic normal subgroup
forces a quotient of order two of the ambient abelianization. -/
theorem two_dvd_abelianization_natCard_of_nontrivial_cyclic_conjugation
    {G : Type*} [Group G]
    (C : Subgroup G) [C.Normal] [Infinite C] [IsCyclic C]
    (hconj : ∃ g : G, (MulAut.conjNormal g : MulAut C) ≠ 1) :
    2 ∣ Nat.card (Abelianization G) := by
  let phi : G →* MulAut C := MulAut.conjNormal
  obtain ⟨g, hg⟩ := hconj
  have hcard : Nat.card (MulAut C) = 2 :=
    mulAut_natCard_eq_two_of_infinite_isCyclic C
  obtain ⟨y, hy, hyunique⟩ :=
    (Nat.card_eq_two_iff' (1 : MulAut C)).mp hcard
  have hphiy : phi g = y := hyunique (phi g) hg
  have hsurj : Function.Surjective phi := by
    intro a
    by_cases ha : a = 1
    · exact ⟨1, by simpa [ha]⟩
    · exact ⟨g, hphiy.trans (hyunique a ha).symm⟩
  have hcyclic : IsCyclic (MulAut C) := by
    rw [isCyclic_iff_exists_zpowers_eq_top]
    refine ⟨phi g, eq_top_iff.mpr ?_⟩
    intro a ha
    by_cases ha1 : a = 1
    · simpa [ha1]
    · rw [(hyunique a ha1).trans hphiy.symm]
      exact Subgroup.mem_zpowers _
  letI : IsCyclic (MulAut C) := hcyclic
  letI : CommGroup (MulAut C) := IsCyclic.commGroup
  let q : Abelianization G →* MulAut C := Abelianization.lift phi
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨g, rfl⟩ := hsurj a
    exact ⟨Abelianization.of g, Abelianization.lift_apply_of phi g⟩
  have hdvd := Subgroup.card_dvd_of_surjective hq
  simpa only [hcard] using hdvd

/-- An infinite group whose abelianization has order one or three cannot
have a cyclic subgroup of finite index. -/
theorem finiteIndex_subgroup_not_isCyclic_of_exceptional_abelianization
    {G : Type*} [Group G] [Infinite G]
    (H : Subgroup G) [H.FiniteIndex]
    (hexceptional : Subsingleton (Abelianization G) ∨
      Nat.card (Abelianization G) = 3) :
    ¬ IsCyclic H := by
  intro hcyclicH
  letI : IsCyclic H := hcyclicH
  let C : Subgroup G := H.normalCore
  letI : C.Normal := Subgroup.normalCore_normal H
  letI : C.FiniteIndex := Subgroup.finiteIndex_normalCore H
  have hinfiniteC : Infinite C := by
    rw [← not_finite_iff_infinite]
    intro hfiniteC
    letI : Finite C := hfiniteC
    have hfiniteG : Finite G :=
      (Subgroup.finite_iff_finite_and_finiteIndex C).mpr
        ⟨inferInstance, inferInstance⟩
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite G)) hfiniteG
  letI : Infinite C := hinfiniteC
  have hcyclicC : IsCyclic C :=
    Subgroup.isCyclic_of_le (Subgroup.normalCore_le H)
  letI : IsCyclic C := hcyclicC
  by_cases haction :
      ∃ g : G, (MulAut.conjNormal g : MulAut C) ≠ 1
  · have hdvd : 2 ∣ Nat.card (Abelianization G) :=
      two_dvd_abelianization_natCard_of_nontrivial_cyclic_conjugation
        C haction
    rcases hexceptional with hsubsingleton | hcardthree
    · letI : Subsingleton (Abelianization G) := hsubsingleton
      have hcardone : Nat.card (Abelianization G) = 1 := Nat.card_unique
      norm_num [hcardone] at hdvd
    · norm_num [hcardthree] at hdvd
  · push Not at haction
    have hcentral : C ≤ Subgroup.center G := by
      intro c hc
      rw [Subgroup.mem_center_iff]
      intro g
      let cC : C := ⟨c, hc⟩
      have hfix : (MulAut.conjNormal g : MulAut C) cC = cC := by
        rw [haction g]
        rfl
      have hconj : g * c * g⁻¹ = c := by
        simpa only [MulAut.conjNormal_apply] using
          congrArg Subtype.val hfix
      calc
        g * c = (g * c * g⁻¹) * g := by group
        _ = c * g := by rw [hconj]
    have habInfinite : Infinite (Abelianization G) :=
      abelianization_infinite_of_infinite_cyclic_central_finiteIndex
        C hcentral
    rcases hexceptional with hsubsingleton | hcardthree
    · exact (not_finite_iff_infinite.mpr habInfinite) inferInstance
    · letI : Infinite (Abelianization G) := habInfinite
      have hcardzero : Nat.card (Abelianization G) = 0 :=
        Nat.card_eq_zero_of_infinite
      omega

/-- The mapping-torus degree restricted to a subgroup. -/
def restrictedRightHom (K : Subgroup (CyclicCoverGroup 1)) :
    K →* Multiplicative ℤ :=
  (SemidirectProduct.rightHom :
    CyclicCoverGroup 1 →* Multiplicative ℤ).comp K.subtype

/-- A nonzero mapping-torus degree gives an infinite cyclic subgroup in the
image. -/
theorem restrictedRightHom_range_infinite
    (K : Subgroup (CyclicCoverGroup 1))
    (hdegree : ¬ K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    Infinite (restrictedRightHom K).range := by
  have hex : ∃ x : CyclicCoverGroup 1,
      x ∈ K ∧ x ∉ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker := by
    by_contra hex
    push Not at hex
    exact hdegree hex
  obtain ⟨x, hxK, hxker⟩ := hex
  let xK : K := ⟨x, hxK⟩
  let y : (restrictedRightHom K).range :=
    ⟨restrictedRightHom K xK, ⟨xK, rfl⟩⟩
  have hy : y ≠ 1 := by
    intro hy
    apply hxker
    change restrictedRightHom K xK = 1
    exact congrArg Subtype.val hy
  exact Infinite.of_injective (fun n : ℕ ↦ y ^ n)
    (IsMulTorsionFree.pow_right_injective hy)

/-- Consequently the abelianization is infinite in the nonzero-degree
branch. -/
theorem abelianization_infinite_of_not_le_rightHom_ker
    (K : Subgroup (CyclicCoverGroup 1))
    (hdegree : ¬ K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    Infinite (Abelianization K) := by
  let r : K →* (restrictedRightHom K).range :=
    (restrictedRightHom K).rangeRestrict
  have hr : Function.Surjective r :=
    MonoidHom.rangeRestrict_surjective (restrictedRightHom K)
  let q : Abelianization K →* (restrictedRightHom K).range :=
    Abelianization.lift r
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := hr y
    exact ⟨Abelianization.of x, Abelianization.lift_apply_of r x⟩
  letI : Infinite (restrictedRightHom K).range :=
    restrictedRightHom_range_infinite K hdegree
  exact Infinite.of_surjective q hq

/-- In the zero-degree branch, noncommutativity is the only missing input:
fibre containment itself supplies freeness. -/
theorem hasTwoIntegralHomologyDirections_of_le_rightHom_ker_of_not_comm
    (K : Subgroup (CyclicCoverGroup 1))
    (hdegree : K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker)
    (hnoncomm : ¬ IsMulCommutative K) :
    HasTwoIntegralHomologyDirections K := by
  letI : IsFreeGroup K := isFreeGroup_of_le_fibreKernel K hdegree
  exact
    hasTwoIntegralHomologyDirections_of_isFreeGroup_of_not_mul_commutative
      K hnoncomm

/-- Exceptional ambient abelianization rules out a cyclic transported
sister intersection, independently of its mapping-torus degree. -/
theorem cyclicCoverModelIntersection_not_isCyclic_of_exceptional
    (L : Subgroup PSL3) (hinfinite : Infinite L)
    (hexceptional : Subsingleton (Abelianization L) ∨
      Nat.card (Abelianization L) = 3) :
    ¬ IsCyclic
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L) := by
  intro hcyclicK
  letI : Infinite L := hinfinite
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
  letI : IsCyclic K := hcyclicK
  let H : Subgroup L := sisterSubgroup.subgroupOf L
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  let eHJ : H ≃* J := subgroupOfSwapMulEquiv L sisterSubgroup
  let eJK : J ≃* K :=
    (cyclicCoverHolonomyMulEquiv
      cyclicCoverToHolonomy_bijective).symm.subgroupMap J
  let eHK : H ≃* K := eHJ.trans eJK
  have hcyclicH : IsCyclic H :=
    isCyclic_of_injective eHK.toMonoidHom eHK.injective
  letI : H.FiniteIndex :=
    Subgroup.instFiniteIndex_subgroupOf sisterSubgroup L
  exact
    (finiteIndex_subgroup_not_isCyclic_of_exceptional_abelianization
      H hexceptional) hcyclicH

/-- Exact residual in the zero-degree case. -/
def ExceptionalFibreIntersectionsAreNoncommutative : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      let K := cyclicCoverModelIntersection
        cyclicCoverToHolonomy_bijective L
      K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker →
      ¬ IsMulCommutative K

/-- The zero-degree residual is purely algebraic.  A commutative
fibre-contained intersection would be infinite cyclic and finite index in
the exceptional ambient subgroup.  Its normal core is therefore infinite
cyclic.  A nontrivial conjugation action yields a quotient of order two of
the exceptional abelianization, while a trivial action makes the core
central and transfer yields an infinite abelian quotient.  Both contradict
the allowed abelianizations of orders one and three. -/
theorem exceptionalFibreIntersectionsAreNoncommutative :
    ExceptionalFibreIntersectionsAreNoncommutative := by
  intro L _ hinfinite _ _ hexceptional
  dsimp only
  intro hdegree hcomm
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
  letI : IsFreeGroup K := isFreeGroup_of_le_fibreKernel K hdegree
  exact cyclicCoverModelIntersection_not_isCyclic_of_exceptional
    L hinfinite hexceptional
    (isCyclic_of_isFreeGroup_of_mul_commutative K hcomm)

/-- Exact residual in the nonzero-degree case.  The preceding theorem shows
that this branch already has positive first Betti number; this premise is
only the geometric upgrade to two directions. -/
def ExceptionalNonzeroDegreeIntersectionsHaveTwoHomology : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      let K := cyclicCoverModelIntersection
        cyclicCoverToHolonomy_bijective L
      (¬ K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker) →
      HasTwoIntegralHomologyDirections K

/-- The right-degree split supplies two homology directions for every
exceptional sister intersection. -/
theorem exceptionalSisterIntersectionsHaveTwoHomology_of_rightHomSplit
    (hfibre : ExceptionalFibreIntersectionsAreNoncommutative)
    (hnonzero : ExceptionalNonzeroDegreeIntersectionsHaveTwoHomology) :
    ExceptionalSisterIntersectionsHaveTwoHomology sisterSubgroup := by
  intro L hfg hinfinite hproper hindex hexceptional
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
  have htwoK : HasTwoIntegralHomologyDirections K := by
    by_cases hdegree : K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker
    · exact hasTwoIntegralHomologyDirections_of_le_rightHom_ker_of_not_comm
        K hdegree
          (hfibre L hfg hinfinite hproper hindex hexceptional hdegree)
    · exact hnonzero L hfg hinfinite hproper hindex hexceptional hdegree
  exact hasTwoIntegralHomologyDirections_of_mulEquiv
    (((cyclicCoverHolonomyMulEquiv
      cyclicCoverToHolonomy_bijective).symm.subgroupMap J).symm) htwoK

/-- The compact-core interface needs only the nonzero-degree geometric
input; the zero-degree case is supplied by the proved algebraic obstruction. -/
theorem infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_of_rightHomSplit
    (hnonzero : ExceptionalNonzeroDegreeIntersectionsHaveTwoHomology) :
    InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12 :=
  infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_twelve_of_sister
    sisterSubgroup inferInstance sisterSubgroup_index_le_twelve
      (exceptionalSisterIntersectionsHaveTwoHomology_of_rightHomSplit
        exceptionalFibreIntersectionsAreNoncommutative hnonzero)

end

end Submission.Section7SisterIntersectionRightHomSplit
