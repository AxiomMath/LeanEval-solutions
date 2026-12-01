module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionRightHomSplit
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterReductionSurjective
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

@[expose] public section

open Group

namespace Submission.Section7SisterIntersectionNormalRank

open Submission.Section7BettiHomology
open Submission.Section7BettiHomologyConverse
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.BianchiPresentationGenerators
open Submission.Section7ModelRepresentation
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionCompactCore
open Submission.Section7SisterIntersectionRightHomSplit
open Submission.Section7SisterReductionSurjective
open Submission.SisterBundleMappingTorus

noncomputable section

/-- The canonical torsion-free quotient of the abelianization. -/
def torsionFreeAbelianizationHom {G : Type*} [Group G] :
    G →* Multiplicative (TorsionFreeIntegralHomology G) :=
  (AddMonoidHom.toMultiplicativeRight
    (QuotientAddGroup.mk' (AddCommGroup.torsion
      (Additive (Abelianization G))))).comp Abelianization.of

theorem mem_torsionFreeAbelianizationHom_ker_iff
    {G : Type*} [Group G] (x : G) :
    x ∈ (torsionFreeAbelianizationHom (G := G)).ker ↔
      Additive.ofMul (Abelianization.of x) ∈
        AddCommGroup.torsion (Additive (Abelianization G)) := by
  change Multiplicative.ofAdd
      (QuotientAddGroup.mk' (AddCommGroup.torsion
        (Additive (Abelianization G)))
        (Additive.ofMul (Abelianization.of x))) = 1 ↔ _
  change (↑(Additive.ofMul (Abelianization.of x)) :
      TorsionFreeIntegralHomology G) = 0 ↔ _
  exact QuotientAddGroup.eq_zero_iff _

theorem torsionFreeAbelianizationHom_ker_characteristic
    {G : Type*} [Group G] :
    (torsionFreeAbelianizationHom (G := G)).ker.Characteristic := by
  rw [Subgroup.characteristic_iff_comap_le]
  intro e x hx
  change e x ∈ (torsionFreeAbelianizationHom (G := G)).ker at hx
  rw [mem_torsionFreeAbelianizationHom_ker_iff] at hx ⊢
  let ea : Additive (Abelianization G) ≃+
      Additive (Abelianization G) := e.abelianizationCongr.toAdditive
  have hea : ea (Additive.ofMul (Abelianization.of x)) =
      Additive.ofMul (Abelianization.of (e x)) := by
    change Additive.ofMul
      (e.abelianizationCongr (Abelianization.of x)) = _
    rw [abelianizationCongr_of]
  have hcomap := AddEquiv.comap_torsion ea
  rw [← hcomap]
  rw [AddSubgroup.mem_comap]
  exact hea.symm ▸ hx

/-- The torsion-free abelianization map is onto. -/
theorem torsionFreeAbelianizationHom_surjective
    {G : Type*} [Group G] :
    Function.Surjective (torsionFreeAbelianizationHom (G := G)) := by
  intro y
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective
    (AddCommGroup.torsion (Additive (Abelianization G))) y.toAdd
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  refine ⟨g, ?_⟩
  apply Multiplicative.toAdd.injective
  change (↑(Additive.ofMul (Abelianization.of g)) :
      TorsionFreeIntegralHomology G) = y.toAdd
  have hgAdd : Additive.ofMul (Abelianization.of g) = a :=
    congrArg Additive.ofMul hg
  rw [hgAdd]
  exact ha

/-- Inside a normal subgroup, the torsion kernel of its abelianization
remains normal in the ambient group. -/
def ambientTorsionFreeKernel {G : Type*} [Group G]
    (H : Subgroup G) : Subgroup G :=
  Subgroup.map H.subtype
    (torsionFreeAbelianizationHom (G := H)).ker

theorem ambientTorsionFreeKernel_normal
    {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    (ambientTorsionFreeKernel H).Normal := by
  letI : (torsionFreeAbelianizationHom (G := H)).ker.Characteristic :=
    torsionFreeAbelianizationHom_ker_characteristic
  exact ConjAct.normal_of_characteristic_of_normal

/-- An infinite finitely generated abelianization has positive torsion-free
rank. -/
theorem integralFirstBettiNumber_pos_of_infinite_abelianization
    (G : Type*) [Group G] [Group.FG G]
    (hinfinite : Infinite (Abelianization G)) :
    0 < integralFirstBettiNumber G := by
  let A := Additive (Abelianization G)
  let Q := TorsionFreeIntegralHomology G
  have hof : Function.Surjective
      (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  letI : Group.FG (Abelianization G) := Group.fg_of_surjective hof
  letI : AddGroup.FG A :=
    AddGroup.fg_iff_mul_fg.mpr (inferInstance : Group.FG (Abelianization G))
  letI : Module.Finite ℤ A := AddMonoid.FG.to_moduleFinite_int
  letI : Module.Finite ℤ Q := by infer_instance
  letI : Module.Free ℤ Q := Module.free_iff_isTorsionFree.mpr inferInstance
  rw [integralFirstBettiNumber, Module.finrank_pos_iff_of_free]
  by_contra hnontrivial
  rw [not_nontrivial_iff_subsingleton] at hnontrivial
  letI : Subsingleton Q := hnontrivial
  have htorsion : AddCommGroup.torsion A = ⊤ := by
    apply top_unique
    intro a ha
    apply (QuotientAddGroup.eq_zero_iff a).mp
    exact Subsingleton.elim _ _
  have htorsionA : IsAddTorsion A :=
    AddCommGroup.torsion_eq_top_iff.mp htorsion
  letI : Finite A := AddCommGroup.finite_of_fg_isAddTorsion A htorsionA
  have hfinite : Finite (Abelianization G) :=
    Finite.of_injective Additive.ofMul Additive.ofMul.injective
  exact (not_finite_iff_infinite.mpr hinfinite) hfinite

/-- The exceptional alternatives (trivial or order-three abelianization)
descend through arbitrary quotients. -/
theorem exceptional_abelianization_quotient
    {G : Type*} [Group G] (D : Subgroup G) [D.Normal]
    (hexceptional : Subsingleton (Abelianization G) ∨
      Nat.card (Abelianization G) = 3) :
    Subsingleton (Abelianization (G ⧸ D)) ∨
      Nat.card (Abelianization (G ⧸ D)) = 3 := by
  let pi : G →* G ⧸ D := QuotientGroup.mk' D
  let api : Abelianization G →* Abelianization (G ⧸ D) :=
    Abelianization.map pi
  have hpi : Function.Surjective pi := QuotientGroup.mk'_surjective D
  have hapi : Function.Surjective api := by
    intro y
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, hg⟩ := hpi z
    refine ⟨Abelianization.of g, ?_⟩
    calc
      api (Abelianization.of g) = Abelianization.of (pi g) :=
        Abelianization.map_of pi g
      _ = Abelianization.of z := congrArg Abelianization.of hg
      _ = y := hz
  rcases hexceptional with hsub | hcard
  · left
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := hapi x
    obtain ⟨b, rfl⟩ := hapi y
    exact congrArg api (hsub.elim a b)
  · have hfiniteG : Finite (Abelianization G) :=
      Nat.finite_of_card_ne_zero (by omega)
    letI : Finite (Abelianization G) := hfiniteG
    letI : Finite (Abelianization (G ⧸ D)) :=
      Finite.of_surjective api hapi
    have hdvd : Nat.card (Abelianization (G ⧸ D)) ∣ 3 := by
      simpa only [hcard] using Subgroup.card_dvd_of_surjective hapi
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with hone | hthree
    · left
      exact (Nat.card_eq_one_iff_unique.mp hone).1
    · exact Or.inr hthree

/-- A normal finite-index subgroup of positive first Betti number inside an
ambient group with exceptional abelianization has at least two integral
homology directions. -/
theorem hasTwoIntegralHomologyDirections_of_normal_finiteIndex_of_positive
    {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (hfg : Group.FG H)
    (hpositive : 0 < integralFirstBettiNumber H)
    (hexceptional : Subsingleton (Abelianization G) ∨
      Nat.card (Abelianization G) = 3) :
    HasTwoIntegralHomologyDirections H := by
  letI : Group.FG H := hfg
  by_contra hnotTwo
  have hnotRankTwo : ¬ 2 ≤ integralFirstBettiNumber H := by
    intro htwo
    exact hnotTwo
      (hasTwoIntegralHomologyDirections_of_two_le_integralFirstBettiNumber
        H htwo)
  have hrank : integralFirstBettiNumber H = 1 := by omega
  let A := Additive (Abelianization H)
  let Q := TorsionFreeIntegralHomology H
  have hof : Function.Surjective
      (Abelianization.of : H →* Abelianization H) :=
    QuotientGroup.mk_surjective
  letI : Group.FG (Abelianization H) := Group.fg_of_surjective hof
  letI : AddGroup.FG A :=
    AddGroup.fg_iff_mul_fg.mpr (inferInstance : Group.FG (Abelianization H))
  letI : Module.Finite ℤ A := AddMonoid.FG.to_moduleFinite_int
  letI : Module.Finite ℤ Q := by infer_instance
  letI : Module.Free ℤ Q := Module.free_iff_isTorsionFree.mpr inferInstance
  have hfinrankQ : Module.finrank ℤ Q = 1 := by
    simpa only [integralFirstBettiNumber, Q] using hrank
  obtain ⟨eQ⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hfinrankQ
  let em : Multiplicative ℤ ≃* Multiplicative Q :=
    eQ.toAddEquiv.toMultiplicative
  have hcyclicQ : IsCyclic (Multiplicative Q) :=
    isCyclic_of_surjective em.toMonoidHom em.surjective
  have hinfiniteQ : Infinite (Multiplicative Q) :=
    Infinite.of_injective em em.injective
  let tau : H →* Multiplicative Q :=
    torsionFreeAbelianizationHom
  have htau : Function.Surjective tau :=
    torsionFreeAbelianizationHom_surjective
  let K0 : Subgroup H := tau.ker
  let D : Subgroup G := ambientTorsionFreeKernel H
  have hDnormal : D.Normal := ambientTorsionFreeKernel_normal H
  letI : D.Normal := hDnormal
  let pi : G →* G ⧸ D := QuotientGroup.mk' D
  let f : H →* G ⧸ D := pi.comp H.subtype
  let P : Subgroup (G ⧸ D) := f.range
  have hker : f.ker = K0 := by
    ext h
    change pi (h : G) = 1 ↔ tau h = 1
    change (h : G) ∈ pi.ker ↔ h ∈ tau.ker
    rw [QuotientGroup.ker_mk']
    change (h : G) ∈ D ↔ h ∈ K0
    constructor
    · rintro ⟨k, hk, hkh⟩
      have heq : k = h := by
        apply Subtype.ext
        exact hkh
      change tau k = 1 at hk
      change tau h = 1
      simpa only [heq] using hk
    · intro hh
      exact ⟨h, hh, rfl⟩
  let eker : H ⧸ f.ker ≃* H ⧸ K0 :=
    QuotientGroup.quotientMulEquivOfEq hker
  let eP : P ≃* Multiplicative Q :=
    (QuotientGroup.quotientKerEquivRange f).symm.trans
      (eker.trans (QuotientGroup.quotientKerEquivOfSurjective tau htau))
  have hcyclicP : IsCyclic P :=
    isCyclic_of_surjective eP.symm.toMonoidHom eP.symm.surjective
  have hinfiniteP : Infinite P :=
    Infinite.of_injective eP.symm eP.symm.injective
  have hrange : P = Subgroup.map pi H := by
    apply le_antisymm
    · rintro y ⟨h, rfl⟩
      exact ⟨h, h.2, rfl⟩
    · rintro y ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  have hPindex : P.index ∣ H.index := by
    rw [hrange]
    exact Subgroup.index_map_dvd H (QuotientGroup.mk'_surjective D)
  have hPindex0 : P.index ≠ 0 := by
    intro hzero
    have : H.index = 0 := Nat.eq_zero_of_zero_dvd (hzero ▸ hPindex)
    exact Subgroup.FiniteIndex.index_ne_zero this
  letI : P.FiniteIndex := Subgroup.finiteIndex_iff.mpr hPindex0
  have hinfiniteQuotient : Infinite (G ⧸ D) :=
    Infinite.of_injective (fun p : P ↦ (p : G ⧸ D)) Subtype.val_injective
  letI : Infinite (G ⧸ D) := hinfiniteQuotient
  have hexceptionalQuotient :
      Subsingleton (Abelianization (G ⧸ D)) ∨
        Nat.card (Abelianization (G ⧸ D)) = 3 :=
    exceptional_abelianization_quotient D hexceptional
  exact
    (finiteIndex_subgroup_not_isCyclic_of_exceptional_abelianization
      P hexceptionalQuotient) hcyclicP

/-- Mod-two reduction descends projectively because the target center is
trivial. -/
def projectiveReductionHom : PSL3 →* SL2F4 :=
  QuotientGroup.lift (Subgroup.center SL3) reductionHom (by
    intro A hA
    have hcenter : reductionHom A ∈ Subgroup.center SL2F4 :=
      specialLinearModelHom_maps_center f4Root f4Root_spec hA
    rw [center_sl2f4_eq_bot, Subgroup.mem_bot] at hcenter
    exact hcenter)

theorem projectiveReductionHom_comp_project :
    projectiveReductionHom.comp project = reductionHom := by
  unfold projectiveReductionHom project
  apply QuotientGroup.lift_comp_mk'

theorem projectiveReductionHom_surjective :
    Function.Surjective projectiveReductionHom := by
  intro y
  obtain ⟨A, hA⟩ := reductionHom_surjective y
  refine ⟨project A, ?_⟩
  have hcomp := DFunLike.congr_fun projectiveReductionHom_comp_project A
  exact hcomp.trans hA

theorem project_comap_sisterSubgroup_eq_sisterSL :
    Subgroup.comap project sisterSubgroup = sisterSL := by
  rw [sisterSubgroup]
  apply Subgroup.comap_map_eq_self
  rw [show project.ker = Subgroup.center SL3 by
    change (QuotientGroup.mk' (Subgroup.center SL3)).ker =
      Subgroup.center SL3
    exact QuotientGroup.ker_mk' (Subgroup.center SL3)]
  exact center_sl3_le_sisterSL

/-- The fixed sister subgroup is exactly the inverse image of the
order-five subgroup under projective mod-two reduction. -/
theorem sisterSubgroup_eq_comap_projectiveReductionHom :
    sisterSubgroup =
      Subgroup.comap projectiveReductionHom
        (Subgroup.zpowers orderFiveSL) := by
  ext x
  obtain ⟨A, rfl⟩ :=
    QuotientGroup.mk'_surjective (Subgroup.center SL3) x
  change A ∈ Subgroup.comap project sisterSubgroup ↔
    projectiveReductionHom (project A) ∈ Subgroup.zpowers orderFiveSL
  rw [project_comap_sisterSubgroup_eq_sisterSL]
  have hcomp : projectiveReductionHom (project A) = reductionHom A := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun projectiveReductionHom_comp_project A
  rw [hcomp]
  rfl

/-- The concrete target SL₂(F₄) is simple: its center is trivial, so it
is isomorphic to the rank-two projective special linear group. -/
theorem sl2f4_isSimpleGroup : IsSimpleGroup SL2F4 := by
  letI : IsSimpleGroup
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F4) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by
      rw [card_f4])
  let e :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F4 ≃* SL2F4 :=
    (QuotientGroup.quotientMulEquivOfEq center_sl2f4_eq_bot).trans
      QuotientGroup.quotientBot
  exact e.symm.isSimpleGroup

/-- In a proper subgroup of SL₂(F₄), intersection with the distinguished
order-five subgroup is normal. -/
theorem orderFive_intersection_normal_of_ne_top
    (Q : Subgroup SL2F4) (hQ : Q ≠ ⊤) :
    ((Subgroup.zpowers orderFiveSL).subgroupOf Q).Normal := by
  let P : Subgroup SL2F4 := Subgroup.zpowers orderFiveSL
  let R : Subgroup Q := P.subgroupOf Q
  let I : Subgroup P := Q.subgroupOf P
  have hI : I = ⊥ ∨ I = ⊤ := by
    letI : Fact (Nat.Prime (Nat.card P)) := ⟨by
      change Nat.Prime (Nat.card (Subgroup.zpowers orderFiveSL))
      rw [card_orderFiveSubgroup]
      exact Nat.prime_five⟩
    exact Subgroup.eq_bot_or_eq_top_of_prime_card I
  rcases hI with hIbot | hItop
  · have hRbot : R = ⊥ := by
      apply le_antisymm
      · intro x hx
        rw [Subgroup.mem_bot]
        let xp : P := ⟨(x : Q), hx⟩
        have hxp : xp ∈ I := by
          change (xp : SL2F4) ∈ Q
          exact x.property
        rw [hIbot, Subgroup.mem_bot] at hxp
        have hv : (xp : SL2F4) = 1 :=
          congrArg (fun z : P => (z : SL2F4)) hxp
        apply Subtype.ext
        exact hv
      · exact bot_le
    change R.Normal
    rw [hRbot]
    infer_instance
  · have hPQ : P ≤ Q := Subgroup.subgroupOf_eq_top.mp hItop
    have hRcard : Nat.card R = 5 := by
      calc
        Nat.card R = Nat.card P :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPQ).toEquiv
        _ = 5 := card_orderFiveSubgroup
    have hRindex_dvd : R.index ∣ 12 := by
      change P.relIndex Q ∣ 12
      simpa only [P, orderFiveSubgroup_index] using
        Subgroup.relIndex_dvd_index_of_le hPQ
    have hRindex0 : R.index ≠ 0 :=
      Subgroup.FiniteIndex.index_ne_zero
    have hmul : R.index * Q.index = 12 := by
      change P.relIndex Q * Q.index = 12
      simpa only [P, orderFiveSubgroup_index] using
        Subgroup.relIndex_mul_index hPQ
    have hRindex_ne_twelve : R.index ≠ 12 := by
      intro h
      norm_num [h] at hmul
      exact hQ hmul
    have hRindex_lt : R.index < 12 := by
      have hle := Nat.le_of_dvd (by norm_num : 0 < 12) hRindex_dvd
      omega
    letI : IsSimpleGroup SL2F4 := sl2f4_isSimpleGroup
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hRindex_ne_six : R.index ≠ 6 := by
      intro h
      have hQi : Q.index = 2 := by
        norm_num [h] at hmul
        omega
      have hQnormal : Q.Normal := Subgroup.normal_of_index_eq_two hQi
      rcases hQnormal.eq_bot_or_eq_top with hbot | htop
      · have hone : orderFiveSL = 1 := by
          rw [← Subgroup.mem_bot]
          rw [← hbot]
          exact hPQ (Subgroup.mem_zpowers orderFiveSL)
        exact orderFiveSL_ne_one hone
      · exact hQ htop
    have hRindex_le_four : R.index ≤ 4 := by
      interval_cases hRi : R.index <;>
        norm_num [hRi] at hRindex_dvd
      all_goals omega
    have hPgroup : IsPGroup 5 R := by
      apply IsPGroup.of_card (n := 1)
      simpa only [hRcard, pow_one]
    have hnotdvd : ¬ 5 ∣ R.index := by
      omega
    let S5 : Sylow 5 Q := hPgroup.toSylow hnotdvd
    have hSylowDiv : Nat.card (Sylow 5 Q) ∣ R.index := by
      simpa only [S5, IsPGroup.toSylow_coe] using
        Sylow.card_dvd_index S5
    have hRindexPos : 0 < R.index := Nat.pos_of_ne_zero hRindex0
    have hSylowLe : Nat.card (Sylow 5 Q) ≤ R.index :=
      Nat.le_of_dvd hRindexPos hSylowDiv
    have hSylowMod : Nat.card (Sylow 5 Q) ≡ 1 [MOD 5] :=
      card_sylow_modEq_one 5 Q
    have hSylowCard : Nat.card (Sylow 5 Q) = 1 := by
      change Nat.card (Sylow 5 Q) % 5 = 1 % 5 at hSylowMod
      omega
    letI : Subsingleton (Sylow 5 Q) :=
      (Nat.card_eq_one_iff_unique.mp hSylowCard).1
    have hnormal : (S5 : Subgroup Q).Normal :=
      Sylow.normal_of_subsingleton S5
    simpa only [S5, IsPGroup.toSylow_coe] using hnormal

/-- If a subgroup has proper mod-two image, its literal sister intersection
is normal inside it. -/
theorem sisterIntersection_normal_of_reduction_range_ne_top
    (L : Subgroup PSL3)
    (hproperImage :
      (projectiveReductionHom.comp L.subtype).range ≠ ⊤) :
    (sisterSubgroup.subgroupOf L).Normal := by
  let f : L →* SL2F4 := projectiveReductionHom.comp L.subtype
  let Q : Subgroup SL2F4 := f.range
  let R : Subgroup Q := (Subgroup.zpowers orderFiveSL).subgroupOf Q
  have hRnormal : R.Normal :=
    orderFive_intersection_normal_of_ne_top Q hproperImage
  letI : R.Normal := hRnormal
  have hcomapNormal :
      (Subgroup.comap f.rangeRestrict R).Normal := inferInstance
  have heq :
      Subgroup.comap f.rangeRestrict R =
        sisterSubgroup.subgroupOf L := by
    ext x
    change projectiveReductionHom (x : PSL3) ∈
        Subgroup.zpowers orderFiveSL ↔
      (x : PSL3) ∈ sisterSubgroup
    rw [sisterSubgroup_eq_comap_projectiveReductionHom]
    rfl
  rw [← heq]
  exact hcomapNormal

/-- Every nonzero-degree sister intersection with proper mod-two image has
two integral homology directions. -/
theorem hasTwo_of_nonzeroDegree_of_reduction_range_ne_top
    (L : Subgroup PSL3) (hfg : Group.FG L)
    (hexceptional : Subsingleton (Abelianization L) ∨
      Nat.card (Abelianization L) = 3)
    (hproperImage :
      (projectiveReductionHom.comp L.subtype).range ≠ ⊤)
    (hdegree :
      let K := cyclicCoverModelIntersection
        cyclicCoverToHolonomy_bijective L
      ¬ K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    HasTwoIntegralHomologyDirections
      (cyclicCoverModelIntersection
        cyclicCoverToHolonomy_bijective L) := by
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
  let H : Subgroup L := sisterSubgroup.subgroupOf L
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  let eHJ : H ≃* J := subgroupOfSwapMulEquiv L sisterSubgroup
  let eJK : J ≃* K :=
    (cyclicCoverHolonomyMulEquiv
      cyclicCoverToHolonomy_bijective).symm.subgroupMap J
  let eHK : H ≃* K := eHJ.trans eJK
  letI : H.FiniteIndex :=
    Subgroup.instFiniteIndex_subgroupOf sisterSubgroup L
  have hHfg : Group.FG H := by
    letI : Group.FG L := hfg
    exact Subgroup.fg_of_index_ne_zero H
  have hKInfiniteAb : Infinite (Abelianization K) :=
    abelianization_infinite_of_not_le_rightHom_ker K hdegree
  have hHInfiniteAb : Infinite (Abelianization H) :=
    Infinite.of_injective eHK.abelianizationCongr.symm
      eHK.abelianizationCongr.symm.injective
  have hpositive : 0 < integralFirstBettiNumber H :=
    integralFirstBettiNumber_pos_of_infinite_abelianization
      H hHInfiniteAb
  have hHnormal : H.Normal :=
    sisterIntersection_normal_of_reduction_range_ne_top L hproperImage
  letI : H.Normal := hHnormal
  have htwoH : HasTwoIntegralHomologyDirections H :=
    hasTwoIntegralHomologyDirections_of_normal_finiteIndex_of_positive
      H hHfg hpositive hexceptional
  exact hasTwoIntegralHomologyDirections_of_mulEquiv eHK htwoH

end

end Submission.Section7SisterIntersectionNormalRank
