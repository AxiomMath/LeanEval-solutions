module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionNormalRank
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7TorsionFreeConjugationRank
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7BettiModTwoRankFive
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CentralTorsionFreeTransfer
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7FifthPowerFixedClass
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7TrivialActionCentral
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionEquivalenceFiveTransport

@[expose] public section

/-!
# The rank-five witness in the full projective-reduction-image branch

When the projective reduction image is all of `SL₂(F₄)`, the literal
sister intersection maps onto its distinguished subgroup of order five.
A nonzero mapping-torus degree selects a lift of its generator with a
nonzero fifth power.  The resulting fixed torsion-free homology class and
the simple quotient action force a normal index-five subgroup with at
least 32 elements in its mod-two abelianization.
-/

open Group

namespace Submission.Section7SisterFullImageRankFive

open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionEquivalenceFiveTransport
open Submission.Section7BettiHomology
open Submission.Section7BettiModTwoRankFive
open Submission.Section7FifthPowerFixedClass
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterConcreteGenerators
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionCompactCore
open Submission.Section7SisterIntersectionNormalRank
open Submission.Section7SisterIntersectionRightHomSplit
open Submission.Section7TorsionFreeConjugationRank
open Submission.Section7TrivialActionCentral
open Submission.SisterBundleMappingTorus

noncomputable section

abbrev FiveSubgroup := Subgroup.zpowers orderFiveSL

def orderFiveRestriction {G : Type*} [Group G]
    (f : G →* SL2F4) :
    Subgroup.comap f FiveSubgroup →* FiveSubgroup :=
  (f.comp (Subgroup.comap f FiveSubgroup).subtype).codRestrict
    FiveSubgroup (fun x ↦ x.property)

theorem orderFiveRestriction_surjective {G : Type*} [Group G]
    (f : G →* SL2F4) (hf : Function.Surjective f) :
    Function.Surjective (orderFiveRestriction f) := by
  intro y
  obtain ⟨x, hx⟩ := hf (y : SL2F4)
  have hxH : x ∈ Subgroup.comap f FiveSubgroup := by
    change f x ∈ FiveSubgroup
    rw [hx]
    exact y.property
  refine ⟨⟨x, hxH⟩, ?_⟩
  exact Subtype.ext hx

theorem fiveSubgroup_pow_five (x : FiveSubgroup) : x ^ 5 = 1 := by
  have h : x ^ Nat.card FiveSubgroup = 1 := pow_card_eq_one'
  rwa [show Nat.card FiveSubgroup = 5 from card_orderFiveSubgroup] at h

theorem exists_generator_with_nontrivial_degree
    {G : Type*} [Group G] (f : G →* SL2F4)
    (hf : Function.Surjective f)
    (d : Subgroup.comap f FiveSubgroup →* Multiplicative ℤ)
    (hd : ∃ u, d u ≠ 1) :
    ∃ t : Subgroup.comap f FiveSubgroup,
      orderFiveRestriction f t = ⟨orderFiveSL, Subgroup.mem_zpowers _⟩ ∧
      d t ≠ 1 := by
  obtain ⟨s, hs⟩ := orderFiveRestriction_surjective f hf
    ⟨orderFiveSL, Subgroup.mem_zpowers _⟩
  by_cases hds : d s ≠ 1
  · exact ⟨s, hs, hds⟩
  · obtain ⟨u, hu⟩ := hd
    let t := s * u ^ 5
    have hut : (d u) ^ 5 ≠ 1 := by
      intro hpow
      have hfinite : IsOfFinOrder (d u) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, hpow⟩
      exact hu (IsOfFinOrder.eq_one' hfinite)
    refine ⟨t, ?_, ?_⟩
    · rw [map_mul, map_pow, fiveSubgroup_pow_five, mul_one]
      exact hs
    · dsimp only [t]
      rw [map_mul, map_pow]
      rw [not_ne_iff.mp hds, one_mul]
      exact hut

def modPowerAbelianizationCongr
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    ModPowerAbelianization G n ≃* ModPowerAbelianization H n :=
  QuotientGroup.congr
    (powMonoidHom n : Abelianization G →* Abelianization G).range
    (powMonoidHom n : Abelianization H →* Abelianization H).range
    e.abelianizationCongr
    (MulEquiv.map_range_powMonoidHom e.abelianizationCongr n)

theorem modPowerAbelianization_natCard_eq_of_mulEquiv
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    Nat.card (ModPowerAbelianization G n) =
      Nat.card (ModPowerAbelianization H n) :=
  Nat.card_congr (modPowerAbelianizationCongr e n).toEquiv

def kernelInsideFive {G : Type*} [Group G] (f : G →* SL2F4) :
    Subgroup (Subgroup.comap f FiveSubgroup) :=
  f.ker.subgroupOf (Subgroup.comap f FiveSubgroup)

theorem kernel_le_fiveComap {G : Type*} [Group G] (f : G →* SL2F4) :
    f.ker ≤ Subgroup.comap f FiveSubgroup := by
  intro x hx
  change f x ∈ FiveSubgroup
  rw [MonoidHom.mem_ker.mp hx]
  exact Subgroup.one_mem _

theorem kernelInsideFive_eq_restriction_ker
    {G : Type*} [Group G] (f : G →* SL2F4) :
    kernelInsideFive f = (orderFiveRestriction f).ker := by
  ext x
  change (x : G) ∈ f.ker ↔ orderFiveRestriction f x = 1
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    apply Subtype.ext
    exact hx
  · intro hx
    exact congrArg Subtype.val hx

theorem kernelInsideFive_normal {G : Type*} [Group G]
    (f : G →* SL2F4) : (kernelInsideFive f).Normal := by
  rw [kernelInsideFive_eq_restriction_ker]
  infer_instance

theorem kernelInsideFive_index
    {G : Type*} [Group G] (f : G →* SL2F4)
    (hf : Function.Surjective f) :
    (kernelInsideFive f).index = 5 := by
  rw [kernelInsideFive_eq_restriction_ker, Subgroup.index_ker]
  have hrange : (orderFiveRestriction f).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (orderFiveRestriction_surjective f hf)
  rw [hrange]
  calc
    Nat.card (⊤ : Subgroup FiveSubgroup) = Nat.card FiveSubgroup :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    _ = 5 := card_orderFiveSubgroup

theorem normalIndexFiveModTwoRankFiveWitness_of_kernel_card
    {G : Type} [Group G] (f : G →* SL2F4)
    (hf : Function.Surjective f)
    (hcard : 32 ≤ Nat.card (ModPowerAbelianization f.ker 2)) :
    NormalIndexFiveModTwoRankFiveWitness
      (Subgroup.comap f FiveSubgroup) := by
  let N : Subgroup (Subgroup.comap f FiveSubgroup) := kernelInsideFive f
  let eNC : N ≃* f.ker :=
    Subgroup.subgroupOfEquivOfLe (kernel_le_fiveComap f)
  have hcardEq : Nat.card (ModPowerAbelianization N 2) =
      Nat.card (ModPowerAbelianization f.ker 2) :=
    modPowerAbelianization_natCard_eq_of_mulEquiv eNC 2
  refine ⟨N, kernelInsideFive_normal f, kernelInsideFive_index f hf, ?_⟩
  rwa [hcardEq]

def kernelToFiveComap {G : Type*} [Group G] (f : G →* SL2F4) :
    f.ker →* Subgroup.comap f FiveSubgroup :=
  f.ker.subtype.codRestrict _
    (fun x ↦ kernel_le_fiveComap f x.property)

theorem torsionFreeConjugationAction_all_eq_one_of_simple_quotient
    {G S : Type*} [Group G] [Group S] [IsSimpleGroup S]
    (f : G →* S) (hf : Function.Surjective f)
    (t : G) (htf : f t ≠ 1)
    (htaction : torsionFreeConjugationAction f.ker t = 1) :
    ∀ g : G, torsionFreeConjugationAction f.ker g = 1 := by
  let A : Subgroup G := (torsionFreeConjugationAction f.ker).ker
  have hCA : f.ker ≤ A := by
    intro c hc
    rw [MonoidHom.mem_ker]
    let cC : f.ker := ⟨c, hc⟩
    simpa only [cC] using torsionFreeConjugationAction_of_mem f.ker cC
  have hAnormal : A.Normal := by infer_instance
  let B : Subgroup S := Subgroup.map f A
  have hBnormal : B.Normal := hAnormal.map f hf
  letI : B.Normal := hBnormal
  have hBne : B ≠ ⊥ := by
    intro hB
    have htA : t ∈ A := by
      change torsionFreeConjugationAction f.ker t = 1
      exact htaction
    have hftB : f t ∈ B := ⟨t, htA, rfl⟩
    rw [hB, Subgroup.mem_bot] at hftB
    exact htf hftB
  have hBtop : B = ⊤ := by
    rcases hBnormal.eq_bot_or_eq_top with hbot | htop
    · exact (hBne hbot).elim
    · exact htop
  have hAtop : A = ⊤ := by
    have hcomap : Subgroup.comap f (Subgroup.map f A) = A :=
      Subgroup.comap_map_eq_self hCA
    change Subgroup.map f A = ⊤ at hBtop
    rw [hBtop, Subgroup.comap_top] at hcomap
    exact hcomap.symm
  intro g
  have hg : g ∈ A := by rw [hAtop]; exact Subgroup.mem_top g
  exact MonoidHom.mem_ker.mp hg

theorem sisterIntersection_eq_comap_projectiveReduction
    (L : Subgroup PSL3) :
    sisterSubgroup.subgroupOf L =
      Subgroup.comap (projectiveReductionHom.comp L.subtype) FiveSubgroup := by
  ext x
  change (x : PSL3) ∈ sisterSubgroup ↔
    projectiveReductionHom (x : PSL3) ∈ FiveSubgroup
  rw [sisterSubgroup_eq_comap_projectiveReductionHom]
  rfl

theorem normalIndexFiveModTwoRankFiveWitness_of_fullImage_of_nonzeroDegree_of_action
    (L : Subgroup PSL3) (hfg : Group.FG L)
    (hfull : (projectiveReductionHom.comp L.subtype).range = ⊤)
    (hdegree :
      let K := cyclicCoverModelIntersection
        cyclicCoverToHolonomy_bijective L
      ¬ K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker)
    (hnotall : ∀ q : TorsionFreeIntegralHomology
        (projectiveReductionHom.comp L.subtype).ker, q ≠ 0 →
      ¬ ∀ g : L, torsionFreeConjugationAction
        (projectiveReductionHom.comp L.subtype).ker g = 1) :
    NormalIndexFiveModTwoRankFiveWitness
      (sisterSubgroup.subgroupOf L) := by
  let f : L →* SL2F4 := projectiveReductionHom.comp L.subtype
  have hf : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    simpa only [f] using hfull
  have hH : sisterSubgroup.subgroupOf L =
      Subgroup.comap f FiveSubgroup := by
    simpa only [f] using sisterIntersection_eq_comap_projectiveReduction L
  let H : Subgroup L := sisterSubgroup.subgroupOf L
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  let eHJ : H ≃* J := subgroupOfSwapMulEquiv L sisterSubgroup
  let eJK : J ≃* K :=
    (cyclicCoverHolonomyMulEquiv
      cyclicCoverToHolonomy_bijective).symm.subgroupMap J
  let eHK : H ≃* K := eHJ.trans eJK
  let e0K : Subgroup.comap f FiveSubgroup ≃* K :=
    (MulEquiv.subgroupCongr hH).symm.trans eHK
  let d : Subgroup.comap f FiveSubgroup →* Multiplicative ℤ :=
    (restrictedRightHom K).comp e0K.toMonoidHom
  have hd : ∃ u, d u ≠ 1 := by
    have hex : ∃ x : CyclicCoverGroup 1,
        x ∈ K ∧ x ∉ (SemidirectProduct.rightHom :
          CyclicCoverGroup 1 →* Multiplicative ℤ).ker := by
      by_contra hex
      push Not at hex
      exact hdegree hex
    obtain ⟨x, hxK, hxker⟩ := hex
    let xK : K := ⟨x, hxK⟩
    let u : Subgroup.comap f FiveSubgroup := e0K.symm xK
    refine ⟨u, ?_⟩
    change restrictedRightHom K (e0K u) ≠ 1
    have heu : e0K u = xK := by simp only [u, e0K, MulEquiv.apply_symm_apply]
    rw [heu]
    intro hx
    apply hxker
    change restrictedRightHom K xK = 1
    exact hx
  obtain ⟨t, htgen, htdegree⟩ :=
    exists_generator_with_nontrivial_degree f hf d hd
  have hft : f (t : L) = orderFiveSL := by
    exact congrArg Subtype.val htgen
  have hftne : f (t : L) ≠ 1 := hft.symm ▸ orderFiveSL_ne_one
  have ht5 : (t : L) ^ 5 ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_pow, hft, orderFiveSL_pow_five]
  let dC : f.ker →* Multiplicative ℤ :=
    d.comp (kernelToFiveComap f)
  have hdC : dC (fifthPowerElement f.ker (t : L) ht5) ≠ 1 := by
    have helem : kernelToFiveComap f
        (fifthPowerElement f.ker (t : L) ht5) = t ^ 5 := by
      apply Subtype.ext
      rfl
    rw [show dC (fifthPowerElement f.ker (t : L) ht5) =
        d (kernelToFiveComap f
          (fifthPowerElement f.ker (t : L) ht5)) by rfl,
      helem, map_pow]
    intro hpow
    have hfinite : IsOfFinOrder (d t) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, hpow⟩
    exact htdegree (IsOfFinOrder.eq_one' hfinite)
  let q : TorsionFreeIntegralHomology f.ker :=
    fifthPowerTorsionFreeClass f.ker (t : L) ht5
  have hq : q ≠ 0 := by
    exact fifthPowerTorsionFreeClass_ne_zero f.ker (t : L) ht5 dC hdC
  have hqfix : AddEquiv.toMultiplicative.symm
      (torsionFreeConjugationAction f.ker (t : L)) q = q := by
    exact fifthPowerTorsionFreeClass_fixed f.ker (t : L) ht5
  letI : f.ker.FiniteIndex := Subgroup.finiteIndex_ker f
  have hCfg : Group.FG f.ker := by
    letI : Group.FG L := hfg
    exact Subgroup.fg_of_index_ne_zero f.ker
  by_cases haction : torsionFreeConjugationAction f.ker (t : L) = 1
  · letI : IsSimpleGroup SL2F4 := sl2f4_isSimpleGroup
    have hall : ∀ g : L, torsionFreeConjugationAction f.ker g = 1 :=
      torsionFreeConjugationAction_all_eq_one_of_simple_quotient
        f hf (t : L) hftne haction
    exact (hnotall q hq hall).elim
  · have hrank : 5 ≤ integralFirstBettiNumber f.ker :=
      five_le_integralFirstBettiNumber_of_conjugation
        f.ker hCfg (t : L) ht5 haction q hq hqfix
    letI : Group.FG f.ker := hCfg
    have hcard : 32 ≤ Nat.card (ModPowerAbelianization f.ker 2) :=
      thirtyTwo_le_modPowerAbelianization_two_of_five_le_betti
        f.ker hrank
    rw [hH]
    exact normalIndexFiveModTwoRankFiveWitness_of_kernel_card f hf hcard

/-- In the exceptional-abelianization cases, the full-image rank-five
witness follows without a separate hypothesis on the conjugation action. -/
theorem normalIndexFiveModTwoRankFiveWitness_of_fullImage_of_nonzeroDegree
    (L : Subgroup PSL3) (hfg : Group.FG L)
    (hexceptional : Subsingleton (Abelianization L) ∨
      Nat.card (Abelianization L) = 3)
    (hfull : (projectiveReductionHom.comp L.subtype).range = ⊤)
    (hdegree :
      let K := cyclicCoverModelIntersection
        cyclicCoverToHolonomy_bijective L
      ¬ K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    NormalIndexFiveModTwoRankFiveWitness
      (sisterSubgroup.subgroupOf L) := by
  apply
    normalIndexFiveModTwoRankFiveWitness_of_fullImage_of_nonzeroDegree_of_action
      L hfg hfull hdegree
  intro q hq
  let f : L →* SL2F4 := projectiveReductionHom.comp L.subtype
  letI : Group.FG L := hfg
  letI : f.ker.FiniteIndex := Subgroup.finiteIndex_ker f
  exact
    nontrivial_torsionFree_conjugation_of_exceptional
      f.ker q hq hexceptional

/-- A nonzero-degree literal sister intersection either has two integral
homology directions or carries the normal index-five/mod-two rank-five
witness. -/
theorem hasTwo_or_normalIndexFiveModTwoRankFiveWitness_of_nonzeroDegree
    (L : Subgroup PSL3) (hfg : Group.FG L)
    (hexceptional : Subsingleton (Abelianization L) ∨
      Nat.card (Abelianization L) = 3)
    (hdegree :
      let K := cyclicCoverModelIntersection
        cyclicCoverToHolonomy_bijective L
      ¬ K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    HasTwoIntegralHomologyDirections (sisterSubgroup.subgroupOf L) ∨
      NormalIndexFiveModTwoRankFiveWitness
        (sisterSubgroup.subgroupOf L) := by
  by_cases hfull :
      (projectiveReductionHom.comp L.subtype).range = ⊤
  · exact Or.inr
      (normalIndexFiveModTwoRankFiveWitness_of_fullImage_of_nonzeroDegree
        L hfg hexceptional hfull hdegree)
  · apply Or.inl
    let H : Subgroup L := sisterSubgroup.subgroupOf L
    let K : Subgroup (CyclicCoverGroup 1) :=
      cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
    let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
    let eHJ : H ≃* J := subgroupOfSwapMulEquiv L sisterSubgroup
    let eJK : J ≃* K :=
      (cyclicCoverHolonomyMulEquiv
        cyclicCoverToHolonomy_bijective).symm.subgroupMap J
    let eHK : H ≃* K := eHJ.trans eJK
    have htwoK : HasTwoIntegralHomologyDirections K :=
      hasTwo_of_nonzeroDegree_of_reduction_range_ne_top
        L hfg hexceptional hfull hdegree
    exact hasTwoIntegralHomologyDirections_of_mulEquiv eHK.symm htwoK

end

end Submission.Section7SisterFullImageRankFive
