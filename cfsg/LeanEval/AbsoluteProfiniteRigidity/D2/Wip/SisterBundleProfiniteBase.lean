module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleFiniteIndexCompletion
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoCompletionSeparation
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoCompletionEpimorphism
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompactRangeCompletion
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleFibreContainingSubgroup

@[expose] public section

open CategoryTheory Group

namespace Submission.SisterBundleProfiniteBase

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionSurjection
open AbsoluteProfiniteRigidity.SubgroupSeparability
open Submission.CompactRangeCompletion
open Submission.ContinuousProfiniteHopf
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleCompletionSeparation
open Submission.SisterBundleFiniteIndexCompletion
open Submission.SisterBundleFibreContainingSubgroup
open Submission.SisterBundleIndexTwoCompletionSeparation
open Submission.SisterBundleIndexTwoCompletionEpimorphism
open Submission.SisterBundleAbelianization
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleModPower
open Submission.Section7PowerAbelianizationWitness

noncomputable section

abbrev Z := Multiplicative ℤ
abbrev Completion (G : Type) [Group G] := profiniteCompletion G

theorem baseScaleHom_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (baseScaleHom n) := by
  intro x y hxy
  apply Multiplicative.toAdd.injective
  have hxy' := congrArg Multiplicative.toAdd hxy
  simp only [baseScaleHom_toAdd] at hxy'
  exact mul_left_cancel₀ (by exact_mod_cast hn) hxy'

theorem baseScaleHom_range_index (n : ℕ) :
    (baseScaleHom n).range.index = n := by
  rw [baseScaleHom_eq_powMonoidHom, ← baseModHom_ker,
    Subgroup.index_ker]
  have hrange : (baseModHom n).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (baseModHom_surjective n)
  rw [hrange]
  calc
    Nat.card (↑(⊤ : Subgroup (Multiplicative (ZMod n)))) =
        Nat.card (Multiplicative (ZMod n)) :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    _ = Nat.card (ZMod n) := Nat.card_congr Multiplicative.toAdd
    _ = n := Nat.card_zmod n

theorem completionMap_baseScaleHom_injective
    {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (completionMap (baseScaleHom n)) := by
  let H : Subgroup Z := (baseScaleHom n).range
  have hHindex : H.index = n := baseScaleHom_range_index n
  letI : H.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (hHindex.trans_ne hn)
  let e : Z ≃* H := MonoidHom.ofInjective (baseScaleHom_injective hn)
  let E : Completion Z ≃ₜ* Completion H :=
    completionContinuousMulEquivOfMulEquiv e
  let I : Completion H →* Completion Z :=
    (completionMap H.subtype).hom.toMonoidHom
  have hcomp :
      completionMap (baseScaleHom n) =
        completionMap e.toMonoidHom ≫ completionMap H.subtype := by
    rw [← completionMap_comp]
    congr
  intro x y hxy
  apply E.injective
  apply completionMap_subtype_injective_of_finiteIndex H
  have hx := ConcreteCategory.congr_hom hcomp x
  have hy := ConcreteCategory.congr_hom hcomp y
  exact hx.symm.trans (hxy.trans hy)

theorem completion_multiplicativeInt_pow_injective
    {n : ℕ} (hn : n ≠ 0) :
    Function.Injective
      (fun z : Completion Z => z ^ n) := by
  have hmap :
      (fun z : Completion Z ↦ (completionMap (baseScaleHom n)).hom z) =
        fun z ↦ z ^ n := by
    apply Continuous.ext_on
      (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk Z))
      (completionMap (baseScaleHom n)).hom.continuous_toFun
      (continuous_pow n)
    rintro _ ⟨z, rfl⟩
    change (completionMap (baseScaleHom n)).hom
        (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Z) z) =
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Z) z) ^ n
    rw [completionMap_eta, baseScaleHom_eq_powMonoidHom]
    exact (ProfiniteGrp.ProfiniteCompletion.eta (.mk Z)).hom.map_pow z n
  intro x y hxy
  apply completionMap_baseScaleHom_injective hn
  simpa only [congrFun hmap x, congrFun hmap y] using hxy

theorem completion_multiplicativeInt_isMulTorsionFree :
    IsMulTorsionFree (Completion Z) := by
  constructor
  intro n hn x y _ hxy
  exact completion_multiplicativeInt_pow_injective hn hxy

theorem completion_multiplicativeInt_isMulCommutative :
    IsMulCommutative (Completion Z) := by
  let eta : Z →* Completion Z :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk Z)).hom
  have hdense : Dense (Set.range eta) :=
    ProfiniteGrp.ProfiniteCompletion.denseRange (.mk Z)
  have heta (z : Z) (y : Completion Z) : eta z * y = y * eta z := by
    have hfun :
        (fun w : Completion Z ↦ eta z * w) =
          fun w ↦ w * eta z := by
      apply Continuous.ext_on hdense
        (continuous_const.mul continuous_id)
        (continuous_id.mul continuous_const)
      rintro _ ⟨w, rfl⟩
      change eta z * eta w = eta w * eta z
      rw [← eta.map_mul, ← eta.map_mul, mul_comm]
    exact congrFun hfun y
  constructor
  constructor
  intro x y
  have hfun :
      (fun z : Completion Z ↦ z * y) =
        fun z ↦ y * z := by
    apply Continuous.ext_on hdense
      (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_id)
    rintro _ ⟨z, rfl⟩
    change eta z * y = y * eta z
    exact heta z y
  exact congrFun hfun x

theorem cyclicCover_one_hom_to_completionInt_factors_base
    (q : CyclicCoverGroup 1 →* Completion Z) :
    q = (q.comp SemidirectProduct.inr).comp
      SemidirectProduct.rightHom := by
  letI : IsMulCommutative (Completion Z) :=
    completion_multiplicativeInt_isMulCommutative
  letI : CommGroup (Completion Z) := IsMulCommutative.instCommGroup
  let r : TorsionQuotient 1 × Z →* Completion Z :=
    cyclicCoverCommFactor 1 q
  have hr (t : TorsionQuotient 1) : r (t, 1) = 1 := by
    apply completion_multiplicativeInt_pow_injective
      (n := 5) (by norm_num)
    calc
      (r (t, 1)) ^ 5 = r ((t, 1) ^ 5) := (r.map_pow (t, 1) 5).symm
      _ = r (1, 1) := by
        rw [Prod.pow_mk, one_pow,
          show t ^ 5 = 1 by
            simpa only [torsionQuotient_one_natCard] using
              (pow_card_eq_one' (x := t))]
      _ = 1 := r.map_one
      _ = (1 : Completion Z) ^ 5 := by simp
  have hfactor : r.comp (cyclicCoverAbelianHom 1) = q :=
    cyclicCoverCommFactor_comp 1 q
  apply SemidirectProduct.hom_ext
  · ext x
    have hx := DFunLike.congr_fun hfactor
      (SemidirectProduct.inl (FreeGroup.of x))
    change r (cyclicCoverTorsionHom 1
        (SemidirectProduct.inl (FreeGroup.of x)), 1) =
      q (SemidirectProduct.inl (FreeGroup.of x)) at hx
    rw [hr] at hx
    simpa using hx.symm
  · rfl

def completionBaseDiscrete
    (F : Completion (CyclicCoverGroup 1) →* Completion Z) :
    Z →* Completion Z :=
  ((F.comp (ProfiniteGrp.ProfiniteCompletion.eta
    (.mk (CyclicCoverGroup 1))).hom).comp SemidirectProduct.inr)

theorem completionBaseDiscrete_hasCompactRangeClosure
    (F : Completion (CyclicCoverGroup 1) →* Completion Z) :
    HasCompactRangeClosure (completionBaseDiscrete F) :=
  isClosed_closure.isCompact

noncomputable def completionBaseFactor
    (F : Completion (CyclicCoverGroup 1) →* Completion Z) :
    Completion Z →* Completion Z :=
  continuousExtension (completionBaseDiscrete F)
    (completionBaseDiscrete_hasCompactRangeClosure F)

theorem completionBaseFactor_continuous
    (F : Completion (CyclicCoverGroup 1) →* Completion Z) :
    Continuous (completionBaseFactor F) := by
  exact continuous_continuousExtension _
    (completionBaseDiscrete_hasCompactRangeClosure F)

@[simp] theorem completionBaseFactor_eta
    (F : Completion (CyclicCoverGroup 1) →* Completion Z) (z : Z) :
    completionBaseFactor F
        (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Z) z) =
      F (ProfiniteGrp.ProfiniteCompletion.etaFn
        (.mk (CyclicCoverGroup 1)) (SemidirectProduct.inr z)) := by
  exact continuousExtension_eta _
    (completionBaseDiscrete_hasCompactRangeClosure F) z

theorem completion_hom_to_completionInt_factors_base
    (F : Completion (CyclicCoverGroup 1) →* Completion Z)
    (hF : Continuous F) :
    F = (completionBaseFactor F).comp
      (completionMap
        (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Z)).hom.toMonoidHom := by
  apply continuous_extension_unique hF
    ((completionBaseFactor_continuous F).comp
      (completionMap
        (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Z)).hom.continuous_toFun)
  intro g
  change F (ProfiniteGrp.ProfiniteCompletion.etaFn
      (.mk (CyclicCoverGroup 1)) g) =
    completionBaseFactor F
      ((completionMap
        (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Z)).hom
          (ProfiniteGrp.ProfiniteCompletion.etaFn
            (.mk (CyclicCoverGroup 1)) g))
  rw [completionMap_eta]
  have hfactor := cyclicCover_one_hom_to_completionInt_factors_base
    (F.comp (ProfiniteGrp.ProfiniteCompletion.eta
      (.mk (CyclicCoverGroup 1))).hom)
  have hg := DFunLike.congr_fun hfactor g
  change F (ProfiniteGrp.ProfiniteCompletion.etaFn
      (.mk (CyclicCoverGroup 1)) g) =
    F (ProfiniteGrp.ProfiniteCompletion.etaFn
      (.mk (CyclicCoverGroup 1))
        (SemidirectProduct.inr (SemidirectProduct.rightHom g))) at hg
  simpa only [MonoidHom.comp_apply, completionBaseFactor_eta] using hg

theorem rightHom_surjective : Function.Surjective
    (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Z) := by
  intro z
  exact ⟨SemidirectProduct.inr z, by simp⟩

theorem rightImage_index_ne_zero_of_finiteIndex
    (J : Subgroup (CyclicCoverGroup 1)) [J.FiniteIndex] :
    (Subgroup.map SemidirectProduct.rightHom J).index ≠ 0 := by
  have hdvd : (Subgroup.map SemidirectProduct.rightHom J).index ∣ J.index :=
    Subgroup.index_map_dvd J rightHom_surjective
  intro hzero
  exact Subgroup.FiniteIndex.index_ne_zero (H := J)
    (Nat.eq_zero_of_zero_dvd (hzero ▸ hdvd))

theorem rightImage_scale_degree_ne_zero
    (J : Subgroup (CyclicCoverGroup 1)) [J.FiniteIndex]
    (d : ℕ)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range) : d ≠ 0 := by
  have hindex := rightImage_index_ne_zero_of_finiteIndex J
  rw [himage, baseScaleHom_range_index] at hindex
  exact hindex

noncomputable def normalizedSubgroupBaseHom
    (J : Subgroup (CyclicCoverGroup 1)) (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range) : J →* Z := by
  let e : Z ≃* (baseScaleHom d).range :=
    MonoidHom.ofInjective (baseScaleHom_injective hd)
  let r : J →* Z :=
    (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Z).comp J.subtype
  let r' : J →* (baseScaleHom d).range :=
    r.codRestrict (baseScaleHom d).range (fun j ↦ by
      rw [← himage]
      exact ⟨j, j.property, rfl⟩)
  exact e.symm.toMonoidHom.comp r'

theorem normalizedSubgroupBaseHom_surjective
    (J : Subgroup (CyclicCoverGroup 1)) (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range) :
    Function.Surjective (normalizedSubgroupBaseHom J d hd himage) := by
  let e : Z ≃* (baseScaleHom d).range :=
    MonoidHom.ofInjective (baseScaleHom_injective hd)
  intro z
  have hz : (e z : Z) ∈ Subgroup.map SemidirectProduct.rightHom J := by
    rw [himage]
    exact (e z).property
  obtain ⟨g, hgJ, hg⟩ := hz
  let j : J := ⟨g, hgJ⟩
  refine ⟨j, ?_⟩
  change e.symm ⟨SemidirectProduct.rightHom g, _⟩ = z
  apply e.injective
  rw [e.apply_symm_apply]
  exact Subtype.ext hg

theorem normalizedSubgroupBaseHom_eq_one_iff
    (J : Subgroup (CyclicCoverGroup 1)) (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range) (j : J) :
    normalizedSubgroupBaseHom J d hd himage j = 1 ↔
      SemidirectProduct.rightHom (j : CyclicCoverGroup 1) = 1 := by
  let e : Z ≃* (baseScaleHom d).range :=
    MonoidHom.ofInjective (baseScaleHom_injective hd)
  change e.symm ⟨SemidirectProduct.rightHom (j : CyclicCoverGroup 1), _⟩ =
      1 ↔ _
  constructor
  · intro h
    have he := congrArg e h
    simpa using congrArg Subtype.val he
  · intro h
    calc
      e.symm ⟨SemidirectProduct.rightHom
          (j : CyclicCoverGroup 1), _⟩ = e.symm 1 := by
        congr 1
        exact Subtype.ext h
      _ = 1 := e.symm.map_one

/-- A chosen lift of the positive generator splits the normalized base map. -/
noncomputable def normalizedSubgroupBaseSection
    (J : Subgroup (CyclicCoverGroup 1)) (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range) : Z →* J :=
  zpowersHom J (Classical.choose
    (normalizedSubgroupBaseHom_surjective J d hd himage
      (Multiplicative.ofAdd 1)))

theorem normalizedSubgroupBaseHom_comp_section
    (J : Subgroup (CyclicCoverGroup 1)) (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range) :
    (normalizedSubgroupBaseHom J d hd himage).comp
        (normalizedSubgroupBaseSection J d hd himage) =
      MonoidHom.id Z := by
  rw [MonoidHom.ext_mint_iff]
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply,
    normalizedSubgroupBaseSection, zpowersHom_apply]
  simpa using Classical.choose_spec
    (normalizedSubgroupBaseHom_surjective J d hd himage
      (Multiplicative.ofAdd 1))

/-- The intersection of a subgroup of the mapping torus with its free
fibre, written as a subgroup of the fibre. -/
def fibreIntersection
    (J : Subgroup (CyclicCoverGroup 1)) : Subgroup FibreGroup :=
  Subgroup.comap SemidirectProduct.inl J

/-- The kernel of the mapping-torus projection is its free fibre. -/
def rightHomKernelEquivFibre :
    (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Z).ker ≃*
      FibreGroup where
  toFun x := x.1.left
  invFun x := ⟨SemidirectProduct.inl x, by simp⟩
  left_inv x := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · simp
    · change 1 = x.1.right
      exact x.property.symm
  right_inv x := rfl
  map_mul' x y := by
    change x.1.left * _ = x.1.left * y.1.left
    have hx : x.1.right = 1 := x.property
    rw [hx]
    simp

/-- The normalized kernel in a finite-index mapping-torus subgroup is its
literal intersection with the ambient free fibre. -/
def normalizedKernelEquivFibreIntersection
    (J : Subgroup (CyclicCoverGroup 1)) (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range) :
    (normalizedSubgroupBaseHom J d hd himage).ker ≃*
      fibreIntersection J where
  toFun x := ⟨x.1.1.left, by
    change SemidirectProduct.inl x.1.1.left ∈ J
    have hr : x.1.1.right = 1 :=
      (normalizedSubgroupBaseHom_eq_one_iff J d hd himage x.1).mp
        x.property
    have heq : SemidirectProduct.inl x.1.1.left = x.1.1 := by
      apply SemidirectProduct.ext
      · simp
      · simpa [hr]
    rw [heq]
    exact x.1.property⟩
  invFun x :=
    let j : J := ⟨SemidirectProduct.inl x.1, by
      change SemidirectProduct.inl x.1 ∈ J
      exact x.property⟩
    ⟨j, by
      change normalizedSubgroupBaseHom J d hd himage j = 1
      rw [normalizedSubgroupBaseHom_eq_one_iff]
      simp [j]⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply SemidirectProduct.ext
    · simp
    · have hr : x.1.1.right = 1 :=
        (normalizedSubgroupBaseHom_eq_one_iff J d hd himage x.1).mp
          x.property
      simpa [hr]
  right_inv x := by
    apply Subtype.ext
    rfl
  map_mul' x y := by
    apply Subtype.ext
    change x.1.1.left * _ = x.1.1.left * y.1.1.left
    have hx : x.1.1.right = 1 :=
      (normalizedSubgroupBaseHom_eq_one_iff J d hd himage x.1).mp
        x.property
    rw [hx]
    simp

theorem rightHomKernel_fg : Group.FG
    (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Z).ker := by
  exact Group.fg_of_surjective
    (f := rightHomKernelEquivFibre.symm.toMonoidHom)
    rightHomKernelEquivFibre.symm.surjective

theorem normalizedSubgroupBaseKernel_fg
    (J : Subgroup (CyclicCoverGroup 1)) [J.FiniteIndex]
    (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range) :
    Group.FG (normalizedSubgroupBaseHom J d hd himage).ker := by
  let K : Subgroup FibreGroup := fibreIntersection J
  letI : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by
    dsimp only [K, fibreIntersection]
    rw [Subgroup.index_comap]
    exact Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp
      (Subgroup.isFiniteRelIndex_of_finiteIndex
        (H := J) (K := SemidirectProduct.inl.range)))
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  exact Group.fg_of_surjective
    (f := (normalizedKernelEquivFibreIntersection J d hd himage).symm.toMonoidHom)
    (normalizedKernelEquivFibreIntersection J d hd himage).symm.surjective

theorem exists_surjective_completionFibreKernelMap
    (J : Subgroup (CyclicCoverGroup 1)) (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range)
    (P : Completion (CyclicCoverGroup 1) →* Completion J)
    (hPcontinuous : Continuous P)
    (hPsurjective : Function.Surjective P) :
    ∃ f :
      (completionMap
        (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Z)).hom.ker →*
        (completionMap
          (normalizedSubgroupBaseHom J d hd himage)).hom.ker,
      Continuous f ∧ Function.Surjective f := by
  let qG : CyclicCoverGroup 1 →* Z := SemidirectProduct.rightHom
  let qJ : J →* Z := normalizedSubgroupBaseHom J d hd himage
  let qGhat : Completion (CyclicCoverGroup 1) →* Completion Z :=
    (completionMap qG).hom.toMonoidHom
  let qJhat : Completion J →* Completion Z :=
    (completionMap qJ).hom.toMonoidHom
  let T : Completion (CyclicCoverGroup 1) →* Completion Z :=
    qJhat.comp P
  have hTcontinuous : Continuous T :=
    (completionMap qJ).hom.continuous_toFun.comp hPcontinuous
  have hTsurjective : Function.Surjective T :=
    (completionMap_surjective qJ
      (normalizedSubgroupBaseHom_surjective J d hd himage)).comp
        hPsurjective
  have hfactor : T = (completionBaseFactor T).comp qGhat :=
    completion_hom_to_completionInt_factors_base T hTcontinuous
  have hAsurjective : Function.Surjective (completionBaseFactor T) := by
    intro z
    obtain ⟨x, hx⟩ := hTsurjective z
    refine ⟨qGhat x, ?_⟩
    exact (DFunLike.congr_fun hfactor x).symm.trans hx
  have hAinjective : Function.Injective (completionBaseFactor T) :=
    completion_injective_of_continuous_surjective Z
      (completionBaseFactor T) (completionBaseFactor_continuous T)
      hAsurjective
  have hmapsKernel (x : qGhat.ker) : P x ∈ qJhat.ker := by
    change qJhat (P x) = 1
    change T x = 1
    rw [DFunLike.congr_fun hfactor
      (x : Completion (CyclicCoverGroup 1))]
    change completionBaseFactor T (qGhat x) = 1
    rw [x.property, map_one]
  let f : qGhat.ker →* qJhat.ker :=
    (P.domRestrict qGhat.ker).codRestrict qJhat.ker hmapsKernel
  refine ⟨f, ?_, ?_⟩
  · exact (hPcontinuous.comp continuous_subtype_val).subtype_mk hmapsKernel
  intro y
  obtain ⟨x, hx⟩ := hPsurjective (y : Completion J)
  have hTx : T x = 1 := by
    change qJhat (P x) = 1
    rw [hx]
    exact y.property
  have hqGx : qGhat x = 1 := by
    apply hAinjective
    calc
      completionBaseFactor T (qGhat x) = T x :=
        (DFunLike.congr_fun hfactor x).symm
      _ = 1 := hTx
      _ = completionBaseFactor T 1 :=
        (completionBaseFactor T).map_one.symm
  let xK : qGhat.ker := ⟨x, hqGx⟩
  refine ⟨xK, ?_⟩
  exact Subtype.ext hx

/-- The common kernel of all homomorphisms from a finitely generated group
to one fixed finite target. -/
def finiteTargetKernelFG
    (G F : Type) [Group G] [Group F] : Subgroup G :=
  ⨅ f : G →* F, f.ker

theorem finiteTargetKernelFG_le_ker
    (G F : Type) [Group G] [Group F] (f : G →* F) :
    finiteTargetKernelFG G F ≤ f.ker :=
  iInf_le _ f

theorem finiteTargetKernelFG_finiteIndex
    (G F : Type) [Group G] [Group.FG G] [Group F] [Finite F] :
    (finiteTargetKernelFG G F).FiniteIndex := by
  letI : Finite (G →* F) :=
    Submission.StrongCompleteAttempt.finite_monoidHom_of_fg
  unfold finiteTargetKernelFG
  apply Subgroup.finiteIndex_iInf
  intro f
  infer_instance

theorem finiteTargetKernelFG_characteristic
    (G F : Type) [Group G] [Group F] :
    (finiteTargetKernelFG G F).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro e x hx
  change e x ∈ finiteTargetKernelFG G F
  rw [finiteTargetKernelFG, Subgroup.mem_iInf]
  intro f
  change f (e x) = 1
  exact finiteTargetKernelFG_le_ker G F
    (f.comp e.toMonoidHom) hx

/-- A finitely generated kernel of a split epimorphism inherits its full
profinite topology from the ambient group.  This is the elementary
finite-target-law proof of the cofinality statement used for mapping tori. -/
theorem exists_ambient_finiteIndexNormal_comap_le_of_split_fg_kernel
    {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) (s : Q →* G)
    (hsplit : q.comp s = MonoidHom.id Q)
    [Group.FG q.ker]
    (N : FiniteIndexNormalSubgroup q.ker) :
    ∃ M : FiniteIndexNormalSubgroup G,
      Subgroup.comap q.ker.subtype M.toSubgroup ≤ N.toSubgroup := by
  let F := q.ker ⧸ N.toSubgroup
  letI : Finite F := inferInstance
  let D : Subgroup q.ker := finiteTargetKernelFG q.ker F
  letI : D.FiniteIndex := finiteTargetKernelFG_finiteIndex q.ker F
  letI : D.Characteristic := finiteTargetKernelFG_characteristic q.ker F
  let D' : Subgroup G := Subgroup.map q.ker.subtype D
  letI : D'.Normal := ConjAct.normal_of_characteristic_of_normal
  let S : Subgroup G := s.range
  let L : Subgroup G := D' ⊔ S
  have hDL : Subgroup.comap q.ker.subtype L ≤ D := by
    intro x hx
    change (x : G) ∈ D' ⊔ S at hx
    rw [Subgroup.mem_sup_of_normal_left] at hx
    rcases hx with ⟨d, hd, z, hz, hdz⟩
    rcases hd with ⟨y, hy, rfl⟩
    rcases hz with ⟨a, rfl⟩
    have hqa : q (s a) = 1 := by
      calc
        q (s a) = q ((y : G) * s a) := by
          rw [map_mul, y.property, one_mul]
        _ = q (x : G) := congrArg q hdz
        _ = 1 := x.property
    have hs := DFunLike.congr_fun hsplit a
    change q (s a) = a at hs
    have ha : a = 1 := hs.symm.trans hqa
    subst a
    simp only [map_one, mul_one] at hdz
    have hyx : y = x := Subtype.ext hdz
    rwa [← hyx]
  have hLfinite : L.FiniteIndex := by
    let quotientMap : (q.ker ⧸ D) → (G ⧸ L) :=
      Quotient.map' q.ker.subtype (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        change (q.ker.subtype a)⁻¹ * q.ker.subtype b ∈ D' ⊔ S
        apply (show D' ≤ D' ⊔ S from le_sup_left)
        refine ⟨a⁻¹ * b, hab, ?_⟩
        exact map_mul q.ker.subtype a⁻¹ b)
    have hsurj : Function.Surjective quotientMap := by
      intro x
      refine Quotient.inductionOn' x ?_
      intro g
      let h0 : G := g * (s (q g))⁻¹
      have hh0 : q h0 = 1 := by
        dsimp [h0]
        rw [map_mul, map_inv]
        have hs := DFunLike.congr_fun hsplit (q g)
        change q (s (q g)) = q g at hs
        rw [hs, mul_inv_cancel]
      let h : q.ker := ⟨h0, hh0⟩
      refine ⟨QuotientGroup.mk h, ?_⟩
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      have hdecomp : (h : G) * s (q g) = g := by
        dsimp [h, h0]
        group
      rw [← hdecomp]
      change (h : G)⁻¹ * ((h : G) * s (q g)) ∈ L
      rw [inv_mul_cancel_left]
      have hsL : s (q g) ∈ L := by
        change s (q g) ∈ D' ⊔ S
        exact (show S ≤ D' ⊔ S from le_sup_right) ⟨q g, rfl⟩
      simpa only [map_inv, inv_mul_cancel_left] using hsL
    letI : Finite (q.ker ⧸ D) := inferInstance
    letI : Finite (G ⧸ L) := Finite.of_surjective quotientMap hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  letI : L.FiniteIndex := hLfinite
  let M : FiniteIndexNormalSubgroup G :=
    FiniteIndexNormalSubgroup.ofSubgroup L.normalCore
  refine ⟨M, ?_⟩
  intro x hx
  have hxD : x ∈ D := hDL (L.normalCore_le hx)
  have hxker := finiteTargetKernelFG_le_ker q.ker F
    (QuotientGroup.mk' N.toSubgroup) hxD
  change (QuotientGroup.mk' N.toSubgroup) x =
    (1 : q.ker ⧸ N.toSubgroup) at hxker
  exact (QuotientGroup.eq_one_iff x).mp hxker

/-- The completion of a finitely generated kernel embeds in the completion
of a split ambient extension. -/
theorem completionMap_ker_subtype_injective_of_split_fg
    {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) (s : Q →* G)
    (hsplit : q.comp s = MonoidHom.id Q)
    [Group.FG q.ker] :
    Function.Injective (completionMap q.ker.subtype) := by
  let etaK : q.ker →* Completion q.ker :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk q.ker)).hom
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let F : Completion q.ker →* Completion G :=
    (completionMap q.ker.subtype).hom.toMonoidHom
  change Function.Injective F
  rw [← F.ker_eq_bot_iff]
  apply le_antisymm
  · intro x hx
    have hx1 : x = 1 := by
      by_contra hxne
      have h1U : (1 : Completion q.ker) ∈
          ({x} : Set (Completion q.ker))ᶜ := by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
          Ne.symm hxne
      obtain ⟨U, hU⟩ :=
        ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
          isOpen_compl_singleton h1U
      have hxU : x ∉ U.toSubgroup := by
        intro hxU
        exact (hU hxU) rfl
      let N : FiniteIndexNormalSubgroup q.ker :=
        U.toFiniteIndexNormalSubgroup.comap etaK
      obtain ⟨M, hM⟩ :=
        exists_ambient_finiteIndexNormal_comap_le_of_split_fg_kernel
          q s hsplit N
      let V : OpenNormalSubgroup (Completion G) :=
        completionOpenNormalOfFiniteIndexNormal G M
      let A : Subgroup (Completion q.ker) :=
        Subgroup.comap F V.toSubgroup
      have hAOpen : IsOpen (A : Set (Completion q.ker)) := by
        change IsOpen (F ⁻¹' (V.toSubgroup : Set (Completion G)))
        exact V.isOpen.preimage
          (completionMap q.ker.subtype).hom.continuous_toFun
      have hAU : A ≤ U.toSubgroup := by
        apply openSubgroup_le_of_comap_eta_le q.ker hAOpen
          (Subgroup.isClosed_of_isOpen U.toSubgroup U.isOpen)
        intro k hk
        change F (etaK k) ∈ V.toSubgroup at hk
        have hcompat : F (etaK k) = etaG (q.ker.subtype k) := by
          dsimp only [F, etaK, etaG]
          exact completionMap_eta q.ker.subtype k
        have hk' : etaG (q.ker.subtype k) ∈ V.toSubgroup := by
          rw [← hcompat]
          exact hk
        have hkM : q.ker.subtype k ∈ M.toSubgroup := by
          rw [← completionOpenNormalOfFiniteIndexNormal_comap_eta G M]
          exact hk'
        have hkN : k ∈ N.toSubgroup := hM hkM
        change etaK k ∈ U.toSubgroup
        change k ∈ Subgroup.comap etaK U.toSubgroup
        exact hkN
      apply hxU
      apply hAU
      change F x ∈ V.toSubgroup
      change F x = 1 at hx
      rw [hx]
      exact V.one_mem
    simpa only [Subgroup.mem_bot] using hx1
  · exact bot_le

/-- Profinite completion is exact at the kernel of a split epimorphism.
The proof uses the explicit continuous adjustment
`x ↦ x * s(q(x))⁻¹` and density of the discrete source. -/
theorem completionMap_range_eq_kernel_of_split
    {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) (s : Q →* G)
    (hsplit : q.comp s = MonoidHom.id Q) :
    ((completionMap q.ker.subtype).hom.toMonoidHom).range =
      (completionMap q).hom.ker := by
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let etaK : q.ker →* Completion q.ker :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk q.ker)).hom
  let qhat : Completion G →* Completion Q :=
    (completionMap q).hom.toMonoidHom
  let shat : Completion Q →* Completion G :=
    (completionMap s).hom.toMonoidHom
  let ihat : Completion q.ker →* Completion G :=
    (completionMap q.ker.subtype).hom.toMonoidHom
  let R : Subgroup (Completion G) := ihat.range
  have hRclosed : IsClosed (R : Set (Completion G)) :=
    (completionMap q.ker.subtype).hom.continuous_toFun.isClosedMap.isClosed_range
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change qhat (ihat x) = 1
    have hzero : qhat.comp ihat = 1 := by
      have hcomp : Continuous (qhat.comp ihat) :=
        (completionMap q).hom.continuous_toFun.comp
          (completionMap q.ker.subtype).hom.continuous_toFun
      apply continuous_extension_unique hcomp continuous_const
      intro k
      change qhat (ihat (etaK k)) = 1
      rw [show ihat (etaK k) = etaG (k : G) by
        exact completionMap_eta q.ker.subtype k]
      change (completionMap q).hom
          (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) (k : G)) = 1
      rw [completionMap_eta, k.property]
      exact (ProfiniteGrp.ProfiniteCompletion.eta (.mk Q)).hom.map_one
    exact DFunLike.congr_fun hzero x
  · intro x hx
    have hadjustContinuous : Continuous
        (fun y : Completion G ↦ y * (shat (qhat y))⁻¹) :=
      continuous_id.mul
        (((completionMap s).hom.continuous_toFun.comp
          (completionMap q).hom.continuous_toFun).inv)
    have hpreclosed : IsClosed
        ((fun y : Completion G ↦ y * (shat (qhat y))⁻¹) ⁻¹'
          (R : Set (Completion G))) :=
      hRclosed.preimage hadjustContinuous
    have hall : ∀ y : Completion G,
        y * (shat (qhat y))⁻¹ ∈ R := by
      apply isClosed_property
        (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)) hpreclosed
      intro g
      let k : G := g * (s (q g))⁻¹
      have hk : q k = 1 := by
        dsimp [k]
        rw [map_mul, map_inv]
        have hs := DFunLike.congr_fun hsplit (q g)
        change q (s (q g)) = q g at hs
        rw [hs, mul_inv_cancel]
      let k' : q.ker := ⟨k, hk⟩
      refine ⟨etaK k', ?_⟩
      change ihat (etaK k') = etaG g * (shat (qhat (etaG g)))⁻¹
      rw [show qhat (etaG g) =
          (ProfiniteGrp.ProfiniteCompletion.eta (.mk Q)).hom (q g) by
        exact completionMap_eta q g]
      rw [show shat
          ((ProfiniteGrp.ProfiniteCompletion.eta (.mk Q)).hom (q g)) =
          etaG (s (q g)) by
        exact completionMap_eta s (q g)]
      rw [show ihat (etaK k') = etaG (k' : G) by
        exact completionMap_eta q.ker.subtype k']
      change etaG k = etaG g * (etaG (s (q g)))⁻¹
      dsimp [k]
      rw [map_mul, map_inv]
    have hxadjust := hall x
    change x * (shat (qhat x))⁻¹ ∈ R at hxadjust
    rw [hx, map_one, inv_one, mul_one] at hxadjust
    exact hxadjust

/-- Under finite generation, exactness and induced-topology injectivity
identify the completed discrete kernel with the completed ambient kernel. -/
noncomputable def completionKernelEquivOfSplitFG
    {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) (s : Q →* G)
    (hsplit : q.comp s = MonoidHom.id Q)
    [Group.FG q.ker] :
    Completion q.ker ≃ₜ*
      (completionMap q).hom.ker := by
  let F : Completion q.ker →* Completion G :=
    (completionMap q.ker.subtype).hom.toMonoidHom
  have hFmem (x : Completion q.ker) :
      F x ∈ (completionMap q).hom.ker := by
    have hrange : F.range = (completionMap q).hom.ker :=
      completionMap_range_eq_kernel_of_split q s hsplit
    rw [← hrange]
    exact ⟨x, rfl⟩
  let f : Completion q.ker →* (completionMap q).hom.ker :=
    F.codRestrict (completionMap q).hom.ker hFmem
  have hfInjective : Function.Injective f := by
    intro x y hxy
    apply completionMap_ker_subtype_injective_of_split_fg q s hsplit
    exact congrArg Subtype.val hxy
  have hfSurjective : Function.Surjective f := by
    intro y
    have hy : (y : Completion G) ∈ F.range := by
      rw [completionMap_range_eq_kernel_of_split q s hsplit]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    exact Subtype.ext hx
  let e : Completion q.ker ≃* (completionMap q).hom.ker :=
    MulEquiv.ofBijective f ⟨hfInjective, hfSurjective⟩
  have heContinuous : Continuous e := by
    change Continuous f
    exact (completionMap q.ker.subtype).hom.continuous_toFun.subtype_mk hFmem
  exact
    { toMulEquiv := e
      continuous_toFun := heContinuous
      continuous_invFun :=
        heContinuous.continuous_symm_of_equiv_compact_to_t2 }

/-- A completion epimorphism from the degree-one mapping torus to a
finite-index subgroup restricts to a completion epimorphism from the free
fibre onto the subgroup's fibre intersection. -/
theorem exists_continuous_surjective_completionFibreIntersectionMap
    (J : Subgroup (CyclicCoverGroup 1)) [J.FiniteIndex]
    (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range)
    (P : Completion (CyclicCoverGroup 1) →* Completion J)
    (hPcontinuous : Continuous P)
    (hPsurjective : Function.Surjective P) :
    ∃ F : Completion FibreGroup →* Completion (fibreIntersection J),
      Continuous F ∧ Function.Surjective F := by
  let qG : CyclicCoverGroup 1 →* Z := SemidirectProduct.rightHom
  let qJ : J →* Z := normalizedSubgroupBaseHom J d hd himage
  let sG : Z →* CyclicCoverGroup 1 := SemidirectProduct.inr
  let sJ : Z →* J := normalizedSubgroupBaseSection J d hd himage
  have hsG : qG.comp sG = MonoidHom.id Z := by
    exact SemidirectProduct.rightHom_comp_inr
  have hsJ : qJ.comp sJ = MonoidHom.id Z :=
    normalizedSubgroupBaseHom_comp_section J d hd himage
  letI : Group.FG qG.ker := rightHomKernel_fg
  letI : Group.FG qJ.ker :=
    normalizedSubgroupBaseKernel_fg J d hd himage
  let EFree : Completion FibreGroup ≃ₜ* Completion qG.ker :=
    completionContinuousMulEquivOfMulEquiv rightHomKernelEquivFibre.symm
  let ESource : Completion FibreGroup ≃ₜ* (completionMap qG).hom.ker :=
    EFree.trans (completionKernelEquivOfSplitFG qG sG hsG)
  let EIntersection : Completion (fibreIntersection J) ≃ₜ* Completion qJ.ker :=
    completionContinuousMulEquivOfMulEquiv
      (normalizedKernelEquivFibreIntersection J d hd himage).symm
  let ETarget : Completion (fibreIntersection J) ≃ₜ*
      (completionMap qJ).hom.ker :=
    EIntersection.trans (completionKernelEquivOfSplitFG qJ sJ hsJ)
  obtain ⟨f, hfcontinuous, hfsurjective⟩ :=
    exists_surjective_completionFibreKernelMap J d hd himage P
      hPcontinuous hPsurjective
  let F : Completion FibreGroup →* Completion (fibreIntersection J) :=
    ETarget.symm.toMonoidHom.comp (f.comp ESource.toMonoidHom)
  refine ⟨F, ?_, ?_⟩
  · exact ETarget.symm.continuous_toFun.comp
      (hfcontinuous.comp ESource.continuous_toFun)
  · exact ETarget.symm.surjective.comp
      (hfsurjective.comp ESource.surjective)

/-- The mod-two abelianization of the rank-two free fibre has at most four
elements. -/
theorem fibreGroup_modTwo_card_le_four :
    Nat.card (ModPowerAbelianization FibreGroup 2) ≤ 4 := by
  classical
  let Q := ModPowerAbelianization FibreGroup 2
  letI : Finite Q := modPowerAbelianization_finite FibreGroup (by norm_num)
  let q : FibreGroup →* Q := modPowerQuotientHom FibreGroup 2
  have hq : Function.Surjective q :=
    modPowerQuotientHom_surjective FibreGroup 2
  let g : Fin 2 → Q := fun i ↦ q (FreeGroup.of i)
  have hlift : FreeGroup.lift g = q := by
    apply FreeGroup.ext_hom
    intro i
    simp [g]
  have hgen : Subgroup.closure (Set.range g) = ⊤ := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mp
    rw [hlift]
    exact hq
  let S : Finset Q := Finset.univ.image g
  have hS : Subgroup.closure (S : Set Q) = ⊤ := by
    rw [show (S : Set Q) = Set.range g by
      ext x
      simp [S]]
    exact hgen
  have hrank : Group.rank Q ≤ 2 := by
    calc
      Group.rank Q ≤ S.card := Group.rank_le hS
      _ ≤ (Finset.univ : Finset (Fin 2)).card := by
        simpa [S] using Finset.card_image_le (s := (Finset.univ : Finset (Fin 2))) (f := g)
      _ = 2 := Finset.card_fin 2
  have hpow : ∀ x : Q, x ^ 2 = 1 :=
    modPowerAbelianization_pow_eq_one FibreGroup 2
  have hdiv : Nat.card Q ∣ 2 ^ Group.rank Q :=
    card_dvd_exponent_pow_rank' Q hpow
  calc
    Nat.card Q ≤ 2 ^ Group.rank Q :=
      Nat.le_of_dvd (by positivity) hdiv
    _ ≤ 2 ^ 2 := Nat.pow_le_pow_of_le (by norm_num) hrank
    _ = 4 := by norm_num

end

end Submission.SisterBundleProfiniteBase
