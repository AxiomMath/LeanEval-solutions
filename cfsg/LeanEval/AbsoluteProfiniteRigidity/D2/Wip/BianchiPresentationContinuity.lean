module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiAutomaticContinuity
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationGenerators
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPowerClosednessReduction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionReconstruct
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionSurjection
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteFixedSourceSimple
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteSimpleAbelian

@[expose] public section

/-!
# Presentation-level automatic continuity for the Bianchi completion

For the fixed Bianchi completion, automatic continuity can be tested without
quantifying over arbitrary finite-index subgroups or over open descendants.
It is enough that homomorphisms from the completion to a finite group be
determined by their values on the three explicit presentation generators.

The key construction below extends the restriction of an abstract finite
quotient to the discrete Bianchi group back to a continuous finite quotient
of its completion.  Thus three-generator extensionality identifies the
abstract quotient with a continuous one.
-/

namespace Submission.BianchiPresentationContinuity

universe u

open CategoryTheory Group
open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.BianchiContinuityAssembly
open AbsoluteProfiniteRigidity.CompletionReconstruct
open AbsoluteProfiniteRigidity.CompletionSurjection
open Submission.BianchiPresentationGenerators

noncomputable section

/-- The canonical dense copy of the Eisenstein Bianchi group in its
profinite completion. -/
abbrev etaBianchi : BianchiGroup 3 →*
    profiniteCompletion (BianchiGroup 3) :=
  (ProfiniteGrp.ProfiniteCompletion.eta (.mk (BianchiGroup 3))).hom

/-- Every homomorphism from the discrete Bianchi group to a finite group has
a canonical extension to an abstract homomorphism from the completion.  The
extension is continuous, although continuity is not included in the bundled
codomain here. -/
def finiteExtension
    {F : Type} [Group F] [Finite F]
    (r : BianchiGroup 3 →* F) :
    profiniteCompletion (BianchiGroup 3) →* F :=
  (finiteMulEquivCompletion F).symm.toMonoidHom.comp
    (completionMap r).hom.toMonoidHom

/-- The canonical finite extension agrees with the original homomorphism on
the dense discrete copy. -/
theorem finiteExtension_eta
    {F : Type} [Group F] [Finite F]
    (r : BianchiGroup 3 →* F) (g : BianchiGroup 3) :
    finiteExtension r (etaBianchi g) = r g := by
  change (finiteMulEquivCompletion F).symm
    (completionMap r
      (ProfiniteGrp.ProfiniteCompletion.etaFn
        (.mk (BianchiGroup 3)) g)) = r g
  rw [completionMap_eta]
  exact (finiteMulEquivCompletion F).symm_apply_apply (r g)

/-- The kernel of the canonical finite extension is open. -/
theorem isOpen_ker_finiteExtension
    {F : Type} [Group F] [Finite F]
    (r : BianchiGroup 3 →* F) :
    IsOpen ((finiteExtension r).ker :
      Set (profiniteCompletion (BianchiGroup 3))) := by
  let eF := finiteMulEquivCompletion F
  let _ : Finite (profiniteCompletion F) :=
    Finite.of_injective eF.symm eF.symm.injective
  have hker : (finiteExtension r).ker = (completionMap r).hom.ker := by
    ext q
    simp only [MonoidHom.mem_ker, finiteExtension, MonoidHom.comp_apply]
    exact eF.symm.map_eq_one_iff
  rw [hker]
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (isClosed_singleton.preimage
      (completionMap r).hom.continuous_toFun)

/-- Pointwise coverage of the image of one completion-valued homomorphism
by the canonical dense copy of its discrete source.  By itself this is only
an image-surjectivity statement; continuity below uses it for the product
with the canonical continuous extension. -/
def FiniteImageCoveredByEta
    {G F : Type u} [Group G] [Group F]
    (f : profiniteCompletion G →* F) : Prop :=
  ∀ a : profiniteCompletion G, ∃ γ : G,
    f ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ) = f a

/-- Decode the restriction of a completion-valued map to a genuinely
finite target along the finite target's canonical completion equivalence. -/
def finiteTargetRestriction
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q) : G →* Q :=
  (finiteMulEquivCompletion Q).symm.toMonoidHom.comp
    (f.comp (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom)

/-- The canonical continuous extension of the decoded finite-target
restriction of an arbitrary completion-valued homomorphism. -/
def finiteTargetCanonicalExtension
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q) :
    profiniteCompletion G →* profiniteCompletion Q :=
  (completionMap (finiteTargetRestriction f)).hom.toMonoidHom

/-- The canonical continuous extension agrees with the original map on the
dense discrete source, without assuming that the original map is
continuous. -/
theorem finiteTargetCanonicalExtension_eta
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q) (γ : G) :
    finiteTargetCanonicalExtension f
        ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ) =
      f ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ) := by
  change completionMap (finiteTargetRestriction f)
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) γ) =
    f (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) γ)
  rw [completionMap_eta]
  let eQ := finiteMulEquivCompletion Q
  change eQ (eQ.symm
    (f ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ))) =
      f ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ)
  exact eQ.apply_symm_apply _

/-- The sharp pointwise certificate for one finite target: the product of
the supplied abstract map and the canonical continuous extension of its
restriction has image covered by the dense discrete source. -/
def FiniteImagePairCoveredByEta
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q) : Prop :=
  FiniteImageCoveredByEta (f.prod (finiteTargetCanonicalExtension f))

/-- Paired finite-image coverage identifies an abstract map to a finite
completion with the canonical continuous extension of its restriction. -/
theorem finiteTarget_eq_canonicalExtension_of_pairCoveredByEta
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q)
    (hcover : FiniteImagePairCoveredByEta f) :
    f = finiteTargetCanonicalExtension f := by
  ext a
  obtain ⟨γ, hγ⟩ := hcover a
  have hfγ := congrArg Prod.fst hγ
  have heγ := congrArg Prod.snd hγ
  calc
    f a = f ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ) := by
      simpa only [MonoidHom.prod_apply] using hfγ.symm
    _ = finiteTargetCanonicalExtension f
          ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ) :=
      (finiteTargetCanonicalExtension_eta f γ).symm
    _ = finiteTargetCanonicalExtension f a := by
      simpa only [MonoidHom.prod_apply] using heγ

/-- Paired coverage for one supplied finite quotient is enough to make the
single composite used to transport that quotient continuous.  No global
continuity of the completion equivalence is required. -/
theorem continuous_completionMap_comp_mulEquiv_of_pairCoveredByEta
    {G H Q : Type u} [Group G] [Group H] [Group Q] [Finite Q]
    (e : profiniteCompletion G ≃* profiniteCompletion H)
    (q : H →* Q)
    (hcover : FiniteImagePairCoveredByEta
      ((completionMap q).hom.toMonoidHom.comp e.toMonoidHom)) :
    Continuous
      ((completionMap q).hom.toMonoidHom.comp e.toMonoidHom) := by
  let f : profiniteCompletion G →* profiniteCompletion Q :=
    (completionMap q).hom.toMonoidHom.comp e.toMonoidHom
  change Continuous f
  rw [finiteTarget_eq_canonicalExtension_of_pairCoveredByEta f hcover]
  exact (completionMap (finiteTargetRestriction f)).hom.continuous_toFun

/-- Continuity also supplies paired finite-image coverage.  The product of
the given map with the canonical extension of its restriction is continuous
and has finite target, so its kernel is open.  Every right coset of that
kernel therefore meets the canonical dense copy of the discrete source. -/
theorem finiteImagePairCoveredByEta_of_continuous
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q)
    (hf : Continuous f) :
    FiniteImagePairCoveredByEta f := by
  let eQ := finiteMulEquivCompletion Q
  let _ : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  let p : profiniteCompletion G →*
      profiniteCompletion Q × profiniteCompletion Q :=
    f.prod (finiteTargetCanonicalExtension f)
  have hpcontinuous : Continuous p :=
    hf.prodMk
      (completionMap (finiteTargetRestriction f)).hom.continuous_toFun
  have hpopen : IsOpen (p.ker : Set (profiniteCompletion G)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex p.ker
      (isClosed_singleton.preimage hpcontinuous)
  have hdense : Dense
      (Set.range
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom) :=
    ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)
  intro a
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ :=
    hdense.exists_mem_open (hpopen.rightCoset a)
      ⟨a, (mem_rightCoset_iff a).2 (by simp)⟩
  refine ⟨γ, ?_⟩
  have hker :
      (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ * a⁻¹ ∈
        p.ker :=
    (mem_rightCoset_iff a).1 hγ
  change p
      ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom γ * a⁻¹) =
    1 at hker
  simp only [map_mul, map_inv] at hker
  exact eq_of_mul_inv_eq_one hker

/-- For a genuinely finite target, paired coverage by the canonical dense
source is an exact pointwise formulation of continuity. -/
theorem finiteImagePairCoveredByEta_iff_continuous
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q) :
    FiniteImagePairCoveredByEta f ↔ Continuous f := by
  constructor
  · intro hcover
    rw [finiteTarget_eq_canonicalExtension_of_pairCoveredByEta f hcover]
    exact (completionMap (finiteTargetRestriction f)).hom.continuous_toFun
  · exact finiteImagePairCoveredByEta_of_continuous f

/-- Equivalently, paired coverage says exactly that the supplied abstract
finite-target map is the canonical extension of its restriction. -/
theorem finiteImagePairCoveredByEta_iff_eq_canonicalExtension
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q) :
    FiniteImagePairCoveredByEta f ↔
      f = finiteTargetCanonicalExtension f := by
  constructor
  · exact finiteTarget_eq_canonicalExtension_of_pairCoveredByEta f
  · intro heq
    apply finiteImagePairCoveredByEta_of_continuous f
    rw [heq]
    exact (completionMap (finiteTargetRestriction f)).hom.continuous_toFun

/-- For the finite completion target, the same certificate is equivalent to
openness of the abstract kernel. -/
theorem finiteImagePairCoveredByEta_iff_isOpen_ker
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q) :
    FiniteImagePairCoveredByEta f ↔
      IsOpen (f.ker : Set (profiniteCompletion G)) := by
  rw [finiteImagePairCoveredByEta_iff_continuous]
  let eQ := finiteMulEquivCompletion Q
  let _ : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  constructor
  · intro hf
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex f.ker
      (isClosed_singleton.preimage hf)
  · intro hopen
    rw [continuous_discrete_rng]
    intro y
    by_cases hy : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := hy
      have hopenCoset := hopen.rightCoset x
      convert hopenCoset using 1
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [mem_rightCoset_iff]
      change f z = f x ↔ f (z * x⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
    · have hempty : f ⁻¹' ({y} : Set (profiniteCompletion Q)) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        exact fun hz ↦ hy ⟨z, hz⟩
      rw [hempty]
      exact isOpen_empty

/-- The paired-coverage hypothesis for the transported finite quotient in
`continuous_completionMap_comp_mulEquiv_of_pairCoveredByEta` is therefore
neither stronger nor weaker than the required continuity conclusion. -/
theorem completionMap_comp_mulEquiv_pairCoveredByEta_iff_continuous
    {G H Q : Type u} [Group G] [Group H] [Group Q] [Finite Q]
    (e : profiniteCompletion G ≃* profiniteCompletion H)
    (q : H →* Q) :
    FiniteImagePairCoveredByEta
        ((completionMap q).hom.toMonoidHom.comp e.toMonoidHom) ↔
      Continuous
        ((completionMap q).hom.toMonoidHom.comp e.toMonoidHom) :=
  finiteImagePairCoveredByEta_iff_continuous
    ((completionMap q).hom.toMonoidHom.comp e.toMonoidHom)

/-- The canonical dense map from the kernel of a finite discrete quotient
into the kernel of the induced map on profinite completions. -/
def completionMapKernelEta
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (q : G →* Q) :
    q.ker →* (completionMap q).hom.ker :=
  (((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom.domRestrict
      q.ker).codRestrict (completionMap q).hom.ker (fun g ↦ by
        change completionMap q
            (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g) = 1
        rw [completionMap_eta]
        rw [g.property]
        rfl))

@[simp]
theorem completionMapKernelEta_apply
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (q : G →* Q) (g : q.ker) :
    ((completionMapKernelEta q g : (completionMap q).hom.ker) :
      profiniteCompletion G) =
        ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g := rfl

/-- The discrete kernel is dense in the open kernel of the induced
completion map. -/
theorem completionMapKernelEta_denseRange
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (q : G →* Q) :
    DenseRange (completionMapKernelEta q) := by
  let eQ := finiteMulEquivCompletion Q
  let _ : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  have hopen : IsOpen
      ((completionMap q).hom.ker : Set (profiniteCompletion G)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (isClosed_singleton.preimage
        (completionMap q).hom.continuous_toFun)
  have hdense : Dense
      (Set.range
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom) :=
    ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)
  have hpre : Dense
      ((Subtype.val : (completionMap q).hom.ker →
        profiniteCompletion G) ⁻¹'
          Set.range
            (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom) :=
    hdense.preimage hopen.isOpenMap_subtype_val
  change Dense (Set.range (completionMapKernelEta q))
  rw [show Set.range (completionMapKernelEta q) =
      (Subtype.val : (completionMap q).hom.ker →
        profiniteCompletion G) ⁻¹'
          Set.range
            (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, hg⟩
      have hetaQ : Function.Injective
          (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Q)) :=
        (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
          (.mk Q)).2 (by infer_instance)
      have hgker : g ∈ q.ker := by
        change q g = 1
        apply hetaQ
        calc
          ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Q) (q g) =
              completionMap q
                (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g) :=
            (completionMap_eta q g).symm
          _ = completionMap q z := congrArg (completionMap q) hg
          _ = 1 := z.property
          _ = ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Q) 1 := by
            rfl
      refine ⟨⟨g, hgker⟩, ?_⟩
      apply Subtype.ext
      exact hg]
  exact hpre

/-- If a discrete homomorphism has image equal to the kernel of a finite
quotient, then its induced map on profinite completions has image equal to
the corresponding open kernel.  This is the surjective half of the standard
finite-index-subgroup completion identification. -/
theorem completionMap_range_eq_ker_of_range_eq_ker
    {H G Q : Type u} [Group H] [Group G] [Group Q] [Finite Q]
    (s : H →* G) (q : G →* Q) (hs : s.range = q.ker) :
    (completionMap s).hom.toMonoidHom.range =
      (completionMap q).hom.ker := by
  have hqs : q.comp s = 1 := by
    ext h
    change q (s h) = 1
    have hmem : s h ∈ s.range := ⟨h, rfl⟩
    rw [hs] at hmem
    exact hmem
  have hzero : ∀ x : profiniteCompletion H,
      completionMap q (completionMap s x) = 1 := by
    have heq :
        (fun x : profiniteCompletion H ↦
          completionMap q (completionMap s x)) = fun _ ↦ 1 := by
      apply
        (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk H)).equalizer
          ((completionMap q).hom.continuous_toFun.comp
            (completionMap s).hom.continuous_toFun)
          continuous_const
      funext h
      change completionMap q
          (completionMap s
            (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H) h)) = 1
      rw [completionMap_eta, completionMap_eta]
      have hh := DFunLike.congr_fun hqs h
      change q (s h) = 1 at hh
      rw [hh]
      rfl
    exact fun x ↦ congrFun heq x
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact hzero x
  · intro y hy
    have hrangeClosed : IsClosed (Set.range (completionMap s)) :=
      (completionMap s).hom.continuous_toFun.isClosedMap.isClosed_range
    have hpreClosed : IsClosed
        ((Subtype.val : (completionMap q).hom.ker →
          profiniteCompletion G) ⁻¹' Set.range (completionMap s)) :=
      hrangeClosed.preimage continuous_subtype_val
    have hsubset : Set.range (completionMapKernelEta q) ⊆
        (Subtype.val : (completionMap q).hom.ker →
          profiniteCompletion G) ⁻¹' Set.range (completionMap s) := by
      rintro _ ⟨g, rfl⟩
      have hgRange : (g : G) ∈ s.range := by
        rw [hs]
        exact g.property
      obtain ⟨h, hh⟩ := hgRange
      refine ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H) h, ?_⟩
      rw [completionMap_eta]
      exact congrArg
        (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G)) hh
    have hclosure : closure (Set.range (completionMapKernelEta q)) ⊆
        (Subtype.val : (completionMap q).hom.ker →
          profiniteCompletion G) ⁻¹' Set.range (completionMap s) :=
      closure_minimal hsubset hpreClosed
    have hyClosure :
        (⟨y, hy⟩ : (completionMap q).hom.ker) ∈
          closure (Set.range (completionMapKernelEta q)) := by
      rw [(completionMapKernelEta_denseRange q).closure_range]
      exact Set.mem_univ _
    exact hclosure hyClosure

/-- The finite-quotient map on the coordinate indexed by the comap. -/
def completionCoordinateMapOfComap
    {H G : Type u} [Group H] [Group G]
    (s : H →* G) (M : FiniteIndexNormalSubgroup G) :
    H ⧸ (M.comap s).toSubgroup →* G ⧸ M.toSubgroup :=
  QuotientGroup.map _ _ s (fun _ h ↦ h)

/-- The quotient-coordinate map indexed by an exact comap is injective. -/
theorem completionCoordinateMapOfComap_injective
    {H G : Type u} [Group H] [Group G]
    (s : H →* G) (M : FiniteIndexNormalSubgroup G) :
    Function.Injective (completionCoordinateMapOfComap s M) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective
    (M.comap s).toSubgroup z
  change (s h : G ⧸ M.toSubgroup) = 1 at hz
  apply (QuotientGroup.eq_one_iff h).mpr
  change s h ∈ M.toSubgroup
  exact (QuotientGroup.eq_one_iff (s h)).mp hz

/-- Coordinate formula for the map induced on profinite completions. -/
theorem completionMap_apply_coordinate
    {H G : Type u} [Group H] [Group G]
    (s : H →* G) (M : FiniteIndexNormalSubgroup G)
    (x : profiniteCompletion H) :
    (completionMap s x).1 M =
      completionCoordinateMapOfComap s M (x.1 (M.comap s)) := by
  let left : ProfiniteGrp.ProfiniteCompletion.completion (.mk H) ⟶
      (ProfiniteGrp.ProfiniteCompletion.diagram (.mk G)).obj M :=
    completionMap s ≫
      (ProfiniteGrp.limitCone
        (ProfiniteGrp.ProfiniteCompletion.diagram (.mk G))).π.app M
  let right : ProfiniteGrp.ProfiniteCompletion.completion (.mk H) ⟶
      (ProfiniteGrp.ProfiniteCompletion.diagram (.mk G)).obj M :=
    (ProfiniteGrp.limitCone
        (ProfiniteGrp.ProfiniteCompletion.diagram (.mk H))).π.app
          (M.comap s) ≫
      ProfiniteGrp.ofFiniteGrpHom
        (FiniteGrp.ofHom (completionCoordinateMapOfComap s M))
  have heq : left = right := by
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique
    ext h
    change (completionMap s
        (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H) h)).1 M =
      completionCoordinateMapOfComap s M
        ((ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H) h).1
          (M.comap s))
    rw [completionMap_eta]
    rfl
  exact ConcreteCategory.congr_hom heq x

/-- Finite-index normal subgroups of a finite-index subgroup are cofinal
among comaps of finite-index normal subgroups of the ambient group. -/
theorem exists_ambientFiniteIndexNormalSubgroup_le
    {H G : Type u} [Group H] [Group G]
    (s : H →* G) (hs : Function.Injective s)
    [s.range.FiniteIndex] (N : FiniteIndexNormalSubgroup H) :
    ∃ M : FiniteIndexNormalSubgroup G, M.comap s ≤ N := by
  let K : Subgroup G := N.toSubgroup.map s
  have hKindex : K.index ≠ 0 := by
    rw [show K.index = N.toSubgroup.index * s.range.index by
      exact N.toSubgroup.index_map_of_injective hs]
    exact mul_ne_zero
      (Subgroup.finiteIndex_iff.mp (by infer_instance))
      (Subgroup.finiteIndex_iff.mp (by infer_instance))
  let _ : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr hKindex
  let L : Subgroup G := K.normalCore
  let _ : L.Normal := Subgroup.normalCore_normal K
  let _ : L.FiniteIndex := Subgroup.finiteIndex_normalCore K
  let M : FiniteIndexNormalSubgroup G :=
    FiniteIndexNormalSubgroup.ofSubgroup L
  refine ⟨M, ?_⟩
  intro h hh
  have hs_mem_L : s h ∈ L := hh
  have hs_mem_K : s h ∈ K := K.normalCore_le hs_mem_L
  exact (Subgroup.mem_map_iff_mem hs).mp hs_mem_K

/-- An injective homomorphism with finite-index image induces an injective
map of profinite completions. -/
theorem completionMap_injective_of_injective_of_finiteIndex_range
    {H G : Type u} [Group H] [Group G]
    (s : H →* G) (hs : Function.Injective s)
    [s.range.FiniteIndex] :
    Function.Injective (completionMap s) := by
  intro x y hxy
  apply ProfiniteGrp.limit_ext
    (ProfiniteGrp.ProfiniteCompletion.diagram (.mk H)) x y
  intro N
  obtain ⟨M, hMN⟩ :=
    exists_ambientFiniteIndexNormalSubgroup_le s hs N
  have hM : (completionMap s x).1 M = (completionMap s y).1 M :=
    congrArg (fun z : profiniteCompletion G ↦ z.1 M) hxy
  rw [completionMap_apply_coordinate, completionMap_apply_coordinate] at hM
  have hcomap : x.1 (M.comap s) = y.1 (M.comap s) :=
    completionCoordinateMapOfComap_injective s M hM
  calc
    x.1 N =
        (ProfiniteGrp.ProfiniteCompletion.diagram (.mk H)).map hMN.hom
          (x.1 (M.comap s)) := (x.2 hMN.hom).symm
    _ = (ProfiniteGrp.ProfiniteCompletion.diagram (.mk H)).map hMN.hom
          (y.1 (M.comap s)) := congrArg _ hcomap
    _ = y.1 N := y.2 hMN.hom

/-- The image of a canonical finite extension is already covered by its
values on the dense Bianchi subgroup.  This is the elementary continuous
case of the finite-image coverage principle below. -/
theorem finiteExtension_imageCoveredByEta
    {F : Type} [Group F] [Finite F]
    (r : BianchiGroup 3 →* F)
    (a : profiniteCompletion (BianchiGroup 3)) :
    ∃ γ : BianchiGroup 3,
      finiteExtension r (etaBianchi γ) = finiteExtension r a := by
  have hopen : IsOpen
      ((finiteExtension r).ker :
        Set (profiniteCompletion (BianchiGroup 3))) :=
    isOpen_ker_finiteExtension r
  have hdense : Dense (Set.range etaBianchi) := by
    exact ProfiniteGrp.ProfiniteCompletion.denseRange
      (.mk (BianchiGroup 3))
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ :=
    hdense.exists_mem_open (hopen.rightCoset a)
      ⟨a, (mem_rightCoset_iff a).2 (by simp)⟩
  refine ⟨γ, ?_⟩
  have hker : etaBianchi γ * a⁻¹ ∈ (finiteExtension r).ker :=
    (mem_rightCoset_iff a).1 hγ
  change finiteExtension r (etaBianchi γ * a⁻¹) = 1 at hker
  simp only [map_mul, map_inv] at hker
  exact eq_of_mul_inv_eq_one hker

/-- The canonical map from the kernel of a discrete Bianchi quotient into
the kernel of its continuous extension. -/
def finiteExtensionKernelEta
    {F : Type} [Group F] [Finite F]
    (r : BianchiGroup 3 →* F) :
    r.ker →* (finiteExtension r).ker :=
  (etaBianchi.domRestrict r.ker).codRestrict
    (finiteExtension r).ker (fun γ ↦ by
      change finiteExtension r (etaBianchi γ) = 1
      rw [finiteExtension_eta]
      exact γ.property)

@[simp]
theorem finiteExtensionKernelEta_apply
    {F : Type} [Group F] [Finite F]
    (r : BianchiGroup 3 →* F) (γ : r.ker) :
    ((finiteExtensionKernelEta r γ : (finiteExtension r).ker) :
      profiniteCompletion (BianchiGroup 3)) = etaBianchi γ := rfl

/-- The finite-index kernel in the discrete Bianchi group remains dense in
the open kernel of its canonical extension. -/
theorem finiteExtensionKernelEta_denseRange
    {F : Type} [Group F] [Finite F]
    (r : BianchiGroup 3 →* F) :
    DenseRange (finiteExtensionKernelEta r) := by
  have hdense : Dense (Set.range etaBianchi) := by
    exact ProfiniteGrp.ProfiniteCompletion.denseRange
      (.mk (BianchiGroup 3))
  have hopen : IsOpen
      ((finiteExtension r).ker :
        Set (profiniteCompletion (BianchiGroup 3))) :=
    isOpen_ker_finiteExtension r
  have hpre : Dense
      ((Subtype.val : (finiteExtension r).ker →
        profiniteCompletion (BianchiGroup 3)) ⁻¹'
          Set.range etaBianchi) :=
    hdense.preimage hopen.isOpenMap_subtype_val
  change Dense (Set.range (finiteExtensionKernelEta r))
  rw [show Set.range (finiteExtensionKernelEta r) =
      (Subtype.val : (finiteExtension r).ker →
        profiniteCompletion (BianchiGroup 3)) ⁻¹'
          Set.range etaBianchi by
    ext q
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨γ, rfl⟩
    · rintro ⟨γ, hγ⟩
      have hr : γ ∈ r.ker := by
        change r γ = 1
        rw [← finiteExtension_eta r γ, hγ]
        exact q.property
      refine ⟨⟨γ, hr⟩, ?_⟩
      apply Subtype.ext
      exact hγ]
  exact hpre

/-- Finite-simple obstruction split for the explicit Bianchi presentation.
Compare a surjective abstract quotient with the canonical continuous
extension of its restriction to the Bianchi group.  Simplicity says that
the image of the extension kernel is either trivial, forcing the two maps
to agree, or the whole target. -/
theorem finiteSimple_eq_extension_or_surjective_on_extensionKernel
    {F : Type} [Group F] [Finite F] [IsSimpleGroup F]
    (f : profiniteCompletion (BianchiGroup 3) →* F)
    (hf : Function.Surjective f) :
    f = finiteExtension (f.comp etaBianchi) ∨
      Function.Surjective
        (f.domRestrict (finiteExtension (f.comp etaBianchi)).ker) := by
  let r : BianchiGroup 3 →* F := f.comp etaBianchi
  let e : profiniteCompletion (BianchiGroup 3) →* F := finiteExtension r
  let K : Subgroup (profiniteCompletion (BianchiGroup 3)) := e.ker
  change f = e ∨ Function.Surjective (f.domRestrict K)
  have hnormal : (Subgroup.map f K).Normal :=
    (inferInstance : K.Normal).map f hf
  rcases hnormal.eq_bot_or_eq_top with hbot | htop
  · left
    have hKle : K ≤ f.ker := by
      intro k hk
      change f k = 1
      have hkmap : f k ∈ Subgroup.map f K := ⟨k, hk, rfl⟩
      rw [hbot] at hkmap
      exact hkmap
    ext a
    obtain ⟨γ, heq⟩ := finiteExtension_imageCoveredByEta r a
    have heker : etaBianchi γ * a⁻¹ ∈ K := by
      change e (etaBianchi γ * a⁻¹) = 1
      simp only [map_mul, map_inv]
      exact (mul_inv_eq_one).2 heq
    have hfker : etaBianchi γ * a⁻¹ ∈ f.ker := hKle heker
    change f (etaBianchi γ * a⁻¹) = 1 at hfker
    simp only [map_mul, map_inv] at hfker
    have hfeq : f (etaBianchi γ) = f a :=
      eq_of_mul_inv_eq_one hfker
    calc
      f a = f (etaBianchi γ) := hfeq.symm
      _ = r γ := rfl
      _ = e (etaBianchi γ) := (finiteExtension_eta r γ).symm
      _ = e a := heq
  · right
    rw [← MonoidHom.range_eq_top, MonoidHom.domRestrict_range]
    exact htop

/-- If the abstract finite-simple quotient is not its canonical continuous
extension, its restriction to the open extension kernel is surjective while
killing the dense canonical image of the corresponding finite-index Bianchi
subgroup. -/
theorem finiteSimple_denseInvisible_extensionKernel_of_ne_extension
    {F : Type} [Group F] [Finite F] [IsSimpleGroup F]
    (f : profiniteCompletion (BianchiGroup 3) →* F)
    (hf : Function.Surjective f)
    (hne : f ≠ finiteExtension (f.comp etaBianchi)) :
    Function.Surjective
        (f.domRestrict (finiteExtension (f.comp etaBianchi)).ker) ∧
      DenseRange (finiteExtensionKernelEta (f.comp etaBianchi)) ∧
      ∀ γ : (f.comp etaBianchi).ker,
        f.domRestrict (finiteExtension (f.comp etaBianchi)).ker
          (finiteExtensionKernelEta (f.comp etaBianchi) γ) = 1 := by
  constructor
  · rcases finiteSimple_eq_extension_or_surjective_on_extensionKernel
      f hf with heq | hsurj
    · exact (hne heq).elim
    · exact hsurj
  constructor
  · exact finiteExtensionKernelEta_denseRange (f.comp etaBianchi)
  · intro γ
    change f (etaBianchi γ) = 1
    exact γ.property

/-- The exact obstruction to openness of finite-simple kernels on the open
descendants of a fixed profinite group: a surjective finite-simple quotient
whose kernel is dense.  This formulation is useful because the closure of
any nonclosed finite-simple kernel is itself an open descendant. -/
def HasNoDenseFiniteSimpleKernelsOnDescendants
    (P : ProfiniteGrp.{u}) : Prop :=
  ∀ (Q : ProfiniteGrp.{u}),
    Submission.StrongCompleteAttempt.OpenSubgroupDescendant P Q →
      ∀ (F : Type u) [Group F] [Finite F] [IsSimpleGroup F]
        (f : Q →* F), Function.Surjective f →
          ¬ Dense (f.ker : Set Q)

/-- A finite-coordinate certificate for the absence of a dense simple
kernel.  The witness is one coset of an open normal subgroup on which the
abstract quotient never takes the value `1`.  Thus the certificate can be
checked on a single canonical finite continuous quotient of the source. -/
def HasFiniteCoordinateSeparationForSimpleKernelsOnDescendants
    (P : ProfiniteGrp.{u}) : Prop :=
  ∀ (Q : ProfiniteGrp.{u}),
    Submission.StrongCompleteAttempt.OpenSubgroupDescendant P Q →
      ∀ (F : Type u) [Group F] [Finite F] [IsSimpleGroup F]
        (f : Q →* F), Function.Surjective f →
          ∃ (N : OpenNormalSubgroup Q) (a : Q),
            ∀ q : Q, q * a⁻¹ ∈ N → f q ≠ 1

/-- Bianchi-specific finite-coordinate residue.  For each finite-simple
abstract quotient of each open descendant, one canonical finite continuous
quotient must have a fiber disjoint from the abstract kernel. -/
def BianchiDescendantSimpleKernelFiniteCoordinateSeparation : Prop :=
  HasFiniteCoordinateSeparationForSimpleKernelsOnDescendants
    (ProfiniteGrp.ProfiniteCompletion.completion
      (.mk (BianchiGroup 3)))

/-- A missed open-normal coset rules out density of the kernel. -/
theorem noDenseFiniteSimpleKernelsOnDescendants_of_finiteCoordinateSeparation
    (P : ProfiniteGrp.{u})
    (hsep :
      HasFiniteCoordinateSeparationForSimpleKernelsOnDescendants P) :
    HasNoDenseFiniteSimpleKernelsOnDescendants P := by
  intro Q hQ F _ _ _ f hf hdense
  obtain ⟨N, a, havoid⟩ := hsep Q hQ F f hf
  obtain ⟨q, hqker, hqcoset⟩ :=
    hdense.exists_mem_open (N.toOpenSubgroup.isOpen.rightCoset a)
      ⟨a, (mem_rightCoset_iff a).2 (by simp)⟩
  exact (havoid q ((mem_rightCoset_iff a).1 hqcoset)) hqker

/-- Excluding dense-kernel finite-simple quotients on open descendants is
equivalent to the simple-kernel input needed by the fixed-source composition
series argument.  For a surjective map `f`, close its kernel.  The closure
has finite index, hence is open.  Its image in the simple target is either
trivial, in which case the original kernel was closed and therefore open,
or the whole target, in which case restriction to that open closure is a
surjective quotient with dense kernel. -/
theorem openFiniteSimpleKernelsOnDescendants_of_noDenseKernels
    (P : ProfiniteGrp.{u})
    (hnodense : HasNoDenseFiniteSimpleKernelsOnDescendants P) :
    Submission.StrongCompleteAttempt.HasOpenFiniteSimpleKernelsOnDescendants
      P := by
  intro Q hQ F _ _ _ f hf
  let C : Subgroup Q := f.ker.topologicalClosure
  let _ : C.Normal := Subgroup.is_normal_topologicalClosure f.ker
  have hCfinite : C.FiniteIndex :=
    Subgroup.finiteIndex_of_le (Subgroup.le_topologicalClosure f.ker)
  let _ : C.FiniteIndex := hCfinite
  have hCopen : IsOpen (C : Set Q) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex C
      (Subgroup.isClosed_topologicalClosure f.ker)
  have hmapNormal : (Subgroup.map f C).Normal :=
    (inferInstance : C.Normal).map f hf
  rcases hmapNormal.eq_bot_or_eq_top with hmap | hmap
  · have hCle : C ≤ f.ker :=
      (Subgroup.map_eq_bot_iff C).1 hmap
    have hCeq : C = f.ker :=
      le_antisymm hCle (Subgroup.le_topologicalClosure f.ker)
    rwa [← hCeq]
  · let U : OpenSubgroup Q := ⟨C, hCopen⟩
    let Q' : ProfiniteGrp.{u} :=
      ProfiniteGrp.ofClosedSubgroup
        (⟨U.toSubgroup, U.isClosed⟩ : ClosedSubgroup Q)
    let fC : Q' →* F := f.domRestrict C
    have hfC : Function.Surjective fC := by
      change Function.Surjective (f.domRestrict C)
      rw [← MonoidHom.range_eq_top, MonoidHom.domRestrict_range]
      exact hmap
    have hkerDense : Dense (fC.ker : Set Q') := by
      change Dense ((f.domRestrict C).ker : Set C)
      rw [MonoidHom.ker_domRestrict]
      apply Subtype.dense_iff.mpr
      intro x hx
      change x ∈ closure
        (Subtype.val '' (f.ker.subgroupOf C : Set C))
      rw [show Subtype.val '' (f.ker.subgroupOf C : Set C) =
          (f.ker : Set Q) by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · intro hy
          exact ⟨⟨y, Subgroup.le_topologicalClosure f.ker hy⟩, hy, rfl⟩]
      simpa only [← Subgroup.topologicalClosure_coe] using hx
    exact (hnodense Q'
      (Submission.StrongCompleteAttempt.OpenSubgroupDescendant.step hQ U)
      F fC hfC hkerDense).elim

/-- Concrete fixed-presentation extensionality principle: a finite-target
homomorphism out of the Bianchi completion is determined by the values of
the three canonical presentation generators. -/
def FiniteHomDeterminedByBianchiTriple : Prop :=
  ∀ (F : Type) [Group F] [Finite F]
    (f g : profiniteCompletion (BianchiGroup 3) →* F),
    f (etaBianchi x) = g (etaBianchi x) →
    f (etaBianchi y) = g (etaBianchi y) →
    f (etaBianchi z) = g (etaBianchi z) →
    f = g

/-- Every finite image of the Bianchi completion is already covered by the
dense discrete Bianchi group.  This is the weakest quotient-surjectivity
input needed below: it asks only for equality after applying a chosen finite
homomorphism, rather than equality in the completion itself. -/
def FiniteImagesCoveredByBianchiEta : Prop :=
  ∀ (F : Type) [Group F] [Finite F]
    (f : profiniteCompletion (BianchiGroup 3) →* F)
    (a : profiniteCompletion (BianchiGroup 3)),
    ∃ γ : BianchiGroup 3, f (etaBianchi γ) = f a

/-- Open kernels of all finite-target homomorphisms force finite-image
coverage: the open right coset of the kernel through `a` meets the dense
canonical Bianchi image. -/
theorem finiteImagesCoveredByBianchiEta_of_hasOpenFiniteKernels
    (hkernels : Submission.StrongCompleteAttempt.HasOpenFiniteKernels
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))) :
    FiniteImagesCoveredByBianchiEta := by
  intro F _ _ f a
  have hopen : IsOpen
      (f.ker : Set (profiniteCompletion (BianchiGroup 3))) :=
    hkernels F f
  have hdense : Dense (Set.range etaBianchi) := by
    exact ProfiniteGrp.ProfiniteCompletion.denseRange
      (.mk (BianchiGroup 3))
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ :=
    hdense.exists_mem_open (hopen.rightCoset a)
      ⟨a, (mem_rightCoset_iff a).2 (by simp)⟩
  refine ⟨γ, ?_⟩
  have hker : etaBianchi γ * a⁻¹ ∈ f.ker :=
    (mem_rightCoset_iff a).1 hγ
  change f (etaBianchi γ * a⁻¹) = 1 at hker
  simp only [map_mul, map_inv] at hker
  exact eq_of_mul_inv_eq_one hker

/-- Finite-image coverage implies three-generator extensionality.  Apply the
coverage hypothesis to the product homomorphism `(f, g)`; equality of the
restrictions to the dense Bianchi group follows from the explicit generating
triple. -/
theorem finiteHomDeterminedByBianchiTriple_of_finiteImagesCoveredByBianchiEta
    (hcover : FiniteImagesCoveredByBianchiEta) :
    FiniteHomDeterminedByBianchiTriple := by
  intro F _ _ f g hx hy hz
  have hrestrict : f.comp etaBianchi = g.comp etaBianchi := by
    apply MonoidHom.eq_of_eqOn_dense bianchi_generators
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · simpa only [MonoidHom.comp_apply] using hx
    · simpa only [MonoidHom.comp_apply] using hy
    · simpa only [MonoidHom.comp_apply] using hz
  ext a
  obtain ⟨γ, hγ⟩ := hcover (F × F) (f.prod g) a
  have hfγ : f (etaBianchi γ) = f a := by
    simpa only [MonoidHom.prod_apply] using congrArg Prod.fst hγ
  have hgγ : g (etaBianchi γ) = g a := by
    simpa only [MonoidHom.prod_apply] using congrArg Prod.snd hγ
  have hfgγ : f (etaBianchi γ) = g (etaBianchi γ) := by
    change (f.comp etaBianchi) γ = (g.comp etaBianchi) γ
    rw [hrestrict]
  exact hfγ.symm.trans (hfgγ.trans hgγ)

/-- A purely algebraic sufficient condition for finite-image coverage: every
coset of the cardinality-power subgroup has a representative in the dense
Bianchi group. -/
def BianchiEtaPowerCosetCoverage : Prop :=
  ∀ (F : Type) [Group F] [Finite F]
    (a : profiniteCompletion (BianchiGroup 3)),
    ∃ γ : BianchiGroup 3,
      a * (etaBianchi γ)⁻¹ ∈
        Submission.StrongCompleteAttempt.powerSubgroup
          (profiniteCompletion (BianchiGroup 3)) (Nat.card F)

/-- Cardinality-power coset coverage implies finite-image coverage, since
the cardinality-power subgroup is contained in the kernel of every map to
the corresponding finite target. -/
theorem finiteImagesCoveredByBianchiEta_of_powerCosetCoverage
    (hpower : BianchiEtaPowerCosetCoverage) :
    FiniteImagesCoveredByBianchiEta := by
  intro F _ _ f a
  obtain ⟨γ, hγ⟩ := hpower F a
  refine ⟨γ, ?_⟩
  have hker : a * (etaBianchi γ)⁻¹ ∈ f.ker :=
    Submission.StrongCompleteAttempt.powerSubgroup_natCard_le_ker f hγ
  change f (a * (etaBianchi γ)⁻¹) = 1 at hker
  simp only [map_mul, map_inv] at hker
  exact (eq_of_mul_inv_eq_one hker).symm

/-- The power-coset formulation directly supplies presentation-level finite
homomorphism extensionality. -/
theorem finiteHomDeterminedByBianchiTriple_of_powerCosetCoverage
    (hpower : BianchiEtaPowerCosetCoverage) :
    FiniteHomDeterminedByBianchiTriple :=
  finiteHomDeterminedByBianchiTriple_of_finiteImagesCoveredByBianchiEta
    (finiteImagesCoveredByBianchiEta_of_powerCosetCoverage hpower)

/-- Open algebraic power subgroups give the required Bianchi coset
representatives.  The relevant power coset is open, so it meets the dense
canonical image of the discrete Bianchi group. -/
theorem bianchiEtaPowerCosetCoverage_of_openPowerSubgroups
    (hopen : Submission.StrongCompleteAttempt.HasOpenPowerSubgroups
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))) :
    BianchiEtaPowerCosetCoverage := by
  intro F _ _ a
  let H := Submission.StrongCompleteAttempt.powerSubgroup
    (profiniteCompletion (BianchiGroup 3)) (Nat.card F)
  have hcard : Nat.card F ≠ 0 := Nat.ne_of_gt Nat.card_pos
  have hopenH : IsOpen (H : Set (profiniteCompletion (BianchiGroup 3))) :=
    hopen (Nat.card F) hcard
  have hdense : Dense (Set.range etaBianchi) := by
    exact ProfiniteGrp.ProfiniteCompletion.denseRange
      (.mk (BianchiGroup 3))
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ :=
    hdense.exists_mem_open (hopenH.rightCoset a)
      ⟨a, (mem_rightCoset_iff a).2 (by simp)⟩
  refine ⟨γ, ?_⟩
  change a * (etaBianchi γ)⁻¹ ∈ H
  have hright : etaBianchi γ * a⁻¹ ∈ H :=
    (mem_rightCoset_iff a).1 hγ
  simpa only [mul_inv_rev, inv_inv] using H.inv_mem hright

/-- Exact presentation-level residue for power-coset coverage.  Closedness
of the algebraic completion power subgroups and the index bound only at
exponents divisible by six make all power subgroups open; density then
supplies the coset representatives. -/
theorem bianchiEtaPowerCosetCoverage_of_closedPowerSubgroups_of_sixDivisible
    (hclosed : Submission.BianchiPowerClosednessReduction.ClosedBianchiCompletionPowerSubgroups)
    (hsix : Submission.BianchiPresentationPowerIndex.SixDivisibleBianchiFiniteQuotientPowerIndexBounds) :
    BianchiEtaPowerCosetCoverage := by
  apply bianchiEtaPowerCosetCoverage_of_openPowerSubgroups
  exact
    Submission.StrongCompleteAttempt.hasOpenPowerSubgroups_of_closed_of_uniformFiniteQuotientPowerIndexBounds
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))
      hclosed
      (Submission.BianchiPowerClosednessReduction.completion_hasUniformFiniteQuotientPowerIndexBounds
        (Submission.BianchiPowerClosednessReduction.uniformBianchiFiniteQuotientPowerIndexBounds_of_sixDivisible
          hsix))

/-- Triple extensionality makes every abstract finite quotient of the
Bianchi completion continuous: compare it with the canonical extension of
its restriction to the discrete Bianchi group. -/
theorem isOpen_ker_of_finiteHomDeterminedByBianchiTriple
    (htriple : FiniteHomDeterminedByBianchiTriple)
    (F : Type) [Group F] [Finite F]
    (f : profiniteCompletion (BianchiGroup 3) →* F) :
    IsOpen (f.ker : Set (profiniteCompletion (BianchiGroup 3))) := by
  let r : BianchiGroup 3 →* F := f.comp etaBianchi
  have hfg : f = finiteExtension r := by
    apply htriple F f (finiteExtension r)
    · exact (finiteExtension_eta r x).symm
    · exact (finiteExtension_eta r y).symm
    · exact (finiteExtension_eta r z).symm
  rw [hfg]
  exact isOpen_ker_finiteExtension r

/-- The explicit three-generator extensionality principle implies strong
completeness of the fixed Bianchi completion. -/
theorem stronglyComplete_bianchiCompletion_of_tripleDetermination
    (htriple : FiniteHomDeterminedByBianchiTriple) :
    StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))) := by
  rw [Submission.StrongCompleteAttempt.stronglyComplete_iff_hasOpenFiniteKernels]
  intro F _ _ f
  exact isOpen_ker_of_finiteHomDeterminedByBianchiTriple htriple F f

/-- Finite-image coverage is exactly strong completeness for the fixed
Bianchi completion. -/
theorem finiteImagesCoveredByBianchiEta_iff_stronglyComplete :
    FiniteImagesCoveredByBianchiEta ↔
      StronglyComplete
        (ProfiniteGrp.ProfiniteCompletion.completion
          (.mk (BianchiGroup 3))) := by
  constructor
  · intro hcover
    exact stronglyComplete_bianchiCompletion_of_tripleDetermination
      (finiteHomDeterminedByBianchiTriple_of_finiteImagesCoveredByBianchiEta
        hcover)
  · intro hcomplete
    apply finiteImagesCoveredByBianchiEta_of_hasOpenFiniteKernels
    exact
      (Submission.StrongCompleteAttempt.stronglyComplete_iff_hasOpenFiniteKernels
        (ProfiniteGrp.ProfiniteCompletion.completion
          (.mk (BianchiGroup 3)))).1 hcomplete

/-- Bianchi-specific simple quotients on open descendants are enough for
finite-image coverage.  This is the shortest composition-series interface
which does not quantify over unrelated profinite source groups. -/
theorem finiteImagesCoveredByBianchiEta_of_openSimpleKernelsOnDescendants
    (hsimple :
      Submission.StrongCompleteAttempt.HasOpenFiniteSimpleKernelsOnDescendants
        (ProfiniteGrp.ProfiniteCompletion.completion
          (.mk (BianchiGroup 3)))) :
    FiniteImagesCoveredByBianchiEta := by
  apply finiteImagesCoveredByBianchiEta_iff_stronglyComplete.mpr
  exact
    Submission.StrongCompleteAttempt.stronglyComplete_of_openFiniteSimpleKernelsOnDescendants
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))) hsimple

/-- The no-dense-simple-quotient condition on Bianchi open descendants
implies finite-image coverage by the canonical dense Bianchi subgroup. -/
theorem finiteImagesCoveredByBianchiEta_of_noDenseSimpleKernelsOnDescendants
    (hnodense : HasNoDenseFiniteSimpleKernelsOnDescendants
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))) :
    FiniteImagesCoveredByBianchiEta := by
  apply finiteImagesCoveredByBianchiEta_of_openSimpleKernelsOnDescendants
  exact openFiniteSimpleKernelsOnDescendants_of_noDenseKernels _ hnodense

/-- A finite-coordinate separation certificate on all open Bianchi
descendants is enough for finite-image coverage by the discrete Bianchi
group. -/
theorem finiteImagesCoveredByBianchiEta_of_descendantFiniteCoordinateSeparation
    (hsep : BianchiDescendantSimpleKernelFiniteCoordinateSeparation) :
    FiniteImagesCoveredByBianchiEta := by
  apply finiteImagesCoveredByBianchiEta_of_noDenseSimpleKernelsOnDescendants
  exact
    noDenseFiniteSimpleKernelsOnDescendants_of_finiteCoordinateSeparation
      _ hsep

/-- Equivalently, the concrete three-generator extensionality principle is
itself an exact formulation of strong completeness for this completion. -/
theorem finiteHomDeterminedByBianchiTriple_iff_stronglyComplete :
    FiniteHomDeterminedByBianchiTriple ↔
      StronglyComplete
        (ProfiniteGrp.ProfiniteCompletion.completion
          (.mk (BianchiGroup 3))) := by
  constructor
  · exact stronglyComplete_bianchiCompletion_of_tripleDetermination
  · intro hcomplete
    apply
      finiteHomDeterminedByBianchiTriple_of_finiteImagesCoveredByBianchiEta
    exact finiteImagesCoveredByBianchiEta_iff_stronglyComplete.mpr hcomplete

/-- Direct bridge into the existing final rigidity assembly: proving that
finite quotients are determined by the three explicit Bianchi generators is
enough for continuity of every relevant abstract completion equivalence. -/
theorem completionEquivalenceContinuityInput_of_tripleDetermination
    (htriple : FiniteHomDeterminedByBianchiTriple) :
    CompletionEquivalenceContinuityInput := by
  exact
    Submission.BianchiAutomaticContinuity.completionEquivalenceContinuityInput_of_stronglyComplete
      (stronglyComplete_bianchiCompletion_of_tripleDetermination htriple)

/-- Finite-image coverage plugs directly into the final one-sided
completion-continuity interface. -/
theorem completionEquivalenceContinuityInput_of_finiteImagesCoveredByBianchiEta
    (hcover : FiniteImagesCoveredByBianchiEta) :
    CompletionEquivalenceContinuityInput :=
  completionEquivalenceContinuityInput_of_tripleDetermination
    (finiteHomDeterminedByBianchiTriple_of_finiteImagesCoveredByBianchiEta
      hcover)

/-- Excluding a dense-kernel finite-simple quotient on every open Bianchi
descendant directly supplies the continuity input used by the final
rigidity assembly. -/
theorem completionEquivalenceContinuityInput_of_noDenseSimpleKernelsOnDescendants
    (hnodense : HasNoDenseFiniteSimpleKernelsOnDescendants
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))) :
    CompletionEquivalenceContinuityInput :=
  completionEquivalenceContinuityInput_of_finiteImagesCoveredByBianchiEta
    (finiteImagesCoveredByBianchiEta_of_noDenseSimpleKernelsOnDescendants
      hnodense)

/-- Final continuity endpoint in the finite-coordinate form: it suffices to
exhibit, for each finite-simple quotient on an open descendant, one open
normal coset missed by its kernel. -/
theorem completionEquivalenceContinuityInput_of_descendantFiniteCoordinateSeparation
    (hsep : BianchiDescendantSimpleKernelFiniteCoordinateSeparation) :
    CompletionEquivalenceContinuityInput :=
  completionEquivalenceContinuityInput_of_finiteImagesCoveredByBianchiEta
    (finiteImagesCoveredByBianchiEta_of_descendantFiniteCoordinateSeparation
      hsep)

/-- The power-coset formulation also plugs directly into the final
continuity interface. -/
theorem completionEquivalenceContinuityInput_of_powerCosetCoverage
    (hpower : BianchiEtaPowerCosetCoverage) :
    CompletionEquivalenceContinuityInput :=
  completionEquivalenceContinuityInput_of_finiteImagesCoveredByBianchiEta
    (finiteImagesCoveredByBianchiEta_of_powerCosetCoverage hpower)

/-- Final direct endpoint for the closed-power and six-divisible-index
decomposition supplied by the explicit Bianchi presentation. -/
theorem completionEquivalenceContinuityInput_of_closedPowerSubgroups_of_sixDivisible
    (hclosed : Submission.BianchiPowerClosednessReduction.ClosedBianchiCompletionPowerSubgroups)
    (hsix : Submission.BianchiPresentationPowerIndex.SixDivisibleBianchiFiniteQuotientPowerIndexBounds) :
    CompletionEquivalenceContinuityInput :=
  completionEquivalenceContinuityInput_of_powerCosetCoverage
    (bianchiEtaPowerCosetCoverage_of_closedPowerSubgroups_of_sixDivisible
      hclosed hsix)

end

end Submission.BianchiPresentationContinuity
