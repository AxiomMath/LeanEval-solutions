module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericAV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.NeronTranslate
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWERel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.AbelianSchemeTensor
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

public import StacksFrontier.AlgebraicGeometry.ModuleLimits.FGSubalgebraBaseChangeSupplement
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.NeronExtendDVR
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.NeronExtendFibre
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

set_option maxSynthPendingDepth 3

/-!
# Skeleton for the Néron mapping property of abelian schemes over a Dedekind domain

Decomposition of `KLOS.Neron.Spec.neron_extend_hom` into four steps (S1–S4), following
BLR, *Néron models*, 1.2/8 and 4.4/1:

* `NeronPartialExt`: a morphism `U → P` over `A'` defined on an open `U ⊆ 𝒥` containing the
  generic fibre and agreeing with `f` there;
* `exists_partialExt_spread` (S1): spreading out over a dense open `D(s) ⊆ Spec A'`;
* `exists_partialExt_codim_one` (S2): valuative criterion at the generic points of the finitely
  many bad special fibres;
* `exists_extend_of_codim_one` (S3): Weil extension in codimension `≥ 2`;
* `isMonHom_of_generic` (S4): an extension of a homomorphism is a homomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open KLOS.MordellWeil.Weak.Spreading Stacks.FGSubalgebraLimit

universe u

namespace KLOS.Neron.Spec

variable {A' : Type u} [CommRing A'] [IsDedekindDomain A']
  (𝒥 P : Over (Spec (CommRingCat.of A'))) [GrpObj 𝒥] [GrpObj P]

/-- A morphism `U → P` over `A'`, defined on an open `U ⊆ 𝒥` containing the generic fibre,
and agreeing with `f` on the generic fibre. -/
structure NeronPartialExt
    (f : restrictGrpObj (FractionRing A') 𝒥 ⟶ restrictGrpObj (FractionRing A') P) where
  /-- the domain of definition -/
  U : 𝒥.left.Opens
  /-- the domain contains the generic fibre -/
  gen : Set.range (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) ⊆ U
  /-- the morphism -/
  map : (U : Scheme) ⟶ P.left
  /-- it is a morphism over `A'` -/
  comm : map ≫ P.hom = U.ι ≫ 𝒥.hom
  /-- it restricts to `f` on the generic fibre -/
  compat : f.left ≫ pullback.fst P.hom (specAlg A' (FractionRing A')) =
    IsOpenImmersion.lift U.ι (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) (by rw [Scheme.Opens.range_ι]; exact gen) ≫ map

variable {𝒥 P}

section Glue

variable [IsAbelianScheme 𝒥] [IsAbelianScheme P]

/-- Two partial extensions agree on the intersection of their domains. -/
theorem NeronPartialExt.map_eq {f : restrictGrpObj (FractionRing A') 𝒥 ⟶
      restrictGrpObj (FractionRing A') P} (E₁ E₂ : NeronPartialExt 𝒥 P f) :
    𝒥.left.homOfLE (inf_le_left : E₁.U ⊓ E₂.U ≤ E₁.U) ≫ E₁.map =
      𝒥.left.homOfLE (inf_le_right : E₁.U ⊓ E₂.U ≤ E₂.U) ≫ E₂.map := by
  set g := specAlg A' (FractionRing A') with hg
  set G := pullback.fst 𝒥.hom g with hG
  haveI := isReduced_left (𝒥 := 𝒥)
  haveI := isDominant_fst_generic (𝒥 := 𝒥)
  have hrange : Set.range G ⊆ ((E₁.U ⊓ E₂.U : 𝒥.left.Opens) : Set 𝒥.left) :=
    fun x hx => ⟨E₁.gen hx, E₂.gen hx⟩
  let j0 : pullback 𝒥.hom g ⟶ (E₁.U ⊓ E₂.U : 𝒥.left.Opens) :=
    IsOpenImmersion.lift (E₁.U ⊓ E₂.U).ι G (by rwa [Scheme.Opens.range_ι])
  have hj : j0 ≫ (E₁.U ⊓ E₂.U).ι = G := IsOpenImmersion.lift_fac _ _ _
  haveI : IsDominant j0 := by
    haveI : IsDominant (j0 ≫ (E₁.U ⊓ E₂.U).ι) := by rw [hj]; infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion j0 (E₁.U ⊓ E₂.U).ι
  haveI : IsReduced ((E₁.U ⊓ E₂.U : 𝒥.left.Opens) : Scheme) := inferInstance
  refine ext_of_isDominant_of_isSeparated P.hom ?_ j0 ?_
  · rw [Category.assoc, Category.assoc, E₁.comm, E₂.comm]
    simp only [← Category.assoc, Scheme.homOfLE_ι]
  · have e1 := E₁.compat
    have e2 := E₂.compat
    have l1 : j0 ≫ 𝒥.left.homOfLE (inf_le_left : E₁.U ⊓ E₂.U ≤ E₁.U) =
        IsOpenImmersion.lift E₁.U.ι G (by rw [Scheme.Opens.range_ι]; exact E₁.gen) := by
      rw [← cancel_mono E₁.U.ι]; simp [hj]
    have l2 : j0 ≫ 𝒥.left.homOfLE (inf_le_right : E₁.U ⊓ E₂.U ≤ E₂.U) =
        IsOpenImmersion.lift E₂.U.ι G (by rw [Scheme.Opens.range_ι]; exact E₂.gen) := by
      rw [← cancel_mono E₂.U.ι]; simp [hj]
    rw [reassoc_of% l1, reassoc_of% l2, ← e1, ← e2]

/-- **Gluing of partial extensions.**  Let `m i : U i → P` be pairwise compatible morphisms over
`A'` on opens `U i ⊆ 𝒥`, one of which (`i₀`) is a partial extension of `f` (contains the generic
fibre and restricts to `f` there).  Then they glue to a partial extension `E'` on `⨆ U i`. -/
theorem exists_partialExt_glue {f : restrictGrpObj (FractionRing A') 𝒥 ⟶
      restrictGrpObj (FractionRing A') P} {I : Type*} (U : I → 𝒥.left.Opens)
    (m : ∀ i, (U i : Scheme) ⟶ P.left) (hcomm : ∀ i, m i ≫ P.hom = (U i).ι ≫ 𝒥.hom)
    (hagree : ∀ i j, 𝒥.left.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ m i =
      𝒥.left.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ≫ m j)
    (i₀ : I) (gen₀ : Set.range (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) ⊆ U i₀)
    (compat₀ : f.left ≫ pullback.fst P.hom (specAlg A' (FractionRing A')) =
      IsOpenImmersion.lift (U i₀).ι (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))
        (by rw [Scheme.Opens.range_ι]; exact gen₀) ≫ m i₀) :
    ∃ (E' : NeronPartialExt 𝒥 P f) (hle : ∀ i, U i ≤ E'.U),
      ∀ i, 𝒥.left.homOfLE (hle i) ≫ E'.map = m i := by
  let 𝒰 := Scheme.Opens.iSupOpenCover (X := 𝒥.left) U
  have hf : ∀ i j : I, pullback.fst (𝒰.f i) (𝒰.f j) ≫ m i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ m j := by
    intro i j
    have h := isPullback_opens_inf_le (X := 𝒥.left) (U := U i) (V := U j)
      (W := ⨆ i, U i) (le_iSup U i) (le_iSup U j)
    have key : pullback.fst (𝒥.left.homOfLE (le_iSup U i))
        (𝒥.left.homOfLE (le_iSup U j)) ≫ m i =
        pullback.snd (𝒥.left.homOfLE (le_iSup U i))
        (𝒥.left.homOfLE (le_iSup U j)) ≫ m j := by
      rw [← cancel_epi h.isoPullback.hom]
      have h1 := h.isoPullback_hom_fst
      have h2 := h.isoPullback_hom_snd
      rw [reassoc_of% h1, reassoc_of% h2]
      exact hagree i j
    exact key
  have hle : ∀ i, U i ≤ ⨆ i, U i := fun i => le_iSup U i
  have hglue : ∀ i : I, 𝒥.left.homOfLE (hle i) ≫ 𝒰.glueMorphisms m hf = m i :=
    fun i => Scheme.Cover.ι_glueMorphisms 𝒰 m hf i
  refine ⟨{ U := ⨆ i, U i
            gen := fun x hx => hle i₀ (gen₀ hx)
            map := 𝒰.glueMorphisms m hf
            comm := ?_
            compat := ?_ }, hle, hglue⟩
  · refine Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_
    show 𝒥.left.homOfLE (hle i) ≫ _ ≫ _ = 𝒥.left.homOfLE (hle i) ≫ _ ≫ _
    rw [reassoc_of% (hglue i), hcomm i, ← Category.assoc, Scheme.homOfLE_ι]
  · have l : IsOpenImmersion.lift (⨆ i, U i).ι
        (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))
        (by rw [Scheme.Opens.range_ι]; exact fun x hx => hle i₀ (gen₀ hx)) =
        IsOpenImmersion.lift (U i₀).ι (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))
        (by rw [Scheme.Opens.range_ι]; exact gen₀) ≫ 𝒥.left.homOfLE (hle i₀) := by
      rw [← cancel_mono (⨆ i, U i).ι]; simp
    rw [compat₀, l, Category.assoc, hglue]

/-- **Uniformizer of the special fibre.**  For `x` outside the generic fibre (so lying over a
closed point `p` of `Spec A'`), the maximal ideal of the stalk `𝒪_{𝒥,x}` contains a nonzero `π`
with `(π)` prime: take `π` a uniformizer of the DVR `A'_p`; then `𝒪_{𝒥,x}/(π) = 𝒪_{𝒥_p, x}` is the
local ring of the integral special fibre `𝒥_p` (`fibre_isAbelianVariety`), hence a domain, and
`π ≠ 0` as `𝒥` is flat over `A'` (or `𝒥 → Spec A'` is dominant and `𝒥` integral). -/
theorem exists_uniformizer_stalk [IsIntegral 𝒥.left] (x : 𝒥.left)
    (hxG : x ∉ Set.range (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))) :
    ∃ π ∈ IsLocalRing.maximalIdeal (𝒥.left.presheaf.stalk x), π ≠ 0 ∧
      (Ideal.span {π}).IsPrime := by
  set s := 𝒥.hom x with hs
  have hne : s.asIdeal ≠ ⊥ := by
    intro hbot
    apply hxG
    rw [Scheme.Pullback.range_fst]
    refine ⟨IsLocalRing.closedPoint (FractionRing A'), ?_⟩
    rw [specAlg_closedPoint, genericPoint_eq_bot_of_affine]
    exact (PrimeSpectrum.ext hbot).symm
  haveI : Flat 𝒥.hom := inferInstance
  have hF := IsAbelianScheme.fibre_isAbelianVariety (G := 𝒥) s
  haveI : AlgebraicGeometry.IsIntegral (𝒥.hom.fiber s) :=
    hF.toIsProperVariety.toIsVariety.toIsIntegral
  exact exists_uniformizer_stalk_of_fiber 𝒥.hom x hne

/-- **The local ring at a codimension `≤ 1` point outside the generic fibre is a DVR.** -/
theorem isDiscreteValuationRing_stalk_of_codim_le_one [IsIntegral 𝒥.left] (x : 𝒥.left)
    (hxG : x ∉ Set.range (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))))
    (hx : ringKrullDim (𝒥.left.presheaf.stalk x) ≤ 1) :
    IsDiscreteValuationRing (𝒥.left.presheaf.stalk x) := by
  obtain ⟨π, hπ, hπ0, hp⟩ := exists_uniformizer_stalk (𝒥 := 𝒥) x hxG
  haveI : IsLocallyNoetherian 𝒥.left := LocallyOfFiniteType.isLocallyNoetherian 𝒥.hom
  haveI : IsNoetherianRing (𝒥.left.presheaf.stalk x) := inferInstance
  exact isDiscreteValuationRing_of_isPrime_span hx hπ hπ0 hp

/-- **Local extension at a codimension `≤ 1` point.**  For every point `x` of `𝒥` whose local ring
has Krull dimension `≤ 1` there is a partial extension defined at `x`.  (Over the generic fibre
this is `gen`; otherwise `𝒪_{𝒥,x}` is a DVR, and the valuative criterion for the proper `P` plus
spreading out of a morphism `Spec 𝒪_{𝒥,x} → P` give the extension.) -/
theorem exists_partialExt_at {f : restrictGrpObj (FractionRing A') 𝒥 ⟶
      restrictGrpObj (FractionRing A') P} (E : NeronPartialExt 𝒥 P f) (x : 𝒥.left)
    (hx : ringKrullDim (𝒥.left.presheaf.stalk x) ≤ 1) :
    ∃ E' : NeronPartialExt 𝒥 P f, x ∈ E'.U := by
  by_cases hxG : x ∈ Set.range (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))
  · exact ⟨E, E.gen hxG⟩
  haveI := isIntegral_left (𝒥 := 𝒥)
  haveI := isReduced_left (𝒥 := 𝒥)
  haveI := isDominant_fst_generic (𝒥 := 𝒥)
  haveI : IsDiscreteValuationRing (𝒥.left.presheaf.stalk x) :=
    isDiscreteValuationRing_stalk_of_codim_le_one x hxG hx
  letI : 𝒥.left.Over (Spec (CommRingCat.of A')) := ⟨𝒥.hom⟩
  letI : P.left.Over (Spec (CommRingCat.of A')) := ⟨P.hom⟩
  have hdense : Dense (E.U : Set 𝒥.left) :=
    (Scheme.Hom.denseRange (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))).mono E.gen
  let pm1 : 𝒥.left.PartialMap P.left := ⟨E.U, hdense, E.map⟩
  have hη1 : genericPoint 𝒥.left ∈ pm1.domain :=
    (genericPoint_specializes _).mem_open pm1.domain.2 hdense.nonempty.choose_spec
  have hη2 : (𝒥.left.fromSpecStalk (genericPoint 𝒥.left)) ≫ 𝒥.hom = 𝒥.left.fromSpecStalk _ ≫ 𝒥.hom :=
    rfl
  -- the generic point map
  let φ0 : Spec 𝒥.left.functionField ⟶ P.left := pm1.fromFunctionField
  have hφ0 : φ0 ≫ P.hom = 𝒥.left.fromSpecStalk (genericPoint 𝒥.left) ≫ 𝒥.hom := by
    show (pm1.domain.fromSpecStalkOfMem _ hη1 ≫ E.map) ≫ P.hom = _
    rw [Category.assoc, E.comm, Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap (𝒥.left.presheaf.stalk x) 𝒥.left.functionField)) ≫
      𝒥.left.fromSpecStalk x = 𝒥.left.fromSpecStalk (genericPoint 𝒥.left) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec 𝒥.left).specializes trivial)
  have hEx : ValuativeCriterion.Existence P.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) P.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let S : ValuativeCommSq P.hom :=
    { R := 𝒥.left.presheaf.stalk x, K := 𝒥.left.functionField, i₁ := φ0
      commRing := inferInstance, domain := inferInstance, valuationRing := inferInstance
      field := inferInstance, algebra := inferInstance, isFractionRing := inferInstance
      i₂ := 𝒥.left.fromSpecStalk x ≫ 𝒥.hom
      commSq := ⟨by rw [hφ0, ← hspec, Category.assoc]⟩ }
  obtain ⟨⟨l, hl1, hl2⟩⟩ := (hEx S).exists_lift
  let pm2 : 𝒥.left.PartialMap P.left :=
    Scheme.PartialMap.ofFromSpecStalk 𝒥.hom P.hom l hl2
  have hxV : x ∈ pm2.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk 𝒥.hom P.hom l hl2
  have hη2 : genericPoint 𝒥.left ∈ pm2.domain :=
    (genericPoint_specializes _).mem_open pm2.domain.2 hxV
  have hpm2l : pm2.fromSpecStalkOfMem hxV = l :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk 𝒥.hom P.hom l hl2
  have hl1' : Spec.map (CommRingCat.ofHom (algebraMap (𝒥.left.presheaf.stalk x)
      𝒥.left.functionField)) ≫ l = φ0 := hl1
  have hfun : pm2.fromFunctionField = φ0 := by
    rw [← hl1', ← hpm2l]
    have key : Spec.map (CommRingCat.ofHom (algebraMap (𝒥.left.presheaf.stalk x)
        𝒥.left.functionField)) ≫ pm2.domain.fromSpecStalkOfMem x hxV =
        pm2.domain.fromSpecStalkOfMem _ hη2 := by
      rw [← cancel_mono pm2.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι, hspec]
    show pm2.domain.fromSpecStalkOfMem _ hη2 ≫ pm2.hom = _
    rw [← key, Category.assoc]
    rfl
  have hequiv : pm1.equiv pm2 :=
    Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq pm1 pm2 hη1 hη2 hfun.symm
  have hov1 : pm1.IsOver (Spec (CommRingCat.of A')) := ⟨E.comm⟩
  have hov2 : pm2.IsOver (Spec (CommRingCat.of A')) :=
    ⟨Scheme.PartialMap.ofFromSpecStalk_comp 𝒥.hom P.hom l hl2⟩
  haveI : IsSeparated (P.left ↘ Spec (CommRingCat.of A')) := by
    show IsSeparated P.hom
    infer_instance
  have hag := (Scheme.PartialMap.equiv_iff_of_isSeparated (S := Spec (CommRingCat.of A'))).1 hequiv
  have hag' : 𝒥.left.homOfLE (inf_le_left : E.U ⊓ pm2.domain ≤ E.U) ≫ E.map =
      𝒥.left.homOfLE (inf_le_right : E.U ⊓ pm2.domain ≤ pm2.domain) ≫ pm2.hom := hag
  have hag'' : 𝒥.left.homOfLE (inf_le_left : pm2.domain ⊓ E.U ≤ pm2.domain) ≫ pm2.hom =
      𝒥.left.homOfLE (inf_le_right : pm2.domain ⊓ E.U ≤ E.U) ≫ E.map := by
    rw [← cancel_epi (𝒥.left.isoOfEq (inf_comm E.U pm2.domain)).hom]
    have e1 : (𝒥.left.isoOfEq (inf_comm E.U pm2.domain)).hom ≫
        𝒥.left.homOfLE (inf_le_left : pm2.domain ⊓ E.U ≤ pm2.domain) =
        𝒥.left.homOfLE (inf_le_right : E.U ⊓ pm2.domain ≤ pm2.domain) := by
      rw [← cancel_mono pm2.domain.ι]; simp
    have e2 : (𝒥.left.isoOfEq (inf_comm E.U pm2.domain)).hom ≫
        𝒥.left.homOfLE (inf_le_right : pm2.domain ⊓ E.U ≤ E.U) =
        𝒥.left.homOfLE (inf_le_left : E.U ⊓ pm2.domain ≤ E.U) := by
      rw [← cancel_mono E.U.ι]; simp
    rw [reassoc_of% e1, reassoc_of% e2, hag']
  obtain ⟨E', hle, -⟩ := exists_partialExt_glue (f := f)
    (fun b : Bool => cond b E.U pm2.domain)
    (fun b => Bool.casesOn (motive := fun b => ((cond b E.U pm2.domain : 𝒥.left.Opens) : Scheme)
      ⟶ P.left) b pm2.hom E.map)
    (fun b => by cases b; exacts [hov2.comp_over, E.comm])
    (fun i j => by cases i <;> cases j; exacts [rfl, hag'', hag', rfl])
    true E.gen E.compat
  exact ⟨E', hle false hxV⟩

end Glue

open IsLocalization in
/-- A finitely generated `A'`-subalgebra of `K = Frac A'` embeds in some `A'[1/s]`. -/
theorem exists_away_of_fg (B : Subalgebra A' (FractionRing A')) (hB : B.FG) :
    ∃ (s : A') (_ : s ≠ 0) (j : Localization.Away s →+* FractionRing A')
      (ψ : B →+* Localization.Away s),
      j.comp (algebraMap A' _) = algebraMap A' (FractionRing A') ∧ Function.Injective j ∧
      j.comp ψ = B.val.toRingHom ∧ ψ.comp (algebraMap A' B) = algebraMap A' (Localization.Away s) := by
  classical
  obtain ⟨F, rfl⟩ := hB
  obtain ⟨b, hb⟩ := exist_integer_multiples_of_finset (nonZeroDivisors A') F
  have hs : (b : A') ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hunit : IsUnit (algebraMap A' (FractionRing A') (b : A')) :=
    (IsFractionRing.isUnit_map_of_injective (IsFractionRing.injective A' (FractionRing A')) b)
  let j : Localization.Away (b : A') →+* FractionRing A' :=
    Away.lift (b : A') (g := algebraMap A' (FractionRing A')) hunit
  have hj : j.comp (algebraMap A' _) = algebraMap A' (FractionRing A') := Away.lift_comp _ _
  let jA : Localization.Away (b : A') →ₐ[A'] FractionRing A' :=
    { j with commutes' := fun r => RingHom.congr_fun hj r }
  have hg : ∀ y : Submonoid.powers (b : A'), IsUnit (algebraMap A' (FractionRing A') y) := by
    intro y
    obtain ⟨n, hn⟩ := y.2
    rw [← hn, map_pow]
    exact hunit.pow n
  have hinj : Function.Injective j := by
    refine (lift_injective_iff (M := Submonoid.powers (b : A')) (S := Localization.Away (b : A'))
      hg).2 fun x y => ?_
    exact ⟨fun h => by
        have := congrArg j h
        exact (RingHom.congr_fun hj x).symm.trans (this.trans (RingHom.congr_fun hj y)), fun h => by
        rw [IsFractionRing.injective A' (FractionRing A') h]⟩
  have hle : Algebra.adjoin A' (F : Set (FractionRing A')) ≤ jA.range := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨c, hc⟩ := hb x hx
    refine ⟨algebraMap A' _ c * Away.invSelf (b : A'), ?_⟩
    have h3 : ∀ a : A', j (algebraMap A' _ a) = algebraMap A' (FractionRing A') a :=
      fun a => RingHom.congr_fun hj a
    have h1 : j (Away.invSelf (b : A')) * algebraMap A' (FractionRing A') b = 1 := by
      have := congrArg j (Away.mul_invSelf (S := Localization.Away (b : A')) (b : A'))
      rw [map_mul, map_one, h3] at this
      rw [mul_comm]; exact this
    have h2 : algebraMap A' (FractionRing A') c = algebraMap A' (FractionRing A') b * x := by
      rw [hc, Algebra.smul_def]
    show j _ = x
    rw [map_mul, h3, h2]
    linear_combination x * h1
  let e := AlgEquiv.ofInjective jA hinj
  let ψ : Algebra.adjoin A' (F : Set (FractionRing A')) →+* Localization.Away (b : A') :=
    (e.symm.toRingEquiv.toRingHom).comp (Subalgebra.inclusion hle).toRingHom
  have hψ : j.comp ψ = (Algebra.adjoin A' (F : Set (FractionRing A'))).val.toRingHom := by
    ext ⟨x, hx⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hle hx⟩)
  refine ⟨b, hs, j, ψ, hj, hinj, hψ, ?_⟩
  apply RingHom.ext fun a => hinj ?_
  have := RingHom.congr_fun hψ (algebraMap A' _ a)
  exact this.trans (RingHom.congr_fun hj a).symm

/-- **(S1) Spreading out.**  The generic-fibre morphism `f` extends over `𝒥|_{D(s)}` for some
`s ≠ 0`.  Proof: EGA IV 8.8.2 (`exists_map_of_pullback_of_isLimit`, as in `descent_core` and
`exists_spread_homs`), `𝒥` quasi-compact and `P` locally of finite presentation over `A'`,
`K = colim A'[1/s]`. -/
theorem exists_partialExt_spread [IsAbelianScheme 𝒥] [IsAbelianScheme P]
    (f : restrictGrpObj (FractionRing A') 𝒥 ⟶ restrictGrpObj (FractionRing A') P) :
    ∃ (s : A') (_ : s ≠ 0) (E : NeronPartialExt 𝒥 P f),
      (𝒥.hom ⁻¹ᵁ PrimeSpectrum.basicOpen s : 𝒥.left.Opens) ≤ E.U := by
  let p := 𝒥.hom
  let D := baseChangeDiagram A' (FractionRing A') p
  let c := (baseChangeLimitCone A' (FractionRing A') p).cone
  have hc := (baseChangeLimitCone A' (FractionRing A') p).isLimit
  let f' : pullback p (specAlg A' (FractionRing A')) ⟶ pullback P.hom (specAlg A' (FractionRing A')) := f.left
  let σ := pullbackSymmetry (specAlg A' (FractionRing A')) p
  let a0 : pullback (specAlg A' (FractionRing A')) p ⟶ P.left := σ.hom ≫ f' ≫ pullback.fst P.hom (specAlg A' (FractionRing A'))
  let a : c.pt ⟶ P.left := a0
  let t : D ⟶ (Functor.const _).obj (Spec (CommRingCat.of A')) :=
    { app := fun i => pullback.snd _ p ≫ p
      naturality := fun i j e => by
        have h : D.map e ≫ pullback.snd ((specDiagram A' (FractionRing A')).obj j).hom p =
            pullback.snd ((specDiagram A' (FractionRing A')).obj i).hom p :=
          Over.w ((Over.pullback p).map ((specDiagram A' (FractionRing A')).map e))
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h)).trans
          (Category.comp_id _).symm }
  have : ∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f) := inferInstance
  have hqc : QuasiCompact p := inferInstance
  have hqs : QuasiSeparated p := inferInstance
  have hX : CompactSpace 𝒥.left := QuasiCompact.compactSpace_of_compactSpace p
  have hX' : QuasiSeparatedSpace 𝒥.left := quasiSeparatedSpace_of_quasiSeparated p
  have haff : ∀ i, IsAffineHom (pullback.snd ((specDiagram A' (FractionRing A')).obj i).hom p) := by
    intro i
    have : IsAffine ((specDiagram A' (FractionRing A')).obj i).left := by
      show IsAffine (Spec _); infer_instance
    have : IsAffineHom ((specDiagram A' (FractionRing A')).obj i).hom := isAffineHom_of_isAffine _
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback ((specDiagram A' (FractionRing A')).obj i).hom p) this
  have : ∀ i, CompactSpace (D.obj i) := fun i => by
    haveI := haff i
    change CompactSpace ↥(pullback ((specDiagram A' (FractionRing A')).obj i).hom p)
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd ((specDiagram A' (FractionRing A')).obj i).hom p)
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i => by
    haveI := haff i
    change QuasiSeparatedSpace ↥(pullback ((specDiagram A' (FractionRing A')).obj i).hom p)
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd ((specDiagram A' (FractionRing A')).obj i).hom p)
  have ha : c.π ≫ t = (Functor.const _).map (a ≫ P.hom) := by
    ext i
    have h1 := baseChangeLimitCone_π_comp_snd A' (FractionRing A') p i
    have hf : f' ≫ pullback.snd P.hom (specAlg A' (FractionRing A')) =
        pullback.snd 𝒥.hom (specAlg A' (FractionRing A')) := Over.w f
    have h2 : σ.hom ≫ pullback.fst 𝒥.hom (specAlg A' (FractionRing A')) =
        pullback.snd (specAlg A' (FractionRing A')) 𝒥.hom := pullbackSymmetry_hom_comp_fst _ _
    have h3 : c.π.app i ≫ pullback.snd ((specDiagram A' (FractionRing A')).obj i).hom p =
        pullback.snd (specAlg A' (FractionRing A')) p := h1
    have e1 : a0 ≫ P.hom = pullback.snd (specAlg A' (FractionRing A')) p ≫ p := by
      simp only [a0, Category.assoc]
      rw [pullback.condition (f := P.hom), reassoc_of% hf, ← pullback.condition,
        reassoc_of% h2]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) h3).trans e1.symm)
  obtain ⟨i, g, hg1, hg2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t P.hom c hc a ha
  obtain ⟨s, hs, j, ψ, hj1, hjinj, hj2, hψ⟩ := exists_away_of_fg i.unop.1 i.unop.2
  let ιA : Spec (CommRingCat.of (Localization.Away s)) ⟶ Spec (CommRingCat.of A') :=
    Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away s)))
  haveI : IsOpenImmersion ιA := IsOpenImmersion.of_isLocalization s
  let W : (Spec (CommRingCat.of A')).Opens := PrimeSpectrum.basicOpen s
  let U : 𝒥.left.Opens := 𝒥.hom ⁻¹ᵁ W
  have hrange : Set.range ιA = (W : Set (Spec (CommRingCat.of A'))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
  have hUι : Set.range (U.ι ≫ p) ⊆ Set.range ιA := by
    rintro _ ⟨x, rfl⟩
    rw [hrange]
    exact x.2
  let ℓ : (U : Scheme) ⟶ Spec (CommRingCat.of (Localization.Away s)) :=
    IsOpenImmersion.lift ιA (U.ι ≫ p) hUι
  have hℓ : ℓ ≫ ιA = U.ι ≫ p := IsOpenImmersion.lift_fac _ _ _
  let φB : Spec (CommRingCat.of (Localization.Away s)) ⟶ ((specDiagram A' (FractionRing A')).obj i).left :=
    Spec.map (CommRingCat.ofHom ψ)
  have hφB : φB ≫ ((specDiagram A' (FractionRing A')).obj i).hom = ιA := by
    have : Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A' i.unop.1)) = ιA := by
      rw [← Spec.map_comp]
      congr 1
      exact congrArg CommRingCat.ofHom hψ
    exact this
  let h : (U : Scheme) ⟶ pullback ((specDiagram A' (FractionRing A')).obj i).hom p :=
    pullback.lift (ℓ ≫ φB) U.ι (by rw [Category.assoc, hφB, hℓ])
  have hgen : Set.range (pullback.fst p (specAlg A' (FractionRing A'))) ⊆ (U : Set 𝒥.left) := by
    rintro _ ⟨z, rfl⟩
    have hcond : p.base ((pullback.fst p (specAlg A' (FractionRing A'))).base z) =
        (specAlg A' (FractionRing A')).base ((pullback.snd p (specAlg A' (FractionRing A'))).base z) := by
      have := congrArg (fun q => q.base z) (pullback.condition (f := p) (g := specAlg A' (FractionRing A')))
      simpa using this
    show p.base _ ∈ (W : Set _)
    rw [hcond]
    generalize (pullback.snd p (specAlg A' (FractionRing A'))).base z = y
    show PrimeSpectrum.comap (algebraMap A' (FractionRing A')) y ∈ PrimeSpectrum.basicOpen s
    rw [PrimeSpectrum.mem_basicOpen]
    intro hmem
    have h0 : algebraMap A' (FractionRing A') s ∈ y.asIdeal := hmem
    haveI := y.isPrime
    rw [Ideal.eq_bot_of_prime y.asIdeal] at h0
    exact hs (IsFractionRing.injective A' (FractionRing A') (by simpa using h0))
  let lift1 : pullback p (specAlg A' (FractionRing A')) ⟶ (U : Scheme) :=
    IsOpenImmersion.lift U.ι (pullback.fst p (specAlg A' (FractionRing A')))
      (by rw [Scheme.Opens.range_ι]; exact hgen)
  let π' : pullback (specAlg A' (FractionRing A')) p ⟶
      pullback ((specDiagram A' (FractionRing A')).obj i).hom p := c.π.app i
  have hlift1 : lift1 ≫ h = σ.inv ≫ π' := by
    have hl1 : lift1 ≫ ℓ = pullback.snd p (specAlg A' (FractionRing A')) ≫
        Spec.map (CommRingCat.ofHom j) := by
      rw [← cancel_mono ιA]
      have A : (lift1 ≫ ℓ) ≫ ιA = pullback.fst p (specAlg A' (FractionRing A')) ≫ p := by
        rw [Category.assoc, hℓ, ← Category.assoc, IsOpenImmersion.lift_fac]
      have B : (pullback.snd p (specAlg A' (FractionRing A')) ≫ Spec.map (CommRingCat.ofHom j)) ≫ ιA
          = pullback.snd p (specAlg A' (FractionRing A')) ≫ specAlg A' (FractionRing A') := by
        rw [Category.assoc]
        congr 1
        change Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (algebraMap A' _)) = _
        rw [← Spec.map_comp]
        exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) hj1
      exact A.trans (pullback.condition.trans B.symm)
    have e1 : π' ≫ pullback.fst _ p = pullback.fst (specAlg A' (FractionRing A')) p ≫
        Spec.map (CommRingCat.ofHom (Subalgebra.val i.unop.1).toRingHom) :=
      baseChangeLimitCone_π_comp_fst A' (FractionRing A') p i
    have e2 : σ.inv ≫ pullback.fst (specAlg A' (FractionRing A')) p =
        pullback.snd p (specAlg A' (FractionRing A')) := pullbackSymmetry_inv_comp_fst _ _
    have e3 : Spec.map (CommRingCat.ofHom j) ≫ φB =
        Spec.map (CommRingCat.ofHom (Subalgebra.val i.unop.1).toRingHom) := by
      change Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom ψ) = _
      rw [← Spec.map_comp]
      exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) hj2
    apply pullback.hom_ext
    · have l1 : (lift1 ≫ h) ≫ pullback.fst _ p = (lift1 ≫ ℓ) ≫ φB :=
        (Category.assoc _ _ _).trans ((congrArg (lift1 ≫ ·) (pullback.lift_fst _ _ _)).trans
          (Category.assoc _ _ _).symm)
      have r1 : (σ.inv ≫ π') ≫ pullback.fst _ p = pullback.snd p (specAlg A' (FractionRing A')) ≫
          Spec.map (CommRingCat.ofHom (Subalgebra.val i.unop.1).toRingHom) :=
        (Category.assoc _ _ _).trans ((congrArg (σ.inv ≫ ·) e1).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e2)))
      exact l1.trans ((congrArg (· ≫ φB) hl1).trans ((Category.assoc _ _ _).trans
        ((congrArg (pullback.snd p (specAlg A' (FractionRing A')) ≫ ·) e3).trans r1.symm)))
    · have l2 : (lift1 ≫ h) ≫ pullback.snd _ p = pullback.fst p (specAlg A' (FractionRing A')) :=
        (Category.assoc _ _ _).trans ((congrArg (lift1 ≫ ·) (pullback.lift_snd _ _ _)).trans
          (IsOpenImmersion.lift_fac _ _ _))
      have r2 : (σ.inv ≫ π') ≫ pullback.snd _ p = pullback.fst p (specAlg A' (FractionRing A')) := by
        rw [Category.assoc]
        exact (congrArg (σ.inv ≫ ·) (baseChangeLimitCone_π_comp_snd A' (FractionRing A') p i)).trans
          (pullbackSymmetry_inv_comp_snd _ _)
      exact l2.trans r2.symm
  let g' : pullback ((specDiagram A' (FractionRing A')).obj i).hom p ⟶ P.left := g
  have hg2' : g' ≫ P.hom = pullback.snd _ p ≫ p := hg2
  have hg1' : σ.inv ≫ π' ≫ g' = f' ≫ pullback.fst P.hom (specAlg A' (FractionRing A')) := by
    have : σ.inv ≫ (π' ≫ g') = σ.inv ≫ a0 := congrArg (σ.inv ≫ ·) hg1
    rw [this]
    simp [a0]
  refine ⟨s, hs, ⟨U, hgen, h ≫ g', ?_, ?_⟩, le_rfl⟩
  · rw [Category.assoc, hg2']
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (pullback.lift_snd _ _ _))
  · show f' ≫ _ = lift1 ≫ h ≫ g'
    rw [← Category.assoc, hlift1, Category.assoc, hg1']

/-- **(S2) Codimension one.**  A partial extension defined over a dense open `D(s)` can be
enlarged to contain all points of `𝒥` whose local ring has Krull dimension `≤ 1`.  Proof: the
finitely many closed points `p ∉ D(s)`; `𝒪_{𝒥,ξ}` is a DVR at the generic point `ξ` of each
(integral, smooth) special fibre; `P` proper ⇒ valuative criterion (`IsProper.exists_lift`)
extends at `ξ`, then spread to an open nbhd of `ξ` (lfp) and glue (separatedness of `P`). -/
theorem exists_partialExt_codim_one [IsAbelianScheme 𝒥] [IsAbelianScheme P]
    {f : restrictGrpObj (FractionRing A') 𝒥 ⟶ restrictGrpObj (FractionRing A') P}
    (s : A') (hs : s ≠ 0) (E : NeronPartialExt 𝒥 P f)
    (hE : (𝒥.hom ⁻¹ᵁ PrimeSpectrum.basicOpen s : 𝒥.left.Opens) ≤ E.U) :
    ∃ E' : NeronPartialExt 𝒥 P f, ∀ x : 𝒥.left,
      ringKrullDim (𝒥.left.presheaf.stalk x) ≤ 1 → x ∈ E'.U := by
  obtain ⟨E', hle, -⟩ := exists_partialExt_glue (f := f) (fun E : NeronPartialExt 𝒥 P f => E.U)
    (fun E => E.map) (fun E => E.comm) (fun E₁ E₂ => NeronPartialExt.map_eq E₁ E₂) E E.gen
    E.compat
  refine ⟨E', fun x hx => ?_⟩
  obtain ⟨Ex, hEx⟩ := exists_partialExt_at E x hx
  exact hle Ex hEx

section Weil

variable [IsAbelianScheme 𝒥] [IsAbelianScheme P]
  {f : restrictGrpObj (FractionRing A') 𝒥 ⟶ restrictGrpObj (FractionRing A') P}

/-- The open `U ×_{A'} U ⊆ 𝒥 ×_{A'} 𝒥` on which `Φ₀ = g ∘ pr₁ - g ∘ pr₂` is defined. -/
def NeronPartialExt.diagDom (E : NeronPartialExt 𝒥 P f) : (𝒥 ⊗ 𝒥).left.Opens :=
  (CartesianMonoidalCategory.fst 𝒥 𝒥).left ⁻¹ᵁ E.U ⊓ (CartesianMonoidalCategory.snd 𝒥 𝒥).left ⁻¹ᵁ E.U

theorem NeronPartialExt.diagDom_le_fst (E : NeronPartialExt 𝒥 P f) :
    E.diagDom ≤ (CartesianMonoidalCategory.fst 𝒥 𝒥).left ⁻¹ᵁ E.U := by
  unfold NeronPartialExt.diagDom; exact inf_le_left

theorem NeronPartialExt.diagDom_le_snd (E : NeronPartialExt 𝒥 P f) :
    E.diagDom ≤ (CartesianMonoidalCategory.snd 𝒥 𝒥).left ⁻¹ᵁ E.U := by
  unfold NeronPartialExt.diagDom; exact inf_le_right

/-- The domain `U` of a partial extension, as an object over `A'`. -/
def NeronPartialExt.toOver (E : NeronPartialExt 𝒥 P f) : Over (Spec (CommRingCat.of A')) :=
  Over.mk (E.U.ι ≫ 𝒥.hom)

/-- The partial extension as a morphism in `Over (Spec A')`. -/
def NeronPartialExt.mapOver (E : NeronPartialExt 𝒥 P f) : E.toOver ⟶ P :=
  Over.homMk E.map E.comm

/-- `U ×_{A'} U` (the open `diagDom`) as an object over `A'`. -/
def NeronPartialExt.diagDomOver (E : NeronPartialExt 𝒥 P f) : Over (Spec (CommRingCat.of A')) :=
  Over.mk (E.diagDom.ι ≫ (𝒥 ⊗ 𝒥).hom)

/-- First projection `U ×_{A'} U ⟶ U` over `A'`. -/
def NeronPartialExt.diagProj1 (E : NeronPartialExt 𝒥 P f) : E.diagDomOver ⟶ E.toOver :=
  Over.homMk ((CartesianMonoidalCategory.fst 𝒥 𝒥).left.resLE E.U E.diagDom E.diagDom_le_fst) (by
    simp only [NeronPartialExt.diagDomOver, NeronPartialExt.toOver, Over.mk_hom]
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
    exact congrArg (E.diagDom.ι ≫ ·) (Over.w (CartesianMonoidalCategory.fst 𝒥 𝒥)))

/-- Second projection `U ×_{A'} U ⟶ U` over `A'`. -/
def NeronPartialExt.diagProj2 (E : NeronPartialExt 𝒥 P f) : E.diagDomOver ⟶ E.toOver :=
  Over.homMk ((CartesianMonoidalCategory.snd 𝒥 𝒥).left.resLE E.U E.diagDom E.diagDom_le_snd) (by
    simp only [NeronPartialExt.diagDomOver, NeronPartialExt.toOver, Over.mk_hom]
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
    exact congrArg (E.diagDom.ι ≫ ·) (Over.w (CartesianMonoidalCategory.snd 𝒥 𝒥)))

/-- The difference map `Φ₀ = g ∘ pr₁ - g ∘ pr₂ : U ×_{A'} U → P` (a morphism over `A'`). -/
def NeronPartialExt.diagDiff (E : NeronPartialExt 𝒥 P f) : E.diagDomOver ⟶ P :=
  CartesianMonoidalCategory.lift
    (E.diagProj1 ≫ E.mapOver)
    (E.diagProj2 ≫ E.mapOver ≫ ι[P]) ≫ μ[P]

/-- **(W1) Purity along the diagonal.**  If `E` is defined at all points of codimension `≤ 1` of
`𝒥`, then for every `z ∈ 𝒥` the difference map `Φ₀` extends to an open neighbourhood `N` of the
diagonal point `(z, z)` of `𝒥 ×_{A'} 𝒥` (morphism `Ψ` over `A'`, agreeing with `Φ₀` on `N ∩ U×U`).
Proof: relative version of `KLOS.AV.dexists_extension_of_mem_localSubring` /
`exists_codim_le_one_not_mem_localSubring` (stalks of `𝒥 ×_{A'} 𝒥` are UFDs, being regular as
smooth over a Dedekind domain), see `domain_eq_top` in `WeilClosed.lean`. -/
theorem NeronPartialExt.exists_diag_extension (E : NeronPartialExt 𝒥 P f)
    (hE : ∀ x : 𝒥.left, ringKrullDim (𝒥.left.presheaf.stalk x) ≤ 1 → x ∈ E.U) (z : 𝒥.left) :
    ∃ (N : (𝒥 ⊗ 𝒥).left.Opens) (_ : (CartesianMonoidalCategory.lift (𝟙 𝒥) (𝟙 𝒥)).left z ∈ N)
      (Ψ : (N : Scheme) ⟶ P.left), Ψ ≫ P.hom = N.ι ≫ (𝒥 ⊗ 𝒥).hom ∧
      (𝒥 ⊗ 𝒥).left.homOfLE (inf_le_left : N ⊓ E.diagDom ≤ N) ≫ Ψ =
        (𝒥 ⊗ 𝒥).left.homOfLE (inf_le_right : N ⊓ E.diagDom ≤ E.diagDom) ≫ E.diagDiff.left := by
  open KLOS.Descent.WE KLOS.AV in
  haveI hsm : Smooth 𝒥.hom := abelianScheme_smooth' 𝒥
  haveI := isAbelianScheme_tensor 𝒥
  haveI hsm2 : Smooth (𝒥 ⊗ 𝒥).hom := abelianScheme_smooth' (𝒥 ⊗ 𝒥)
  haveI : IsIntegral 𝒥.left := isIntegral_left
  haveI : IsIntegral (𝒥 ⊗ 𝒥).left := isIntegral_left (𝒥 := 𝒥 ⊗ 𝒥)
  haveI : IsIntegral (KLOS.Descent.WE.dP 𝒥) := inferInstanceAs (IsIntegral (𝒥 ⊗ 𝒥).left)
  haveI : IsLocallyNoetherian 𝒥.left := LocallyOfFiniteType.isLocallyNoetherian 𝒥.hom
  haveI : CompactSpace 𝒥.left := QuasiCompact.compactSpace_of_compactSpace 𝒥.hom
  haveI : IsNoetherian 𝒥.left := AlgebraicGeometry.IsNoetherian.mk
  haveI : IsLocallyNoetherian (𝒥 ⊗ 𝒥).left := LocallyOfFiniteType.isLocallyNoetherian (𝒥 ⊗ 𝒥).hom
  haveI : CompactSpace (𝒥 ⊗ 𝒥).left := QuasiCompact.compactSpace_of_compactSpace (𝒥 ⊗ 𝒥).hom
  haveI : IsNoetherian (𝒥 ⊗ 𝒥).left := AlgebraicGeometry.IsNoetherian.mk
  haveI : IsNoetherian (KLOS.Descent.WE.dP 𝒥) := inferInstanceAs (IsNoetherian (𝒥 ⊗ 𝒥).left)
  have hreg : IsRegular (𝒥 ⊗ 𝒥).left := isRegular_of_smooth_over_regular (𝒥 ⊗ 𝒥).hom
  have hUFD' : ∀ p : (𝒥 ⊗ 𝒥).left, UniqueFactorizationMonoid ((𝒥 ⊗ 𝒥).left.presheaf.stalk p) :=
    fun p => by
    have h := ((isRegular_tfae (𝒥 ⊗ 𝒥).left).out 1 2).mp hreg
    have := h.2 p
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  have hUFD : ∀ p : KLOS.Descent.WE.dP 𝒥,
      UniqueFactorizationMonoid ((KLOS.Descent.WE.dP 𝒥).presheaf.stalk p) := hUFD'
  haveI : IsSeparated 𝒥.hom := inferInstance
  haveI : IsClosedImmersion (KLOS.Descent.WE.dδ 𝒥) := by
    show IsClosedImmersion (pullback.diagonal 𝒥.hom)
    infer_instance
  haveI : LocallyOfFinitePresentation P.hom := inferInstance
  haveI : IsSeparated P.hom := inferInstance
  have hdiag : (CartesianMonoidalCategory.lift (𝟙 𝒥) (𝟙 𝒥)).left = KLOS.Descent.WE.dδ 𝒥 := by
    apply pullback.hom_ext <;> simp [KLOS.Descent.WE.dδ]
  rw [hdiag]
  have hf₀ : E.map ≫ P.hom = E.U.ι ≫ 𝒥.hom := E.comm
  have hUne : (E.U : Set 𝒥.left).Nonempty := by
    have hη : η[𝒥].left ≫ 𝒥.hom = 𝟙 _ := by simpa using Over.w η[𝒥]
    have hc : (specAlg A' (FractionRing A') ≫ η[𝒥].left) ≫ 𝒥.hom =
        𝟙 (Spec (CommRingCat.of (FractionRing A'))) ≫ specAlg A' (FractionRing A') := by
      rw [Category.assoc, hη]; simp
    refine ⟨η[𝒥].left (specAlg A' (FractionRing A') (IsLocalRing.closedPoint _)), E.gen ⟨
      (pullback.lift (specAlg A' (FractionRing A') ≫ η[𝒥].left) (𝟙 _) hc)
        (IsLocalRing.closedPoint _), ?_⟩⟩
    exact congrArg (fun g => g (IsLocalRing.closedPoint (CommRingCat.of (FractionRing A'))))
      (pullback.lift_fst (specAlg A' (FractionRing A') ≫ η[𝒥].left) (𝟙 _) hc)
  have hξ : genericPoint 𝒥.left ∈ E.U :=
    (genericPoint_spec 𝒥.left).mem_open_set_iff E.U.2 |>.mpr (by simpa using hUne)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := P.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[P].left (𝒥.hom z))) isOpen_univ
  have hVe : ∀ y : 𝒥.left, y ⤳ z → η[P].left (𝒥.hom y) ∈ V := fun y hy =>
    ((hy.map 𝒥.hom.continuous).map η[P].left.continuous).mem_open V.2 hxV
  obtain ⟨ρ, hρ⟩ := dexists_genRingMap (X := 𝒥) (A := P) (U := E.U) (f₀ := E.map) hf₀ hV hξ (hVe _ (genericPoint_specializes _))
  by_cases hall : ∀ r, ρ r ∈ localSubring (KLOS.Descent.WE.dP 𝒥) (KLOS.Descent.WE.dδ 𝒥 z)
  · exact dexists_extension_of_mem_localSubring (X := 𝒥) (A := P) (U := E.U) (f₀ := E.map) hf₀ hV hUne hρ _ hall
  · push Not at hall
    obtain ⟨r, hr⟩ := hall
    obtain ⟨y, hyz, hy1, hy2⟩ := exists_codim_le_one_not_mem_localSubring
      (KLOS.Descent.WE.dδ 𝒥) hUFD z (ρ r) hr
    exact absurd (dbridge_mem_localSubring (X := 𝒥) (A := P) (U := E.U) (f₀ := E.map) hf₀ hV hUne hρ (hE y hy1) (hVe y hyz) r) hy2

theorem agree_comm {Y : Scheme} (X : Scheme) (A B : X.Opens) (f : (A : Scheme) ⟶ Y)
    (g : (B : Scheme) ⟶ Y)
    (h : X.homOfLE (inf_le_left : A ⊓ B ≤ A) ≫ f = X.homOfLE (inf_le_right : A ⊓ B ≤ B) ≫ g) :
    X.homOfLE (inf_le_left : B ⊓ A ≤ B) ≫ g = X.homOfLE (inf_le_right : B ⊓ A ≤ A) ≫ f := by
  have e1 : X.homOfLE (inf_le_left : B ⊓ A ≤ B) =
      X.homOfLE ((inf_comm B A).le : B ⊓ A ≤ A ⊓ B) ≫ X.homOfLE (inf_le_right : A ⊓ B ≤ B) := by
    rw [← cancel_mono B.ι]; simp
  have e2 : X.homOfLE (inf_le_right : B ⊓ A ≤ A) =
      X.homOfLE ((inf_comm B A).le : B ⊓ A ≤ A ⊓ B) ≫ X.homOfLE (inf_le_left : A ⊓ B ≤ A) := by
    rw [← cancel_mono A.ι]; simp
  rw [e1, e2, Category.assoc, Category.assoc, h]

/-- Evaluation of the difference map on `Q`-points of `U × U`. -/
theorem NeronPartialExt.diagDiff_apply (E : NeronPartialExt 𝒥 P f) (N : (𝒥 ⊗ 𝒥).left.Opens)
    (Ψ : (N : Scheme) ⟶ P.left)
    (hag : (𝒥 ⊗ 𝒥).left.homOfLE (inf_le_left : N ⊓ E.diagDom ≤ N) ≫ Ψ =
        (𝒥 ⊗ 𝒥).left.homOfLE (inf_le_right : N ⊓ E.diagDom ≤ E.diagDom) ≫ E.diagDiff.left)
    {Q : Over (Spec (CommRingCat.of A'))} (a b : Q ⟶ uOver E.U) (c : Q.left ⟶ (N : Scheme))
    (hc : c ≫ N.ι = (CartesianMonoidalCategory.lift (a ≫ uInc E.U) (b ≫ uInc E.U)).left) :
    c ≫ Ψ = (CartesianMonoidalCategory.lift (a ≫ mOver E.U E.map E.comm)
      (b ≫ mOver E.U E.map E.comm ≫ ι[P]) ≫ μ[P]).left := by
  set L := CartesianMonoidalCategory.lift (a ≫ uInc E.U) (b ≫ uInc E.U) with hL
  have hLfst : L ≫ CartesianMonoidalCategory.fst 𝒥 𝒥 = a ≫ uInc E.U :=
    CartesianMonoidalCategory.lift_fst _ _
  have hLsnd : L ≫ CartesianMonoidalCategory.snd 𝒥 𝒥 = b ≫ uInc E.U :=
    CartesianMonoidalCategory.lift_snd _ _
  have hrange : Set.range (c ≫ N.ι) ⊆ ((N ⊓ E.diagDom : (𝒥 ⊗ 𝒥).left.Opens) : Set _) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(c.base x).2, ?_, ?_⟩
    · show (CartesianMonoidalCategory.fst 𝒥 𝒥).left ((c ≫ N.ι) x) ∈ E.U
      rw [hc]
      have := congrArg (fun f => f.left x) hLfst
      simp only [Over.comp_left, Scheme.Hom.comp_apply] at this
      rw [this]
      exact (a.left.base x).2
    · show (CartesianMonoidalCategory.snd 𝒥 𝒥).left ((c ≫ N.ι) x) ∈ E.U
      rw [hc]
      have := congrArg (fun f => f.left x) hLsnd
      simp only [Over.comp_left, Scheme.Hom.comp_apply] at this
      rw [this]
      exact (b.left.base x).2
  let e : Q.left ⟶ ((N ⊓ E.diagDom : (𝒥 ⊗ 𝒥).left.Opens) : Scheme) :=
    IsOpenImmersion.lift (N ⊓ E.diagDom).ι (c ≫ N.ι) (by rw [Scheme.Opens.range_ι]; exact hrange)
  have he : e ≫ (N ⊓ E.diagDom).ι = c ≫ N.ι := IsOpenImmersion.lift_fac _ _ _
  have hc' : c = e ≫ (𝒥 ⊗ 𝒥).left.homOfLE (inf_le_left : N ⊓ E.diagDom ≤ N) := by
    rw [← cancel_mono N.ι]; simp [he]
  let d : Q.left ⟶ (E.diagDom : Scheme) :=
    e ≫ (𝒥 ⊗ 𝒥).left.homOfLE (inf_le_right : N ⊓ E.diagDom ≤ E.diagDom)
  have hd : d ≫ E.diagDom.ι = L.left := by
    simp only [d, Category.assoc, Scheme.homOfLE_ι]; rw [he, hc]
  let dO : Q ⟶ E.diagDomOver := Over.homMk d (by
    show d ≫ E.diagDom.ι ≫ (𝒥 ⊗ 𝒥).hom = Q.hom
    rw [← Category.assoc, hd]; exact Over.w L)
  have hp1 : dO ≫ E.diagProj1 = a := by
    apply Over.OverMorphism.ext
    show d ≫ (CartesianMonoidalCategory.fst 𝒥 𝒥).left.resLE E.U E.diagDom E.diagDom_le_fst = a.left
    refine (cancel_mono E.U.ι).1 ?_
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hd]
    exact congrArg (fun f => f.left) hLfst
  have hp2 : dO ≫ E.diagProj2 = b := by
    apply Over.OverMorphism.ext
    show d ≫ (CartesianMonoidalCategory.snd 𝒥 𝒥).left.resLE E.U E.diagDom E.diagDom_le_snd = b.left
    refine (cancel_mono E.U.ι).1 ?_
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hd]
    exact congrArg (fun f => f.left) hLsnd
  have key : dO ≫ E.diagDiff = CartesianMonoidalCategory.lift (a ≫ mOver E.U E.map E.comm)
      (b ≫ mOver E.U E.map E.comm ≫ ι[P]) ≫ μ[P] := by
    unfold NeronPartialExt.diagDiff
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← Category.assoc, hp1,
      ← Category.assoc, ← Category.assoc, hp2]
    rfl
  rw [hc', Category.assoc, hag, ← Category.assoc]
  exact congrArg (fun f => f.left) key

/-- **(W2) Translation.**  If `Φ₀` extends to a neighbourhood of the diagonal point `(z, z)`, then
`g` extends to a neighbourhood of `z` (a partial extension `E'` defined at `z`).
Proof: relative version of `KLOS.AV.dtranslate`: after an étale (strictly henselian) base change
`T → Spec A'` there is a section `u` of `𝒥_T` through a point of `U ∩ {y : (z,y) ∈ N}`
(smooth ⇒ sections lift); `x ↦ Ψ(x,u) + g(u)` extends `g` near `z` on `𝒥_T`; descend along the flat
surjection `𝒥_T → 𝒥` (`KLOS.AV.descent_local_extension`), and glue. -/
theorem NeronPartialExt.exists_partialExt_of_diag_extension (E : NeronPartialExt 𝒥 P f)
    (z : 𝒥.left) (N : (𝒥 ⊗ 𝒥).left.Opens)
    (hz : (CartesianMonoidalCategory.lift (𝟙 𝒥) (𝟙 𝒥)).left z ∈ N)
    (Ψ : (N : Scheme) ⟶ P.left) (hΨ : Ψ ≫ P.hom = N.ι ≫ (𝒥 ⊗ 𝒥).hom)
    (hag : (𝒥 ⊗ 𝒥).left.homOfLE (inf_le_left : N ⊓ E.diagDom ≤ N) ≫ Ψ =
        (𝒥 ⊗ 𝒥).left.homOfLE (inf_le_right : N ⊓ E.diagDom ≤ E.diagDom) ≫ E.diagDiff.left) :
    ∃ E' : NeronPartialExt 𝒥 P f, z ∈ E'.U := by
  obtain ⟨N₀, hzN₀, Ψ₀, h1, h2⟩ := exists_local_extension_of_diag E.U E.gen E.map E.comm z N hz Ψ hΨ
    (fun Q a b c hc => E.diagDiff_apply N Ψ hag a b c hc)
  let Us : Bool → 𝒥.left.Opens := fun b => cond b E.U N₀
  let ms : ∀ b, (Us b : Scheme) ⟶ P.left := fun b => match b with
    | true => E.map
    | false => Ψ₀
  have hcomm : ∀ b, ms b ≫ P.hom = (Us b).ι ≫ 𝒥.hom := fun b => by
    cases b
    · exact h1
    · exact E.comm
  have hagree : ∀ i j, 𝒥.left.homOfLE (inf_le_left : Us i ⊓ Us j ≤ Us i) ≫ ms i =
      𝒥.left.homOfLE (inf_le_right : Us i ⊓ Us j ≤ Us j) ≫ ms j := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact h2
    · exact agree_comm 𝒥.left N₀ E.U _ _ h2
    · rfl
  obtain ⟨E', hle, -⟩ := exists_partialExt_glue (f := f) Us ms hcomm hagree true E.gen E.compat
  exact ⟨E', hle false hzN₀⟩

/-- **(S3a) Weil extension, the key step** (BLR 4.4/1, relative version of
`KLOS.AV.weil_extension`).  A partial map from an abelian scheme `𝒥` over a Dedekind domain into an
abelian scheme `P`, defined at all points of `𝒥` whose local ring has Krull dimension `≤ 1`, extends
to a partial extension defined everywhere.  (Note: `E.U = ⊤` for the given `E` is false in general,
since `E` need not be maximal.)  Proof: for each `z`, (W1) + (W2) give an extension defined at `z`;
glue all of them (separatedness of `P`). -/
theorem NeronPartialExt.exists_top [IsAbelianScheme 𝒥] [IsAbelianScheme P]
    (E : NeronPartialExt 𝒥 P f)
    (hE : ∀ x : 𝒥.left, ringKrullDim (𝒥.left.presheaf.stalk x) ≤ 1 → x ∈ E.U) :
    ∃ E' : NeronPartialExt 𝒥 P f, E'.U = ⊤ := by
  obtain ⟨E', hle, -⟩ := exists_partialExt_glue (f := f) (fun E : NeronPartialExt 𝒥 P f => E.U)
    (fun E => E.map) (fun E => E.comm) (fun E₁ E₂ => NeronPartialExt.map_eq E₁ E₂) E E.gen
    E.compat
  refine ⟨E', eq_top_iff.2 fun z _ => ?_⟩
  obtain ⟨N, hz, Ψ, hΨ, hag⟩ := E.exists_diag_extension hE z
  obtain ⟨Ez, hEz⟩ := E.exists_partialExt_of_diag_extension z N hz Ψ hΨ hag
  exact hle Ez hEz

end Weil

/-- **(S3) Weil extension in codimension `≥ 2`** (BLR 4.4/1, relative version of
`weil_extend_rational`).  A partial map from a smooth `A'`-scheme into an abelian scheme which is
defined at all points of codimension `≤ 1` is defined everywhere. -/
theorem exists_extend_of_codim_one [IsAbelianScheme 𝒥] [IsAbelianScheme P]
    {f : restrictGrpObj (FractionRing A') 𝒥 ⟶ restrictGrpObj (FractionRing A') P}
    (E : NeronPartialExt 𝒥 P f)
    (hE : ∀ x : 𝒥.left, ringKrullDim (𝒥.left.presheaf.stalk x) ≤ 1 → x ∈ E.U) :
    ∃ F : 𝒥 ⟶ P, (Over.pullback (specAlg A' (FractionRing A'))).map F = f := by
  obtain ⟨E, hU⟩ := E.exists_top hE
  haveI : IsIso E.U.ι := by
    rw [hU]; exact inferInstanceAs (IsIso 𝒥.left.topIso.hom)
  let F : 𝒥 ⟶ P := Over.homMk (inv E.U.ι ≫ E.map) (by
    rw [Category.assoc, E.comm, IsIso.inv_hom_id_assoc])
  refine ⟨F, ?_⟩
  apply Over.OverMorphism.ext
  have hl : IsOpenImmersion.lift E.U.ι (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))
      (by rw [Scheme.Opens.range_ι]; exact E.gen) =
      pullback.fst 𝒥.hom (specAlg A' (FractionRing A')) ≫ inv E.U.ι := by
    rw [← cancel_mono E.U.ι]; simp
  have hc := E.compat
  rw [hl, Category.assoc] at hc
  apply pullback.hom_ext
  · simp only [Over.pullback_map_left, pullback.lift_fst, F, Over.homMk_left]
    exact hc.symm
  · simp only [Over.pullback_map_left, pullback.lift_snd]
    have h := Over.w f
    exact h.symm

/-- **(S4) Homomorphism.**  An extension `F` of a homomorphism `f` of generic fibres is a
homomorphism: `F ∘ μ` and `μ ∘ (F × F)` agree on the generic fibre of `𝒥 ×_{A'} 𝒥` (schematically
dense since flat over `A'`), and `P` is separated (`ext_of_isDominant_of_isSeparated`, cf.
`neron_ext_unique`). -/
theorem isMonHom_of_generic [IsAbelianScheme 𝒥] [IsAbelianScheme P]
    {f : restrictGrpObj (FractionRing A') 𝒥 ⟶ restrictGrpObj (FractionRing A') P} [IsMonHom f]
    (F : 𝒥 ⟶ P) (h : (Over.pullback (specAlg A' (FractionRing A'))).map F = f) :
    IsMonHom F := by
  set g := specAlg A' (FractionRing A') with hg
  set L := Over.pullback g with hL
  haveI := isDominant_specAlg (A' := A')
  haveI : IsSchemeTheoreticallyDominant g := .of_isDominant _
  -- uniqueness for any flat reduced source
  have key : ∀ (X : Over (Spec (CommRingCat.of A'))) [Flat X.hom] [IsReduced X.left]
      (a b : X ⟶ P), L.map a = L.map b → a = b := by
    intro X _ _ a b hab
    haveI : IsSchemeTheoreticallyDominant (pullback.fst X.hom g) := inferInstance
    haveI : IsDominant (pullback.fst X.hom g) := inferInstance
    haveI : IsSeparated P.hom := inferInstance
    have hl := congr_arg (fun m => m.left) hab
    refine Over.OverMorphism.ext ?_
    refine ext_of_isDominant_of_isSeparated P.hom (by simp) (pullback.fst X.hom g) ?_
    have := congr_arg (· ≫ pullback.fst P.hom g) hl
    have e : ∀ G : X ⟶ P, (L.map G).left ≫ pullback.fst P.hom g =
        pullback.fst X.hom g ≫ G.left := fun G => by
      simp only [L, Over.pullback, Over.pullback_map_left]
      exact pullback.lift_fst _ _ _
    rwa [e, e] at this
  haveI hsm : Smooth 𝒥.hom := abelianScheme_smooth' 𝒥
  haveI := isReduced_left (𝒥 := 𝒥)
  haveI hS : IsReduced (Spec (CommRingCat.of A')) := inferInstance
  haveI : Flat (𝒥 ⊗ 𝒥).hom := by
    rw [CategoryTheory.Over.tensorObj_hom]; infer_instance
  haveI : Smooth (𝒥 ⊗ 𝒥).hom := by
    rw [CategoryTheory.Over.tensorObj_hom]; infer_instance
  haveI : IsReduced (𝒥 ⊗ 𝒥).left := isReduced_of_smooth_of_isReduced (𝒥 ⊗ 𝒥).hom
  haveI : Flat (𝟙_ (Over (Spec (CommRingCat.of A')))).hom := by
    rw [CategoryTheory.Over.tensorUnit_hom]
    haveI : IsOpenImmersion (𝟙 (Spec (CommRingCat.of A'))) := inferInstance
    infer_instance
  haveI : IsReduced (𝟙_ (Over (Spec (CommRingCat.of A')))).left := hS
  have hmul := IsMonHom.mul_hom f
  have hone := IsMonHom.one_hom f
  subst h
  haveI : IsIso (Functor.LaxMonoidal.ε L) := (Functor.Monoidal.εIso L).isIso_hom
  haveI : ∀ A B : Over (Spec (CommRingCat.of A')), IsIso (Functor.LaxMonoidal.μ L A B) :=
    fun A B => (Functor.Monoidal.μIso L A B).isIso_hom
  refine ⟨?_, ?_⟩
  · apply key
    have h1 : Functor.LaxMonoidal.ε L ≫ L.map η[𝒥] ≫ L.map F =
        Functor.LaxMonoidal.ε L ≫ L.map η[P] := hone
    rw [L.map_comp]
    exact (cancel_epi _).1 h1
  · apply key
    have h1 : Functor.LaxMonoidal.μ L 𝒥 𝒥 ≫ L.map μ[𝒥] ≫ L.map F =
        (L.map F ⊗ₘ L.map F) ≫ Functor.LaxMonoidal.μ L P P ≫ L.map μ[P] := hmul
    rw [Functor.LaxMonoidal.μ_natural_assoc] at h1
    rw [L.map_comp, L.map_comp]
    exact (cancel_epi _).1 h1

end KLOS.Neron.Spec

end
