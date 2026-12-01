module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UnitSpreading
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.PicardScheme.SectionPullbackInvertible
public import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardSequenceMiddleExactness
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

set_option maxSynthPendingDepth 3

/-!
# Uniqueness of rigidified line bundles
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules Stacks.PicardFunctor
  Polynomial

universe u

namespace KLOS.Neron.Spec.G.R2.Export

section U

variable {X S : Scheme.{u}}

/-- **(U)** A line bundle on `X` that is pulled back from `S` and trivial along a section is
trivial: `ker (s^*) ∩ p^* Pic S = 0`. -/
theorem picardGroup_eq_zero_of_pullback_of_section (p : X ⟶ S) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (N : X.picardGroup) (M : S.picardGroup) (hN : N = pullbackPicardHom p M)
    (h0 : pullbackPicardHom s N = 0) : N = 0 := by
  have hM : M = 0 := by
    have := pullbackPicardHom_comp_apply s p M
    rw [hs, pullbackPicardHom_id] at this
    rw [← hN] at this
    simpa [h0] using this
  rw [hN, hM, map_zero]

end U

section Unit

/-- `𝒪_Y ≅ f_*𝒪_X` can be checked on affine opens of `Y`. -/
theorem isIso_c_of_isAffineOpen {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ U : Y.Opens, IsAffineOpen U → IsIso (f.app U)) : IsIso f.c := by
  let φ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward _ f.base).obj X.sheaf := ⟨f.c⟩
  have : IsIso φ := by
    refine TopCat.Sheaf.isIso_iff_isIso_basis (B := fun U : Y.affineOpens => (U : Y.Opens))
      ?_ (fun U => h U U.2)
    simpa using Y.isBasis_affineOpens
  exact (inferInstance : IsIso ((TopCat.Sheaf.forget _ _).map φ))

theorem geometricallyIntegral_comp_isIso {X Y T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ T) [IsIso g]
    [GeometricallyIntegral f] : GeometricallyIntegral (f ≫ g) :=
  haveI : MorphismProperty.RespectsIso (@GeometricallyIntegral) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyIntegral)
  MorphismProperty.RespectsIso.postcomp (@GeometricallyIntegral) g f ‹_›

theorem bijective_appTop_of_isAffine {W Z : Scheme.{u}} [IsAffine Z] (q : W ⟶ Z) [IsProper q] [Flat q]
    [LocallyOfFinitePresentation q] [GeometricallyIntegral q] : Function.Bijective q.appTop := by
  have h1 := geometricallyIntegral_comp_isIso q (Scheme.isoSpec Z).hom
  have := Stacks.AlgebraicGeometry.ProperFlatGlobalSections.bijective_globalRingHom_of_geometricallyIntegral (q ≫ (Scheme.isoSpec Z).hom)
  rw [Stacks.Cech.globalRingHom, Scheme.Hom.comp_appTop] at this
  have e3 : toSpecΓ (CommRingCat.of Γ(Z, ⊤)) ≫ Z.isoSpec.hom.appTop = 𝟙 _ := by
    have h := Iso.inv_hom_id (Scheme.ΓSpecIso Γ(Z, ⊤))
    rw [Scheme.ΓSpecIso_inv] at h
    refine Eq.trans ?_ (h.trans rfl)
    exact congrArg₂ (· ≫ ·) (by simp; rfl) (Scheme.toSpecΓ_appTop Z)
  have e2 : toSpecΓ (CommRingCat.of Γ(Z, ⊤)) ≫ (q ≫ Z.isoSpec.hom).appTop = q.appTop := by
    rw [Scheme.Hom.comp_appTop]
    erw [← Category.assoc, e3, Category.id_comp]
  rw [← e2]
  exact this

theorem isIso_app_of_isAffineOpen {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyIntegral f] (U : Y.Opens) (hU : IsAffineOpen U) : IsIso (f.app U) := by
  haveI : IsAffine (U : Scheme) := hU
  have h := bijective_appTop_of_isAffine (f ∣_ U)
  rw [morphismRestrict_appTop] at h
  have h2 := (ConcreteCategory.isIso_iff_bijective _).2 h
  have h3 : IsIso (f.app (U.ι ''ᵁ ⊤)) := by
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ (f.app (U.ι ''ᵁ ⊤)) _ ?_ h2
    apply Functor.map_isIso
  rwa [Scheme.Opens.ι_image_top] at h3

/-- **Universal `𝒪_S ≅ p_*𝒪_X`.** For `p` proper, flat, of finite presentation with geometrically
integral fibres, the comparison `p.c : 𝒪_S ⟶ p_*𝒪_X` is an isomorphism, and so is that of every
base change. -/
theorem isIso_c_of_geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [Flat f]
    [LocallyOfFinitePresentation f] [GeometricallyIntegral f] : IsIso f.c :=
  isIso_c_of_isAffineOpen f fun U hU => isIso_app_of_isAffineOpen f U hU

theorem isIso_c_pullback_snd {X S T : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) [IsProper p] [Flat p]
    [LocallyOfFinitePresentation p] [GeometricallyIntegral p] : IsIso (pullback.snd p g).c :=
  isIso_c_of_geometricallyIntegral _

end Unit


section Descent

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

theorem exists_schemePullbackClass_eq_of_locally_zero
    (hOiso : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c)
    (T : BigFppfOver B S hS) (E : PreZeroHypercover.{u + 1} T)
    (hE : BigFppfOver.IsCovering B S hS ⟨T, E⟩)
    (c : Stacks.Picard.ofScheme (baseChange B hX hS f T))
    (hloc : ∀ i, Stacks.Picard.schemePullbackClass (baseChangeMap B hX hS f (E.f i)) c = 0) :
    ∃ P : Stacks.Picard.ofScheme ((BigFppfOver.toScheme B S hS).obj T),
      Stacks.Picard.schemePullbackClass (baseChangeProj B hX hS f T) P = c := by
  obtain ⟨P, hP⟩ := exists_schemePullbackClass_baseChangeProj_eq B hX hS f hOiso E
      (Stacks.Picard.picardRepresentative (baseChange B hX hS f T).toRingedSpace c).obj
      (fun i => ((Stacks.Picard.nonempty_pullHomIso_of_schemePullbackClass_eq_zero
          (baseChangeMap B hX hS f (E.f i)) c (hloc i)).map fun e =>
        AlgebraicGeometry.Scheme.Modules.pullbackUnitIso
            (baseChangeProj B hX hS f (E.X i)) ≪≫
          (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso
            (baseChangeMap B hX hS f (E.f i))).symm ≪≫ e.symm).some)
      hE (Stacks.Picard.picardRepresentative (baseChange B hX hS f T).toRingedSpace c).property
  exact ⟨P, hP.trans (Stacks.Picard.classOf_picardRepresentative
      (baseChange B hX hS f T).toRingedSpace c)⟩

section Cover

variable {S' : Scheme.{u}} (hS' : B.Contains S') (q : S' ⟶ S) [Flat q] [LocallyOfFinitePresentation q]
  [Surjective q]

/-- The one-member family `{q}` as a covering of `S` in `Sch_κ`. -/
def qCovering : Covering B.Schemes :=
  ⟨B.obj hS, PreZeroHypercover.singleton (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS)⟩

theorem qCovering_isFppf : IsFppfCovering (qCovering B hS hS' q) := by
  rw [IsFppfCovering, Precoverage.mem_comap_iff]
  have h := Scheme.Hom.singleton_mem_fppfPrecoverage q
  have e : Presieve.map (schemeBelowInclusion B.cutoff) (qCovering B hS hS' q).snd.presieve₀ =
      Presieve.singleton q := by
    funext Z
    ext g
    constructor
    · rintro ⟨_, _, _⟩
      exact Presieve.singleton.mk
    · rintro ⟨⟩
      exact Presieve.map.of (Presieve.ofArrows.mk PUnit.unit)
  rw [e]
  exact h


theorem exists_selected_cover :
    ∃ E : PreZeroHypercover.{u + 1} (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS),
      BigFppfOver.IsCovering B S hS ⟨_, E⟩ ∧
      ∀ i, ∃ h : (E.X i).left = B.obj hS',
        (E.f i).left = eqToHom h ≫ (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS) := by
  obtain ⟨⟨U', F'⟩, hb, h, hc⟩ :=
    B.fppf_has_representative (qCovering B hS hS' q) (qCovering_isFppf B hS hS' q)
  change B.obj hS = U' at h
  subst h
  obtain ⟨-, β, hβ, hf⟩ := hc
  refine ⟨{ I₀ := F'.I₀, X := fun j => Over.mk (F'.f j), f := fun j => Over.homMk (F'.f j) }, hb, ?_⟩
  intro j
  exact ⟨hβ j, hf j⟩


theorem pullbackClass_baseChangeMap_eq_zero_of_eq
    (c : Stacks.Picard.ofScheme (baseChange B hX hS f (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS)))
    (hq : Stacks.Picard.schemePullbackClass (baseChangeMap B hX hS f
      (Over.homMk (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS) :
        (Over.mk (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
          Over.mk (𝟙 (B.obj hS)))) c = 0)
    (Z : BigFppfOver B S hS) (g : Z ⟶ Over.mk (𝟙 (B.obj hS))) (h : Z.left = B.obj hS')
    (hg : g.left = eqToHom h ≫ (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS)) :
    Stacks.Picard.schemePullbackClass (baseChangeMap B hX hS f g) c = 0 := by
  obtain ⟨Zl, ⟨⟨⟩⟩, Zh⟩ := Z
  obtain ⟨gl, ⟨⟨⟩⟩, gw⟩ := g
  change Zl = B.obj hS' at h
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hg
  subst hg
  have hZ : Zh = ObjectProperty.homMk q := by simpa using gw.symm
  subst hZ
  exact hq


theorem exists_pullback_of_fppf_cover
    (hOiso : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c)
    (c : Stacks.Picard.ofScheme (baseChange B hX hS f (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS)))
    (hq : Stacks.Picard.schemePullbackClass (baseChangeMap B hX hS f
      (Over.homMk (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS) :
        (Over.mk (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
          Over.mk (𝟙 (B.obj hS)))) c = 0) :
    ∃ P : Stacks.Picard.ofScheme S,
      Stacks.Picard.schemePullbackClass (baseChangeProj B hX hS f
        (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS)) P = c := by
  obtain ⟨E, hE, hEf⟩ := exists_selected_cover B hS hS' q
  exact exists_schemePullbackClass_eq_of_locally_zero B hX hS f hOiso _ E hE c fun i => by
    obtain ⟨h, hg⟩ := hEf i
    exact pullbackClass_baseChangeMap_eq_zero_of_eq B hX hS f hS' q c hq (E.X i) (E.f i) h hg

end Cover

theorem exists_pullbackPicard_of_fppf_cover {X S S' : Scheme.{u}} (p : X ⟶ S) (q : S' ⟶ S)
    [Flat q] [LocallyOfFinitePresentation q] [Surjective q]
    (hO : ∀ {T : Scheme.{u}} (g : T ⟶ S), IsIso (pullback.snd p g).toLRSHom.toHom.c)
    (N : X.picardGroup) (hN : pullbackPicardHom (pullback.fst p q) N = 0) :
    ∃ M : S.picardGroup, pullbackPicardHom p M = N := by
  have : Small.{u} ({X, S, S'} : Set Scheme.{u}) := inferInstance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing ({X, S, S'} : Set Scheme.{u})
  have hX : B.Contains X := hB _ (by simp)
  have hS : B.Contains S := hB _ (by simp)
  have hS' : B.Contains S' := hB _ (by simp)
  obtain ⟨f, rfl⟩ : ∃ f : B.obj hX ⟶ B.obj hS, B.inclusion.map f = p := ⟨B.inclusion.preimage p, B.inclusion.map_preimage _⟩
  have hOiso : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c :=
    fun U => hO (B.inclusion.map U.hom)
  let e : baseChange B hX hS f (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS) ⟶ X :=
    pullback.fst (B.inclusion.map f) (𝟙 S)
  haveI : IsIso e := inferInstance
  have hbridge : ∀ {Y Z : Scheme.{u}} (φ : Y ⟶ Z) (x : Z.picardGroup),
      pullbackPicardHom φ x = Stacks.Picard.schemePullbackClass φ x := by
    intro Y Z φ x
    obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq Z.presheaf Z.ringCatIsSheaf x
    refine (pullbackPicardHom_picardClass φ L hL).trans ?_
    exact (Stacks.Picard.pullbackClass_classOf φ.toLRSHom.toShHom L hL).symm
  obtain ⟨P, hP⟩ := exists_pullback_of_fppf_cover B hX hS f hS' q hOiso (pullbackPicardHom e N) (by
    have hcomp : Stacks.PicardFunctor.baseChangeMap B hX hS f
        (Over.homMk (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS) (by simp) :
          (Over.mk (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
            Over.mk (𝟙 (B.obj hS))) ≫ e = pullback.fst (B.inclusion.map f) q := by
      simp [Stacks.PicardFunctor.baseChangeMap, e]
      exact (pullback.lift_fst _ _ _).trans (by simp)
    rw [← hbridge, ← pullbackPicardHom_comp_apply, hcomp]
    exact hN)
  refine ⟨P, ?_⟩
  rw [← hbridge] at hP
  have h1 : baseChangeProj B hX hS f (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS) =
      e ≫ B.inclusion.map f := by
    change pullback.snd (B.inclusion.map f) (𝟙 S) = pullback.fst (B.inclusion.map f) (𝟙 S) ≫ _
    rw [pullback.condition, Category.comp_id]
  rw [h1, pullbackPicardHom_comp_apply] at hP
  have h3 : ∀ y : X.picardGroup, pullbackPicardHom (inv e) (pullbackPicardHom e y) = y := fun y => by
    rw [← pullbackPicardHom_comp_apply, IsIso.inv_hom_id, pullbackPicardHom_id]
    rfl
  calc pullbackPicardHom (B.inclusion.map f) P
      = pullbackPicardHom (inv e) (pullbackPicardHom e (pullbackPicardHom (B.inclusion.map f) P)) :=
        (h3 _).symm
    _ = pullbackPicardHom (inv e) (pullbackPicardHom e N) := by rw [hP]
    _ = N := h3 N

end Descent

section Rigid

variable {X S S' : Scheme.{u}}

/-- **(V), existence.** Two line bundles on `X` that are trivial along a section `s` of `p : X ⟶ S`
(where `𝒪_S ≅ p_*𝒪_X` universally) and that become isomorphic on `X ×_S S'` for an fppf covering
`q : S' ⟶ S` are isomorphic. -/
theorem picardGroup_eq_of_pullback_eq_of_section (p : X ⟶ S) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (q : S' ⟶ S) [Flat q] [LocallyOfFinitePresentation q] [Surjective q]
    (hO : ∀ {T : Scheme.{u}} (g : T ⟶ S), IsIso (pullback.snd p g).toLRSHom.toHom.c)
    (L₁ L₂ : X.picardGroup) (h₁ : pullbackPicardHom s L₁ = 0) (h₂ : pullbackPicardHom s L₂ = 0)
    (hq : pullbackPicardHom (pullback.fst p q) L₁ = pullbackPicardHom (pullback.fst p q) L₂) :
    L₁ = L₂ := by
  have hN : pullbackPicardHom (pullback.fst p q) (L₁ - L₂) = 0 := by
    rw [map_sub, hq, sub_self]
  obtain ⟨M, hM⟩ := exists_pullbackPicard_of_fppf_cover p q hO (L₁ - L₂) hN
  have := picardGroup_eq_zero_of_pullback_of_section p s hs (L₁ - L₂) M hM.symm
    (by rw [map_sub, h₁, h₂, sub_self])
  exact sub_eq_zero.1 this

/-- **(V), uniqueness.** If `𝒪_S ≅ p_*𝒪_X` and `s` is a section of `p`, an isomorphism of two
invertible modules on `X` is determined by its restriction along `s`, and every isomorphism of the
restrictions comes from exactly one isomorphism upstairs (as soon as the modules are isomorphic). -/
theorem existsUnique_iso_of_section (p : X ⟶ S) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    [IsIso p.toLRSHom.toHom.c] (L M : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (e : L ≅ M)
    (a : (Scheme.Modules.pullback s).obj L ≅ (Scheme.Modules.pullback s).obj M) :
    ∃! b : L ≅ M, (Scheme.Modules.pullback s).mapIso b = a :=
  Stacks.Picard.existsUnique_sectionPullback_mapIso p s hs L M e a

/-- **(V), uniqueness of rigidified isomorphisms.** Two isomorphisms of invertible modules with the
same restriction along a section are equal. -/
theorem iso_eq_of_section_eq (p : X ⟶ S) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    [IsIso p.toLRSHom.toHom.c] (L M : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (a b : L ≅ M)
    (h : (Scheme.Modules.pullback s).mapIso a = (Scheme.Modules.pullback s).mapIso b) : a = b :=
  Stacks.Picard.injective_sectionPullback_mapIso p s hs L M a h

end Rigid

section Apply

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} (π : T ⟶ U)
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (J : Over (Spec (CommRingCat.of (Ab')))) [GrpObj J]
  (σ' : Spec (CommRingCat.of (Ab')) ⟶ T) (hσ' : σ' ≫ π = c'.ι)

variable {π} in
/-- The closed immersion `σ' × id : J ⟶ T_{A'} ×_{A'} J`. -/
def rigidMap :
    (restrictGrpObj (Ab') J).left ⟶ prodScheme c' π J (Ab') :=
  pullback.lift
    (pullback.lift ((restrictGrpObj (Ab') J).hom ≫ σ')
      (restrictGrpObj (Ab') J).hom (by
        rw [Category.assoc, hσ']; simp))
    (𝟙 _) (by rw [pullback.lift_snd, Category.id_comp])

/-- The projection `T_{A'} ×_{A'} J ⟶ J`. -/
abbrev projJ : prodScheme c' π J (Ab') ⟶ (restrictGrpObj (Ab') J).left :=
  pullback.snd _ _

theorem rigidMap_projJ : rigidMap c' J σ' hσ' ≫ projJ π c' J = 𝟙 _ :=
  pullback.lift_snd _ _ _

variable [IsProper (relπ c' π (algebraMap (Ab') (Ab')))]
  [Flat (relπ c' π (algebraMap (Ab') (Ab')))]
  [LocallyOfFinitePresentation (relπ c' π (algebraMap (Ab') (Ab')))]
  [GeometricallyIntegral (relπ c' π (algebraMap (Ab') (Ab')))]

/-- `𝒪_J ≅ (projJ)_*𝒪` universally, for the curve `T_{A'}` proper, flat, of finite presentation
with geometrically integral fibres. -/
theorem isIso_c_projJ : IsIso (projJ π c' J).toLRSHom.toHom.c :=
  isIso_c_of_geometricallyIntegral (projJ π c' J)

/-- **(U) for the Poincaré bundle.** A line bundle on `T_{A'} ×_{A'} J` pulled back from `J` and
rigidified along `σ' × id` is trivial. -/
theorem eq_zero_of_pullback_of_rigidified
    (PB : (prodScheme c' π J (Ab')).picardGroup)
    (M : (restrictGrpObj (Ab') J).left.picardGroup)
    (hPB : PB = pullbackPicardHom (projJ π c' J) M)
    (hrig : pullbackPicardHom (rigidMap c' J σ' hσ') PB = 0) : PB = 0 :=
  picardGroup_eq_zero_of_pullback_of_section _ _ (rigidMap_projJ π c' J σ' hσ') PB M hPB hrig

/-- **Uniqueness of the rigidified Poincaré bundle.** Two line bundles on `T_{A'} ×_{A'} J`
rigidified along `σ' × id` that agree after pullback to `X ×_J J'` for some fppf covering
`J' → J` are equal. -/
theorem eq_of_rigidified_of_locally_eq {J' : Scheme.{u}}
    (q : J' ⟶ (restrictGrpObj (Ab') J).left) [Flat q]
    [LocallyOfFinitePresentation q] [Surjective q]
    (PB₁ PB₂ : (prodScheme c' π J (Ab')).picardGroup)
    (h₁ : pullbackPicardHom (rigidMap c' J σ' hσ') PB₁ = 0)
    (h₂ : pullbackPicardHom (rigidMap c' J σ' hσ') PB₂ = 0)
    (hq : pullbackPicardHom (pullback.fst (projJ π c' J) q) PB₁ =
      pullbackPicardHom (pullback.fst (projJ π c' J) q) PB₂) : PB₁ = PB₂ :=
  picardGroup_eq_of_pullback_eq_of_section (projJ π c' J) (rigidMap c' J σ' hσ')
    (rigidMap_projJ π c' J σ' hσ') q (fun g => isIso_c_pullback_snd (projJ π c' J) g) PB₁ PB₂ h₁ h₂ hq

/-- **Uniqueness of the isomorphism.** An isomorphism between two invertible modules on
`T_{A'} ×_{A'} J` is determined by its restriction along `σ' × id`; every isomorphism of the
restrictions is induced by exactly one isomorphism. -/
theorem existsUnique_iso_of_rigid
    (L M : (prodScheme c' π J (Ab')).Modules)
    [Stacks.SheafOfModules.IsInvertible (prodScheme c' π J (Ab')).presheaf
      (prodScheme c' π J (Ab')).ringCatSheaf.2 L]
    [Stacks.SheafOfModules.IsInvertible (prodScheme c' π J (Ab')).presheaf
      (prodScheme c' π J (Ab')).ringCatSheaf.2 M] (e : L ≅ M)
    (a : (Scheme.Modules.pullback (rigidMap c' J σ' hσ')).obj L ≅
      (Scheme.Modules.pullback (rigidMap c' J σ' hσ')).obj M) :
    ∃! b : L ≅ M, (Scheme.Modules.pullback (rigidMap c' J σ' hσ')).mapIso b = a :=
  haveI := isIso_c_projJ π c' J
  existsUnique_iso_of_section (projJ π c' J) _ (rigidMap_projJ π c' J σ' hσ') L M e a

end Apply

end KLOS.Neron.Spec.G.R2.Export

end
