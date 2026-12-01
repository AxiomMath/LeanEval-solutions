module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Family
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroBase
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroUnique
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ChartIso
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafGeneral
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.EtaleLocalLA
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.FiniteFibre
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.AffineChartAlg
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Projective
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoproductSections
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkOfDerivedPushforward
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleBaseChangeAbFinite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.StrictlyHenselianFibreSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.DerivedBaseChangeHorizontalMate
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedStalkFibreBaseChangeMaps
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.IntegralBaseChangeReduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.AbelianCoefficientTransferUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.TraceInjectivity
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedChangeOfCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedPushforwardStalkSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleUnboundedDerivations
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.StrictHenselizationSquareSiteChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.LocalAcyclicity.SmoothMorphismsRegistered
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.LocalAcyclicity.ConstantRestriction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# ULA basic layer I: étale locality and the Kummer pushforward

Independence of the big étale site, local acyclicity along étale maps, `ula_of_etale_cover`, and
`kummerPushforward`.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

section General

variable {U X : Scheme.{u}}

/-- The change of big étale site for strict henselizations is an isomorphism. -/
instance isIso_strictHenselizationSiteChange {X : Scheme.{u}} (B B' : BigEtaleSite.{u})
    (hX : B.Contains X) (hX' : B'.Contains X) (x : GeometricPoint X) :
    IsIso (strictHenselizationSiteChange B B' X hX hX' x) := by
  haveI : IsIso (CommRingCat.ofHom (etaleLocalRingSiteChange B B' X hX hX' x).toRingHom) :=
    (etaleLocalRingSiteChange B B' X hX hX' x).toCommRingCatIso.isIso_hom
  exact inferInstanceAs (IsIso (Spec.map _))

/-- The canonical square of strict henselizations commutes with the change of big étale site. -/
theorem strictHenselizationSquareMap_siteChange {X S : Scheme.{u}} (f : X ⟶ S) (x : GeometricPoint X)
    (B B' : BigEtaleSite.{u}) (hX : B.Contains X) (hS : B.Contains S) (hX' : B'.Contains X)
    (hS' : B'.Contains S) :
    strictHenselizationSquareMap B' hX' hS' f x ≫
        strictHenselizationSiteChange B B' S hS hS' (x.map f) =
      strictHenselizationSiteChange B B' X hX hX' x ≫ strictHenselizationSquareMap B hX hS f x := by
  let σS := etaleLocalRingSiteChange B B' S hS hS' (x.map f)
  let σX := etaleLocalRingSiteChange B B' X hX hX' x
  let z := x.hom (IsLocalRing.closedPoint x.residueField)
  have h2 : ((σX.toRingHom.comp (etaleLocalRingHom B hX hS f x)).comp σS.symm.toRingHom) =
      etaleLocalRingHom B' hX' hS' f x := by
    refine ((existsUnique_etaleLocalRingHom B' hX' hS' f x).unique ?_ ⟨
      etaleLocalRingHom_comp_fromLocalRing B' hX' hS' f x,
      toGeometricField_comp_etaleLocalRingHom B' hX' hS' f x⟩)
    constructor
    · ext r
      have h1 := etaleLocalRingSiteChange_fromLocalRing B B' S hS hS' (x.map f) r
      have h3 := congrArg (fun k => k r)
        (etaleLocalRingHom_comp_fromLocalRing B hX hS f x)
      have h4 := etaleLocalRingSiteChange_fromLocalRing B B' X hX hX' x ((f.stalkMap z).hom r)
      simp only [RingHom.comp_apply] at h3 ⊢
      change σX (etaleLocalRingHom B hX hS f x (σS.symm _)) = _
      rw [← h1, RingEquiv.symm_apply_apply]
      change σX _ = _
      rw [h3]
      exact h4
    · ext a
      simp only [RingHom.comp_apply]
      change structureSheafStalkToGeometricField B' X hX' x
        (σX (etaleLocalRingHom B hX hS f x (σS.symm a))) = _
      have h6 := toGeometricField_etaleLocalRingSiteChange B B' S hS hS' (x.map f) (σS.symm a)
      rw [RingEquiv.apply_symm_apply] at h6
      have h5 := congrArg (fun k => k (σS.symm a))
        (toGeometricField_comp_etaleLocalRingHom B hX hS f x)
      simp only [RingHom.comp_apply] at h5
      rw [toGeometricField_etaleLocalRingSiteChange B B' X hX hX' x, h5, h6]
  have h3 : (etaleLocalRingHom B' hX' hS' f x).comp σS.toRingHom =
      σX.toRingHom.comp (etaleLocalRingHom B hX hS f x) := by
    rw [← h2]; ext a; simp
  simp only [strictHenselizationSquareMap, strictHenselizationSiteChange, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext h3

section
open AlgebraicGeometry.Scheme
variable {X : Scheme.{u}} (B B' : BigEtaleSite.{u}) (hX : B.Contains X) (hX' : B'.Contains X)
  (x : GeometricPoint X) {T T' : Scheme.{u}} (q : T ⟶ strictHenselization B X hX x)
  (q' : T' ⟶ strictHenselization B' X hX' x) (e : T' ⟶ T) [IsIso e]
  [((Sheaf.Γ (smallEtaleTopology T) Ab.{u + 1}).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (Sheaf (smallEtaleTopology T) Ab.{u + 1}) (.up ℤ))]
  [((Sheaf.Γ (smallEtaleTopology T') Ab.{u + 1}).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (Sheaf (smallEtaleTopology T') Ab.{u + 1}) (.up ℤ))]

/-- **The canonical map `K_x ⟶ RΓ(T, K)` of Tag 0GJN is site independent**: formed with the strict
henselization in `B` over `T` or in `B'` over an isomorphic `T'` (compatibly with the isomorphism of
strict henselizations), it is invertible for one site iff for the other. -/
theorem isIso_vanishingCyclesMap_app_iff_siteChange
    (h : q' ≫ strictHenselizationSiteChange B B' X hX hX' x = e ≫ q)
    (K : smallEtaleDerivedCategory X) :
    IsIso ((vanishingCyclesMap B X hX x q).app K) ↔
      IsIso ((vanishingCyclesMap B' X hX' x q').app K) := by
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor (strictHenselization B X hX x)
  have := smallEtaleGlobalSectionsAb_hasRightDerivedFunctor (strictHenselization B' X hX' x)
  let sc := strictHenselizationSiteChange B B' X hX hX' x
  haveI : IsIso sc := isIso_strictHenselizationSiteChange B B' hX hX' x
  have hsc : sc ≫ (𝟙 _ ≫ strictHenselizationToBase B X hX x) =
      𝟙 _ ≫ strictHenselizationToBase B' X hX' x := by
    rw [Category.id_comp, Category.id_comp]
    exact strictHenselizationSiteChange_comp B B' X hX hX' x
  obtain ⟨p, hp, hp'⟩ : ∃ p : T ⟶ strictHenselization B' X hX' x,
      p ≫ sc = q ∧ e ≫ p = q' := by
    refine ⟨q ≫ inv sc, by simp, ?_⟩
    rw [← cancel_mono sc]
    simpa using h.symm
  subst hp hp'
  rw [isIso_vanishingCyclesMap_app_iff, isIso_vanishingCyclesMap_app_iff]
  haveI : IsIso (smallEtaleDerivedGlobalSectionsRestriction sc) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction sc
  haveI : IsIso (smallEtaleDerivedGlobalSectionsRestriction e) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction e
  rw [isIso_smallEtaleDerivedGlobalSectionsRestriction_comp_app_iff p sc]
  have h2 := NatTrans.congr_app (smallEtaleDerivedGlobalSectionsRestriction_comp e p)
    ((smallEtaleDerivedPullbackAb (𝟙 _ ≫ strictHenselizationToBase B' X hX' x)).obj K)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp] at h2
  rw [h2]
  rw [isIso_comp_right_iff]
  let d : (smallEtaleDerivedPullbackAb sc).obj
      ((smallEtaleDerivedPullbackAb (𝟙 _ ≫ strictHenselizationToBase B X hX x)).obj K) ≅
      (smallEtaleDerivedPullbackAb (𝟙 _ ≫ strictHenselizationToBase B' X hX' x)).obj K :=
    (smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso sc (𝟙 _ ≫ strictHenselizationToBase B X hX x))).app K ≪≫
      eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj K) hsc)
  exact NatTrans.isIso_app_iff_of_iso (smallEtaleDerivedGlobalSectionsRestriction p) d

end

/-- **Local acyclicity at a geometric point is independent of the big étale site.** -/
theorem isLocallyAcyclicAt_siteIndependent {X S : Scheme.{u}} (f : X ⟶ S)
    (K : smallEtaleDerivedCategory X) (x : GeometricPoint X) (B B' : BigEtaleSite.{u})
    (hX : B.Contains X) (hS : B.Contains S) (hX' : B'.Contains X) (hS' : B'.Contains S) :
    IsLocallyAcyclicAt B hX hS f K x ↔ IsLocallyAcyclicAt B' hX' hS' f K x := by
  have key : ∀ t' : GeometricPoint (strictHenselization B' S hS' (x.map f)),
      IsIso ((vanishingCyclesFibreMap B hX hS f x
        (t'.map (strictHenselizationSiteChange B B' S hS hS' (x.map f)))).app K) ↔
        IsIso ((vanishingCyclesFibreMap B' hX' hS' f x t').app K) := by
    intro t'
    let scS := strictHenselizationSiteChange B B' S hS hS' (x.map f)
    let scX := strictHenselizationSiteChange B B' X hX hX' x
    have sq := strictHenselizationSquareMap_siteChange f x B B' hX hS hX' hS'
    let e : vanishingCyclesFibre B' hX' hS' f x t' ⟶
        vanishingCyclesFibre B hX hS f x (t'.map scS) :=
      pullback.map _ _ _ _ (𝟙 _) scX scS (by simp [scS]) sq
    haveI : IsIso scS := isIso_strictHenselizationSiteChange ..
    haveI : IsIso scX := isIso_strictHenselizationSiteChange ..
    haveI : IsIso e := by
      exact pullback.map_isIso _ _ _ _ _ _ _ _ _
    refine (isIso_vanishingCyclesMap_app_iff_siteChange B B' hX hX' x
      (vanishingCyclesFibreToStrictHenselization B hX hS f x (t'.map scS))
      (vanishingCyclesFibreToStrictHenselization B' hX' hS' f x t') e ?_ K)
    dsimp [e, vanishingCyclesFibreToStrictHenselization, pullback.map]
    exact (pullback.lift_snd _ _ _).symm
  constructor
  · intro h t'
    exact (key t').1 (h _)
  · intro h t
    let t' : GeometricPoint (strictHenselization B' S hS' (x.map f)) :=
      t.map (inv (strictHenselizationSiteChange B B' S hS hS' (x.map f)))
    have ht : t'.map (strictHenselizationSiteChange B B' S hS hS' (x.map f)) = t := by
      cases t
      simp [t', GeometricPoint.map]
    rw [← ht]
    exact (key t').2 (h t')

/-- **Étale locality of local acyclicity at a point** (the strict henselization of `W` at `w` is that of
`X` at `φ w`, hence so are the varieties of vanishing cycles `F_{w,t} ≅ F_{φ w,t}`): if `φ : W ⟶ X` is étale
and `φ ≫ f` is locally acyclic at `w` relative to `φ⁻¹K ≅ K'`, then `f` is locally acyclic at `φ w`
relative to `K`. -/
theorem isLocallyAcyclicAt_of_etale {W X S : Scheme.{u}} (B : BigEtaleSite.{u}) (hW : B.Contains W)
    (hX : B.Contains X) (hS : B.Contains S) (φ : W ⟶ X) [Etale φ] (f : X ⟶ S) (f' : W ⟶ S)
    (hf : φ ≫ f = f') (K : smallEtaleDerivedCategory X) (K' : smallEtaleDerivedCategory W)
    (e : (smallEtaleDerivedPullbackAb φ).obj K ≅ K') (w : GeometricPoint W)
    (h : IsLocallyAcyclicAt B hW hS f' K' w) : IsLocallyAcyclicAt B hX hS f K (w.map φ) := by
  subst hf
  refine isLocallyAcyclicAt_of_etale_pullback B hW hX hS φ f K w fun t => ?_
  exact (NatTrans.isIso_app_iff_of_iso (vanishingCyclesFibreMap B hW hS (φ ≫ f) w t) e.symm).1 (h t)

/-- Converse of `isLocallyAcyclicAt_of_etale`: if `f` is locally acyclic at `φ w` relative to `K`, then
`φ ≫ f` is locally acyclic at `w` relative to any `K'` isomorphic to `φ⁻¹K`. -/
theorem isLocallyAcyclicAt_comp_etale' {W X S : Scheme.{u}} (B : BigEtaleSite.{u}) (hW : B.Contains W)
    (hX : B.Contains X) (hS : B.Contains S) (φ : W ⟶ X) [Etale φ] (f : X ⟶ S) (f' : W ⟶ S)
    (hf : φ ≫ f = f') (K : smallEtaleDerivedCategory X) (K' : smallEtaleDerivedCategory W)
    (e : (smallEtaleDerivedPullbackAb φ).obj K ≅ K') (w : GeometricPoint W)
    (h : IsLocallyAcyclicAt B hX hS f K (w.map φ)) : IsLocallyAcyclicAt B hW hS f' K' w := by
  subst hf
  intro t
  exact (NatTrans.isIso_app_iff_of_iso (vanishingCyclesFibreMap B hW hS (φ ≫ f) w t) e).1
    (isLocallyAcyclicAt_comp_etale B hW hX hS φ f K w h t)

/-- **Geometric points lift along étale morphisms**: a geometric point of `X` whose image point lies in the
range of an étale `φ : W ⟶ X` is the image of a geometric point of `W` (over an algebraically closed field
an étale scheme with a point is a nonempty disjoint union of copies of the field). -/
theorem exists_geometricPoint_map_etale {W X : Scheme.{u}} (φ : W ⟶ X) [Etale φ] (x : GeometricPoint X)
    (hx : ∃ p, φ.base p = x.hom.base (IsLocalRing.closedPoint x.residueField)) :
    ∃ w : GeometricPoint W, w.map φ = x := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (Ω := x.residueField) φ x.hom p (hp.trans (congrArg x.hom.base (Subsingleton.elim _ _)))
  exact ⟨⟨x.residueField, l⟩, by cases x; simp [GeometricPoint.map, hl]⟩

/-- **Étale locality of ULA** (Deligne, Th. finitude 2.12–2.13): if `W_i → X` is a jointly surjective family of
étale morphisms and each `W_i → X → S` is universally locally acyclic relative to the pullback of `K`, so
is `f`. -/
theorem ula_of_etale_cover {S : Scheme.{u}} (f : X ⟶ S) (K : smallEtaleDerivedCategory X)
    {ι : Type u} (W : ι → Scheme.{u}) (φ : ∀ i, W i ⟶ X) [∀ i, Etale (φ i)]
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (φ i).base)
    (h : ∀ i, IsUniversallyLocallyAcyclicRelative (φ i ≫ f)
      ((smallEtaleDerivedPullbackAb (φ i)).obj K)) :
    IsUniversallyLocallyAcyclicRelative f K := by
  intro S' g B hX' hS' x'
  -- the point of the base change lies over a point of some `W i`
  set p := x'.hom.base (IsLocalRing.closedPoint x'.residueField)
  obtain ⟨i, hi⟩ := hcov (pullback.fst f g |>.base p)
  let φ' : pullback (φ i ≫ f) g ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _ ≫ φ i) (pullback.snd _ _) (by simp [pullback.condition])
  have hφ'fst : φ' ≫ pullback.fst f g = pullback.fst _ _ ≫ φ i := pullback.lift_fst _ _ _
  have hφ'snd : φ' ≫ pullback.snd f g = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hpb : IsPullback (pullback.fst (φ i ≫ f) g) φ' (φ i) (pullback.fst f g) :=
    IsPullback.of_bot (by rw [hφ'snd]; exact IsPullback.of_hasPullback (φ i ≫ f) g)
      hφ'fst.symm (IsPullback.of_hasPullback f g)
  haveI : Etale φ' := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨q, hq⟩ : ∃ q, φ'.base q = p := by
    obtain ⟨w, hw⟩ := hi
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ i) (g := pullback.fst f g) w p hw
      
    refine ⟨hpb.isoPullback.inv.base z, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]
    exact hz
  obtain ⟨w', hw'⟩ := exists_geometricPoint_map_etale φ' x' ⟨q, hq⟩
  -- a site containing everything
  have : Small.{u} ({pullback f g, S', pullback (φ i ≫ f) g} : Set Scheme.{u}) := inferInstance
  let B' := BigEtaleSite.ofSet ({pullback f g, S', pullback (φ i ≫ f) g} : Set Scheme.{u})
  have hX'' : B'.Contains (pullback f g) := BigEtaleSite.contains_ofSet _ (by simp)
  have hS'' : B'.Contains S' := BigEtaleSite.contains_ofSet _ (by simp)
  have hW'' : B'.Contains (pullback (φ i ≫ f) g) := BigEtaleSite.contains_ofSet _ (by simp)
  rw [isLocallyAcyclicAt_siteIndependent _ _ x' B B' hX' hS' hX'' hS'']
  have hW := h i S' g B' hW'' hS'' w'
  rw [← hw']
  refine isLocallyAcyclicAt_of_etale B' hW'' hX'' hS'' φ' (pullback.snd f g)
    (pullback.snd (φ i ≫ f) g) hφ'snd _ _ ?_ w' hW
  exact ((smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso φ' (pullback.fst f g))).app K ≪≫
    eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj K) hφ'fst) ≪≫
    ((smallEtaleDerivedPullbackAbCompIsoQhLift
      (smallEtalePullbackAbCompIso (pullback.fst (φ i ≫ f) g) (φ i))).app K).symm)

end General

section Kummer

/-- The rank-2 sheaf `cover_* Λ = Λ ⊕ L` on `Spec A`, where `cover` is the Kummer double cover `Y² = G`
(`ChowlaDraft.QuadraticCover`) and `Λ = ℤ/ℓ`. For `ℓ` odd the Kummer sheaf `L` is its `(−1)`-eigensheaf
(for the involution `Y ↦ -Y`). -/
def kummerPushforward {A : Type u} [CommRing A] (G : A) (ℓ : ℕ) :
    smallEtaleDerivedCategory (Spec (CommRingCat.of A)) :=
  (smallEtaleDerivedPushforwardAb (QuadraticCover.coverHom G)).obj
    (smallEtaleConstantZModComplex _ ℓ)

end Kummer

end ChowlaDraft.Pencil
