module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.DerivedStalkSectionsPullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.StrictHenselizationBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsAlongIsomorphism

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Étale locality of local acyclicity at a geometric point

If `φ : W ⟶ X` is étale, the induced morphism of strict henselizations
`sH(W,w) ⟶ sH(X, φ w)` is an isomorphism (`isIso_strictHenselizationSquareMap_of_etale`),
hence the varieties of vanishing cycles `F_{w,t}` and `F_{φ w,t}` agree and local acyclicity at `w`
of `φ ≫ f` relative to `φ⁻¹K` is equivalent to local acyclicity of `f` at `φ w` relative to `K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

variable (B : BigEtaleSite.{u}) {W X S : Scheme.{u}}

theorem base_closed {Z : Scheme.{u}} (hZ : B.Contains Z) (z : GeometricPoint Z) :
    (geometricPointToStrictHenselization B Z hZ z) (IsLocalRing.closedPoint z.residueField) =
      IsLocalRing.closedPoint ↑(etaleLocalRing B Z hZ z) := by
  rw [show IsLocalRing.closedPoint z.residueField = (default : z.source) from
    Subsingleton.elim _ _]
  exact geometricPointToStrictHenselization_base_default B Z hZ z

/-- An endomorphism of the strict henselization over the base fixing the canonical geometric point
is the identity. -/
theorem strictHenselization_endo_eq_id' {Z : Scheme.{u}} (hZ : B.Contains Z)
    (z : GeometricPoint Z) (m : strictHenselization B Z hZ z ⟶ strictHenselization B Z hZ z)
    (h1 : m ≫ strictHenselizationToBase B Z hZ z = strictHenselizationToBase B Z hZ z)
    (h2 : geometricPointToStrictHenselization B Z hZ z ≫ m =
      geometricPointToStrictHenselization B Z hZ z) : m = 𝟙 _ := by
  have e : z.map (𝟙 Z) = z := by simp [GeometricPoint.map]
  obtain ⟨m0, -, huniq⟩ := existsUnique_strictHenselizationSquareMap B hZ hZ (𝟙 Z) z
  have hA : m ≫ eqToHom (congrArg (strictHenselization B Z hZ) e.symm) = 𝟙 _ ≫
      eqToHom (congrArg (strictHenselization B Z hZ) e.symm) := by
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq _ ⟨?_, ?_⟩).symm
    · rw [Category.assoc, SmoothBaseChange.eqToHom_strictHenselizationToBase e.symm, h1]; simp
    · rw [← Category.assoc, h2, SmoothBaseChange.geometricPointToStrictHenselization_eqToHom e.symm]
      simp
    · rw [Category.id_comp, SmoothBaseChange.eqToHom_strictHenselizationToBase e.symm]; simp
    · rw [← Category.assoc, Category.comp_id,
        SmoothBaseChange.geometricPointToStrictHenselization_eqToHom e.symm]
      simp
  exact (cancel_mono _).1 hA

/-- **Étale morphisms induce isomorphisms of strict henselizations**: for `φ : W ⟶ X` étale and `w` a
geometric point of `W`, `sH(W,w) ⟶ sH(X, φ w)` is an isomorphism (the étale local rings agree). -/
theorem isIso_strictHenselizationSquareMap_of_etale (hW : B.Contains W) (hX : B.Contains X)
    (φ : W ⟶ X) [Etale φ] (w : GeometricPoint W) :
    IsIso (strictHenselizationSquareMap B hW hX φ w) := by
  set s := w.map φ with hs
  set Y := strictHenselization B X hX s with hYdef
  have hY : B.Contains Y := contains_strictHenselization B X hX s
  set q := geometricPointToStrictHenselization B X hX s with hq
  set ψ := strictHenselizationSquareMap B hW hX φ w with hψ
  have hqb : q ≫ strictHenselizationToBase B X hX s = s.hom :=
    geometricPointToStrictHenselization_comp B X hX s
  obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := exists_lift_of_strictlyHenselian_of_weaklyEtale φ
    (strictHenselizationToBase B X hX s) q
    (base_closed B hX s) w.hom hqb.symm
  let q' : GeometricPoint Y := ⟨s.residueField, q⟩
  have e : q'.map r = w := by
    show (GeometricPoint.mk w.residueField (q ≫ r)) = w
    rw [hr2]
  have hθ : IsIso (strictHenselizationToBase B Y hY q') := by
    refine isIso_strictHenselizationToBase_of_strictlyHenselian B _ hY q' ?_
    show q (default : s.source) = _
    exact geometricPointToStrictHenselization_base_default B X hX s
  set θ := strictHenselizationToBase B Y hY q' with hθdef
  set G := inv θ ≫ strictHenselizationSquareMap B hY hW r q' ≫
    eqToHom (congrArg (strictHenselization B W hW) e) with hG
  have hGW : G ≫ strictHenselizationToBase B W hW w = r := by
    rw [hG, Category.assoc, Category.assoc, SmoothBaseChange.eqToHom_strictHenselizationToBase e,
      strictHenselizationSquareMap_comp, IsIso.inv_hom_id_assoc]
  have hqθ : q ≫ inv θ = geometricPointToStrictHenselization B Y hY q' := by
    rw [IsIso.comp_inv_eq]
    exact (geometricPointToStrictHenselization_comp B Y hY q').symm
  have hqG : q ≫ G = geometricPointToStrictHenselization B W hW w := by
    rw [hG, ← Category.assoc, ← Category.assoc, hqθ,
      geometricPointToStrictHenselization_strictHenselizationSquareMap,
      SmoothBaseChange.geometricPointToStrictHenselization_eqToHom e]
    simp
  have hψb := strictHenselizationSquareMap_comp B hW hX φ w
  have hψp := geometricPointToStrictHenselization_strictHenselizationSquareMap B hW hX φ w
  refine ⟨G, ?_, ?_⟩
  · -- ψ ≫ G = 𝟙
    have hrψ : ψ ≫ r = strictHenselizationToBase B W hW w := by
      obtain ⟨_, -, hu⟩ := exists_lift_of_strictlyHenselian_of_weaklyEtale φ
        (ψ ≫ strictHenselizationToBase B X hX s) (geometricPointToStrictHenselization B W hW w)
        (base_closed B hW w) w.hom
        (by rw [← Category.assoc, hψp, hqb]; rfl)
      exact (hu _ ⟨by rw [Category.assoc, hr1], by rw [← Category.assoc, hψp, hr2]⟩).trans
        (hu _ ⟨hψb.symm,
          geometricPointToStrictHenselization_comp B W hW w⟩).symm
    refine strictHenselization_endo_eq_id' B hW w _ ?_ ?_
    · rw [Category.assoc, hGW, hrψ]
    · rw [← Category.assoc, hψp, hqG]
  · refine strictHenselization_endo_eq_id' B hX s _ ?_ ?_
    · rw [Category.assoc, hψb, ← Category.assoc, hGW, hr1]
    · rw [← Category.assoc, hqG, hψp]

theorem geometricPoint_map_comp (w : GeometricPoint W) (φ : W ⟶ X) (f : X ⟶ S) :
    w.map (φ ≫ f) = (w.map φ).map f :=
  congrArg (fun hh : w.source ⟶ S => (⟨w.residueField, hh⟩ : GeometricPoint S))
    (Category.assoc w.hom φ f).symm

theorem strictHenselizationSquareMap_comp_eqToHom (hW : B.Contains W) (hX : B.Contains X)
    (hS : B.Contains S) (φ : W ⟶ X) (f : X ⟶ S) (w : GeometricPoint W) :
    strictHenselizationSquareMap B hW hS (φ ≫ f) w ≫
        eqToHom (congrArg (strictHenselization B S hS) (geometricPoint_map_comp w φ f)) =
      strictHenselizationSquareMap B hW hX φ w ≫
        strictHenselizationSquareMap B hX hS f (w.map φ) := by
  have e := geometricPoint_map_comp w φ f
  have hm : strictHenselizationSquareMap B hW hS (φ ≫ f) w =
      (strictHenselizationSquareMap B hW hX φ w ≫
        strictHenselizationSquareMap B hX hS f (w.map φ)) ≫
        eqToHom (congrArg (strictHenselization B S hS) e.symm) := by
    refine (existsUnique_strictHenselizationSquareMap B hW hS (φ ≫ f) w).unique
      ⟨strictHenselizationSquareMap_comp B hW hS (φ ≫ f) w,
        geometricPointToStrictHenselization_strictHenselizationSquareMap B hW hS (φ ≫ f) w⟩
      ⟨?_, ?_⟩
    · rw [Category.assoc, SmoothBaseChange.eqToHom_strictHenselizationToBase e.symm,
        Category.assoc, strictHenselizationSquareMap_comp B hX hS f (w.map φ),
        ← Category.assoc, strictHenselizationSquareMap_comp B hW hX φ w, Category.assoc]
    · rw [← Category.assoc, ← Category.assoc,
        geometricPointToStrictHenselization_strictHenselizationSquareMap B hW hX φ w,
        geometricPointToStrictHenselization_strictHenselizationSquareMap B hX hS f (w.map φ)]
      exact (SmoothBaseChange.geometricPointToStrictHenselization_eqToHom (B := B) (hS := hS)
        e.symm).trans (by simp)
  rw [hm]
  simp

theorem isIso_of_fac_middle {C : Type*} [Category C] {A B D E : C} (a : A ⟶ B) (w : B ⟶ D)
    (m : D ⟶ E) (r : A ⟶ E) (key : a ≫ w ≫ m = r) [IsIso a] [IsIso m] [IsIso r] : IsIso w := by
  have : w = inv a ≫ r ≫ inv m := by simp [← key]
  rw [this]; infer_instance

/-- The vanishing-cycles comparison maps for `φ ≫ f` at `w` and for `f` at `w.map φ` are simultaneously
isomorphisms (for compatible geometric points `t`, `t'` of the strict henselization of the base). -/
theorem isIso_vanishingCyclesFibreMap_iff_of_etale (hW : B.Contains W) (hX : B.Contains X)
    (hS : B.Contains S) (φ : W ⟶ X) [Etale φ] (f : X ⟶ S) (K : smallEtaleDerivedCategory X)
    (w : GeometricPoint W) (t : GeometricPoint (strictHenselization B S hS ((w.map φ).map f)))
    (t' : GeometricPoint (strictHenselization B S hS (w.map (φ ≫ f))))
    (ht : t' = ⟨t.residueField, t.hom ≫ eqToHom (congrArg (strictHenselization B S hS)
      (geometricPoint_map_comp w φ f).symm)⟩) :
    IsIso ((vanishingCyclesFibreMap B hW hS (φ ≫ f) w t').app
        ((smallEtaleDerivedPullbackAb φ).obj K)) ↔
      IsIso ((vanishingCyclesFibreMap B hX hS f (w.map φ) t).app K) := by
  have e := geometricPoint_map_comp w φ f
  subst ht
  set t' : GeometricPoint (strictHenselization B S hS (w.map (φ ≫ f))) :=
    ⟨t.residueField, t.hom ≫ eqToHom (congrArg (strictHenselization B S hS) e.symm)⟩ with ht'
  haveI := isIso_strictHenselizationSquareMap_of_etale B hW hX φ w
  set ψ := strictHenselizationSquareMap B hW hX φ w with hψ
  set g := strictHenselizationSquareMap B hX hS f (w.map φ) with hg
  have hsq := strictHenselizationSquareMap_comp_eqToHom B hW hX hS φ f w
  have hcond : (pullback.fst t'.hom (strictHenselizationSquareMap B hW hS (φ ≫ f) w)) ≫ t.hom =
      (pullback.snd t'.hom (strictHenselizationSquareMap B hW hS (φ ≫ f) w) ≫ ψ) ≫ g := by
    have ht : t.hom = t'.hom ≫ eqToHom (congrArg (strictHenselization B S hS) e) := by
      simp [t']
    rw [ht, ← Category.assoc, pullback.condition, Category.assoc, hsq, Category.assoc]
  let ι : pullback t'.hom (strictHenselizationSquareMap B hW hS (φ ≫ f) w) ⟶ pullback t.hom g :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ψ) hcond
  have hsq' : strictHenselizationSquareMap B hW hS (φ ≫ f) w =
      ψ ≫ g ≫ eqToHom (congrArg (strictHenselization B S hS) e.symm) := by
    rw [← Category.assoc, ← hsq]; simp
  have hcond' : (pullback.fst t.hom g) ≫ t'.hom =
      (pullback.snd t.hom g ≫ inv ψ) ≫ strictHenselizationSquareMap B hW hS (φ ≫ f) w := by
    rw [hsq']
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    show pullback.fst t.hom g ≫ t.hom ≫ _ = _
    rw [← Category.assoc, pullback.condition, Category.assoc]
  let ι' : pullback t.hom g ⟶ pullback t'.hom (strictHenselizationSquareMap B hW hS (φ ≫ f) w) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ inv ψ) hcond'
  have ιfst : ι ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have ιsnd : ι ≫ pullback.snd _ _ = pullback.snd _ _ ≫ ψ := pullback.lift_snd _ _ _
  have ι'fst : ι' ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have ι'snd : ι' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ inv ψ := pullback.lift_snd _ _ _
  haveI : IsIso ι := ⟨ι', pullback.hom_ext (by rw [Category.assoc, ι'fst, ιfst, Category.id_comp])
      (by rw [Category.assoc, ι'snd, ← Category.assoc, ιsnd, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]),
    pullback.hom_ext (by rw [Category.assoc, ιfst, ι'fst, Category.id_comp])
      (by rw [Category.assoc, ιsnd, ← Category.assoc, ι'snd, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp])⟩
  have hι : vanishingCyclesFibreToStrictHenselization B hW hS (φ ≫ f) w t' ≫ ψ =
      ι ≫ vanishingCyclesFibreToStrictHenselization B hX hS f (w.map φ) t := ιsnd.symm
  have key := NatTrans.congr_app (vanishingCyclesMap_pullback B hX hW φ w _ _ ι hι) K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp] at key
  have hE := Stacks.EtaleCohomology.isIso_smallEtaleDerivedGlobalSectionsRestriction ι
  show IsIso ((vanishingCyclesMap B W hW w
      (vanishingCyclesFibreToStrictHenselization B hW hS (φ ≫ f) w t')).app
        ((smallEtaleDerivedPullbackAb φ).obj K)) ↔ IsIso ((vanishingCyclesMap B X hX (w.map φ)
      (vanishingCyclesFibreToStrictHenselization B hX hS f (w.map φ) t)).app K)
  constructor
  · intro hD'
    refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_ key.symm
    · exact @IsIso.comp_isIso _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso _ _) (Functor.map_isIso _ _)
    · exact @IsIso.comp_isIso _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso _ _)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hD' (Functor.map_isIso _ _))
  · intro hX'
    exact @isIso_of_fac_middle _ _ _ _ _ _ _ _ _ _ key (NatIso.isIso_app_of_isIso _ _)
      (Functor.map_isIso _ _) (@IsIso.comp_isIso _ _ _ _ _ _ _ hX'
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso _ _) (Functor.map_isIso _ _)))

/-- **Étale locality of local acyclicity at a point.** -/
theorem isLocallyAcyclicAt_of_etale_pullback (hW : B.Contains W) (hX : B.Contains X) (hS : B.Contains S)
    (φ : W ⟶ X) [Etale φ] (f : X ⟶ S) (K : smallEtaleDerivedCategory X)
    (w : GeometricPoint W)
    (h : IsLocallyAcyclicAt B hW hS (φ ≫ f) ((smallEtaleDerivedPullbackAb φ).obj K) w) :
    IsLocallyAcyclicAt B hX hS f K (w.map φ) := by
  intro t
  have e := geometricPoint_map_comp w φ f
  let t' : GeometricPoint (strictHenselization B S hS (w.map (φ ≫ f))) :=
    ⟨t.residueField, t.hom ≫ eqToHom (congrArg (strictHenselization B S hS) e.symm)⟩
  exact (isIso_vanishingCyclesFibreMap_iff_of_etale B hW hX hS φ f K w t t' rfl).1 (h t')

/-- Converse of `isLocallyAcyclicAt_of_etale_pullback`. -/
theorem isLocallyAcyclicAt_comp_etale (hW : B.Contains W) (hX : B.Contains X) (hS : B.Contains S)
    (φ : W ⟶ X) [Etale φ] (f : X ⟶ S) (K : smallEtaleDerivedCategory X)
    (w : GeometricPoint W) (h : IsLocallyAcyclicAt B hX hS f K (w.map φ)) :
    IsLocallyAcyclicAt B hW hS (φ ≫ f) ((smallEtaleDerivedPullbackAb φ).obj K) w := by
  intro t'
  have e := geometricPoint_map_comp w φ f
  let t : GeometricPoint (strictHenselization B S hS ((w.map φ).map f)) :=
    ⟨t'.residueField, t'.hom ≫ eqToHom (congrArg (strictHenselization B S hS) e)⟩
  have ht : t' = ⟨t.residueField, t.hom ≫ eqToHom (congrArg (strictHenselization B S hS) e.symm)⟩ := by
    cases t'
    simp [t]
  exact (isIso_vanishingCyclesFibreMap_iff_of_etale B hW hX hS φ f K w t t' ht).2 (h t)

end ChowlaDraft.Pencil

end
