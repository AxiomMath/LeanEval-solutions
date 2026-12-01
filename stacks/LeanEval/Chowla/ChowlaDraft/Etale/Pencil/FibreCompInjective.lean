module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StalkComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointFiber
public import StacksFrontier.AlgebraicGeometry.Size.FiniteType
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StalkSectionsStrictHenselization
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleEssentiallySmall
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FinitePushforwardStalkUnconditional

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalk of a finite direct image: universe-polymorphic version

Adapted (credit: AxiomMath/Weil, `Weil.AlgebraicGeometry.ComplexPoints.ComparisonFinite`) from the
universe-`0` statement to `Scheme.{u}`: for `f` finite and `Ω` algebraically closed, the stalk of
`f_* G` at a geometric point is the product of the stalks of `G` at the lifts
(Stacks 03QP).
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/-! Copied (LEAD) from AxiomMath/Weil @ 27cdb20, `Weil/AlgebraicGeometry/ComplexPoints/ComparisonPushforward.lean`
(Apache 2.0, AxiomMath Weil authors), into a private namespace: importing that Weil module together with
`StacksFrontier...BoundedSmallEtaleSiteComparison` causes a declaration clash. -/
namespace ChowlaDraft.PointAux

open CategoryTheory.GrothendieckTopology

universe w v u' v' u'' v'' w'

variable {C : Type w'} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]
  {Φ : Point.{w} J} {Ψ : Point.{w} K} (l : Φ.fiber ⟶ F ⋙ Ψ.fiber)
  {A : Type u''} [Category.{v''} A] [HasColimitsOfSize.{w, w} A]

/-- The stalk at `Φ` of the direct image of `L` maps to the stalk of `L` at `Ψ` (germ at `(U, t)` ↦ germ at
`(F U, l t)`). -/
noncomputable def pushforwardFiberMap (L : Sheaf K A) :
    Φ.sheafFiber.obj ((F.sheafPushforwardContinuous A J K).obj L) ⟶ Ψ.sheafFiber.obj L :=
  Φ.presheafFiberDesc (fun U t => Ψ.toPresheafFiber (F.obj U) (l.app U t) L.obj)
    (fun U V i t => by
      rw [NatTrans.naturality_apply l i t]
      exact Ψ.toPresheafFiber_w (F.map i) _ L.obj)

@[reassoc (attr := simp)]
theorem toPresheafFiber_pushforwardFiberMap (L : Sheaf K A) (U : C) (t : Φ.fiber.obj U) :
    Φ.toPresheafFiber U t ((F.sheafPushforwardContinuous A J K).obj L).obj ≫
        pushforwardFiberMap F l L = Ψ.toPresheafFiber (F.obj U) (l.app U t) L.obj :=
  Φ.toPresheafFiber_presheafFiberDesc _ _ U t

section BoundedStalk

open CategoryTheory.GrothendieckTopology AlgebraicGeometry

/-! Copied from AxiomMath/Weil @ 27cdb20 (Apache 2.0),
`Weil/AlgebraicGeometry/Sites/Bridges/StalkColimits.lean` and
`Weil/AlgebraicGeometry/ComplexPoints/ComparisonPushforward.lean`, with the detour through
`EtaleNeighborhood` replaced by a direct argument on elements of the fibre functor. -/

variable (B : BigEtaleSite.{u}) {S : Scheme.{u}} (hS : B.Contains S) (s : GeometricPoint S)
  {A : Type*} [Category A] [HasColimitsOfSize.{u, u} A]

/-- An element of the fibre functor of the point `geometricPointSitePoint B S hS s` of the
bounded small étale site, as an element of the fibre functor of Mathlib's point
`Scheme.pointSmallEtale s.hom`. -/
def toPointSmallEtaleFiberElements :
    (geometricPointSitePoint B S hS s).fiber.Elements ⥤
      (Scheme.pointSmallEtale s.hom).fiber.Elements where
  obj x := Functor.elementsMk _ ((SmallEtale.toEtaleSite B S hS).obj x.1)
    ((toEtaleSiteFiberIso B S hS s).inv.app x.1 x.2)
  map {x y} f := ⟨(SmallEtale.toEtaleSite B S hS).map f.1, by
    have h := NatTrans.naturality_apply (toEtaleSiteFiberIso B S hS s).inv f.1 x.2
    exact h.symm.trans (congrArg _ f.2)⟩

instance : (toPointSmallEtaleFiberElements B hS s).Faithful where
  map_injective {x y} f g h := by
    apply Functor.Elements.Hom.ext
    exact (SmallEtale.toEtaleSite B S hS).map_injective (congrArg Functor.Elements.Hom.hom h)

instance : (toPointSmallEtaleFiberElements B hS s).Full where
  map_surjective {x y} φ := by
    refine ⟨⟨(SmallEtale.toEtaleSite B S hS).preimage φ.1, ?_⟩, ?_⟩
    · apply (ConcreteCategory.bijective_of_isIso
        ((toEtaleSiteFiberIso B S hS s).inv.app y.1)).injective
      have h := NatTrans.naturality_apply (toEtaleSiteFiberIso B S hS s).inv
        ((SmallEtale.toEtaleSite B S hS).preimage φ.1) x.2
      refine h.trans ?_
      rw [Functor.comp_map]
      have hφ : (SmallEtale.toEtaleSite B S hS).map
          ((SmallEtale.toEtaleSite B S hS).preimage φ.1) = φ.1 :=
        (SmallEtale.toEtaleSite B S hS).map_preimage φ.1
      rw [hφ]
      exact φ.2
    · apply Functor.Elements.Hom.ext
      exact (SmallEtale.toEtaleSite B S hS).map_preimage φ.1

theorem exists_toPointSmallEtaleFiberElements_hom
    (U : (Scheme.pointSmallEtale s.hom).fiber.Elements) :
    ∃ x, Nonempty ((toPointSmallEtaleFiberElements B hS s).obj x ⟶ U) := by
  let p : s.source ⟶ U.1.left := U.2.left
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := p.base (default : s.source)) (U := ⊤) (by simp)
  have hrange : Set.range p.base ⊆ Set.range j.base := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a default]
    exact hj
  have hfac : IsOpenImmersion.lift j p hrange ≫ j = p :=
    IsOpenImmersion.lift_fac j p hrange
  have hjf : Etale (j ≫ U.1.hom) := inferInstance
  have hR : B.Contains (Spec R) :=
    (Scheme.size_le_of_locallyOfFiniteType (j ≫ U.1.hom)).trans_lt hS
  let V : SmallEtale B S hS :=
    ⟨Over.mk (ObjectProperty.homMk (j ≫ U.1.hom) : B.obj (Spec R) hR ⟶ B.obj S hS), hjf⟩
  have hyS : IsOpenImmersion.lift j p hrange ≫ (j ≫ U.1.hom) = s.hom := by
    rw [← Category.assoc, hfac]
    exact Over.w U.2
  refine ⟨Functor.elementsMk _ V ⟨IsOpenImmersion.lift j p hrange, hyS⟩, ⟨⟨MorphismProperty.Over.homMk j rfl (by trivial),
    Over.OverMorphism.ext hfac⟩⟩⟩

instance initial_toPointSmallEtaleFiberElements :
    (toPointSmallEtaleFiberElements B hS s).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _
    (exists_toPointSmallEtaleFiberElements_hom B hS s)

/-- The stalk of [Stacks, Tag 040R] of the restriction of a presheaf on `S.Etale` to the
bounded site maps to its stalk at Mathlib's point `pointSmallEtale s`. -/
noncomputable def etaleStalkToPresheafFiber (P : S.Etaleᵒᵖ ⥤ A) :
    etaleStalk B S hS s ((SmallEtale.toEtaleSite B S hS).op ⋙ P) ⟶
      (Scheme.pointSmallEtale s.hom).presheafFiber.obj P :=
  colimit.pre ((CategoryOfElements.π (Scheme.pointSmallEtale s.hom).fiber).op ⋙ P)
    (toPointSmallEtaleFiberElements B hS s).op

instance (P : S.Etaleᵒᵖ ⥤ A) : IsIso (ChowlaDraft.PointAux.etaleStalkToPresheafFiber B hS s P) := by
  have : (toPointSmallEtaleFiberElements B hS s).op.Final := inferInstance
  exact Functor.Final.colimit_pre_isIso _

@[reassoc (attr := simp)]
theorem ι_etaleStalkToPresheafFiber (P : S.Etaleᵒᵖ ⥤ A)
    (V : (geometricPointFiber B S hS s).Elements) :
    colimit.ι ((CategoryOfElements.π (geometricPointFiber B S hS s)).op ⋙
        (SmallEtale.toEtaleSite B S hS).op ⋙ P) (op V) ≫ ChowlaDraft.PointAux.etaleStalkToPresheafFiber B hS s P =
      (Scheme.pointSmallEtale s.hom).toPresheafFiber ((SmallEtale.toEtaleSite B S hS).obj V.1)
        ((toEtaleSiteFiberIso B S hS s).inv.app V.1 V.2) P :=
  colimit.ι_pre ((CategoryOfElements.π (Scheme.pointSmallEtale s.hom).fiber).op ⋙ P)
    (toPointSmallEtaleFiberElements B hS s).op (op V)

end BoundedStalk

end ChowlaDraft.PointAux

namespace ChowlaDraft.Pencil

open Stacks.EtaleCohomology

local notation "𝔅" => Stacks.EtaleCohomology.smallEtaleBaseChange


variable {X X' : Scheme.{u}} (f : X' ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A lift `t` of a geometric point `s = s' ≫ f` to an étale `X`-scheme `U` gives the lift
`(t, s')` of `s'` to the base change `U ×_X X'`. -/
noncomputable def etaleBaseChangeFiberMap (s' : Spec (.of Ω) ⟶ X') (s : Spec (.of Ω) ⟶ X)
    (h : s' ≫ f = s) : (pointSmallEtale s).fiber ⟶ 𝔅 f ⋙ (pointSmallEtale s').fiber where
  app U := TypeCat.ofHom fun t => Over.homMk (pullback.lift t.left s' ((Over.w t).trans h.symm))
    (pullback.lift_snd _ _ _)
  naturality U V g := by
    ext t
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · change pullback.lift (t.left ≫ g.left) s' _ ≫ _ = (pullback.lift t.left s' _ ≫
        pullback.lift (pullback.fst U.hom f ≫ g.left) (pullback.snd U.hom f) _) ≫ _
      erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · change pullback.lift (t.left ≫ g.left) s' _ ≫ _ = (pullback.lift t.left s' _ ≫
        pullback.lift (pullback.fst U.hom f ≫ g.left) (pullback.snd U.hom f) _) ≫ _
      erw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]

section BoundedBaseChange

variable (B : BigEtaleSite.{u}) (hX : B.Contains X) (hX' : B.Contains X')

/-- The morphism `f` in the big étale site. -/
abbrev boundedHom : B.obj X' hX' ⟶ B.obj X hX := ObjectProperty.homMk f

/-- Base change on the bounded site followed by the inclusion into Mathlib's small étale site is
the inclusion followed by base change. -/
noncomputable def toEtaleSiteBaseChangeIso :
    AlgebraicGeometry.smallEtaleBaseChange B (boundedHom f B hX hX') ⋙
        SmallEtale.toEtaleSite B X' hX' ≅
      SmallEtale.toEtaleSite B X hX ⋙ 𝔅 f :=
  NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk
      (((IsPullback.of_hasPullback V.obj.hom (boundedHom f B hX hX')).map B.inclusion).isoPullback)
      (by
        change _ ≫ pullback.snd _ _ = _
        erw [IsPullback.isoPullback_hom_snd]
        rfl))
    (fun {V W} g => by
      have hB₁ : ((AlgebraicGeometry.smallEtaleBaseChange B (boundedHom f B hX hX')).map
          g).hom.left ≫ pullback.fst W.obj.hom (boundedHom f B hX hX') =
            pullback.fst V.obj.hom (boundedHom f B hX hX') ≫ g.hom.left := by
        change ((Over.pullback (boundedHom f B hX hX')).map
          ((SmallEtale.inclusion B _ _).map g)).left ≫ _ = _
        simp only [Over.pullback_map_left]
        exact pullback.lift_fst _ _ _
      have hB₂ : ((AlgebraicGeometry.smallEtaleBaseChange B (boundedHom f B hX hX')).map
          g).hom.left ≫ pullback.snd W.obj.hom (boundedHom f B hX hX') =
            pullback.snd V.obj.hom (boundedHom f B hX hX') := by
        change ((Over.pullback (boundedHom f B hX hX')).map
          ((SmallEtale.inclusion B _ _).map g)).left ≫ _ = _
        simp only [Over.pullback_map_left]
        exact pullback.lift_snd _ _ _
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · change B.inclusion.map ((AlgebraicGeometry.smallEtaleBaseChange B
          (boundedHom f B hX hX')).map g).hom.left ≫ _ ≫ _ = _ ≫
            pullback.lift (pullback.fst _ _ ≫ B.inclusion.map g.hom.left) (pullback.snd _ _) _ ≫ _
        erw [IsPullback.isoPullback_hom_fst, ← B.inclusion.map_comp, hB₁, B.inclusion.map_comp,
          pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
        rfl
      · change B.inclusion.map ((AlgebraicGeometry.smallEtaleBaseChange B
          (boundedHom f B hX hX')).map g).hom.left ≫ _ ≫ _ = _ ≫
            pullback.lift (pullback.fst _ _ ≫ B.inclusion.map g.hom.left) (pullback.snd _ _) _ ≫ _
        erw [IsPullback.isoPullback_hom_snd, ← B.inclusion.map_comp, hB₂,
          pullback.lift_snd, IsPullback.isoPullback_hom_snd]
        rfl)

/-- **The stalk of a finite direct image of a sheaf of sets** at a geometric point is the
product of the stalks at its lifts (Stacks 03QP, transported from the bounded small étale
site). -/
theorem bijective_etalePushforwardFiberMaps_type [IsFinite f] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (G : Sheaf X'.smallEtaleTopology (Type (u + 1))) :
    Function.Bijective (fun (z : (pointSmallEtale s).sheafFiber.obj
        (((𝔅 f).sheafPushforwardContinuous (Type (u + 1)) _ _).obj G))
        (t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s}) =>
      ChowlaDraft.PointAux.pushforwardFiberMap (𝔅 f)
        (etaleBaseChangeFiberMap f t.1 s t.2) G z) := by
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({X, X'} : Set Scheme.{u})
  have hX : B.Contains X := hB X (by simp)
  have hX' : B.Contains X' := hB X' (by simp)
  let fB := boundedHom f B hX hX'
  have : IsFinite (B.inclusion.map fB) := ‹IsFinite f›
  let y : GeometricPoint X := ⟨Ω, s⟩
  let FB : Sheaf (SmallEtale.topology B X' hX') (Type (u + 1)) :=
    ((SmallEtale.toEtaleSite B X' hX').sheafPushforwardContinuous (Type (u + 1)) _ _).obj G
  have hbij := finitePushforwardStalkToProduct_bijective_univ.{u, 0} B fB y FB
  let ι := toEtaleSiteBaseChangeIso f B hX hX'
  have := AlgebraicGeometry.smallEtaleBaseChange_isContinuous B fB
  let PB := ((AlgebraicGeometry.smallEtaleBaseChange B fB).sheafPushforwardContinuous
      (Type (u + 1)) (SmallEtale.topology B (B.obj X hX).1 (B.obj X hX).property)
      (SmallEtale.topology B (B.obj X' hX').1 (B.obj X' hX').property)).obj FB
  let eα₁ : etaleStalk B X hX y
      (((AlgebraicGeometry.smallEtaleBaseChange B fB).sheafPushforwardContinuous
      (Type (u + 1)) (SmallEtale.topology B (B.obj X hX).1 (B.obj X hX).property)
      (SmallEtale.topology B (B.obj X' hX').1 (B.obj X' hX').property)).obj FB).obj ≅
      etaleStalk B X hX y ((SmallEtale.toEtaleSite B X hX).op ⋙ (𝔅 f).op ⋙ G.obj) :=
    colim.mapIso (Functor.isoWhiskerLeft (CategoryOfElements.π (geometricPointFiber B X hX y)).op
      (Functor.isoWhiskerRight (NatIso.op ι.symm) G.obj))
  let α₂ := ChowlaDraft.PointAux.etaleStalkToPresheafFiber B hX y ((𝔅 f).op ⋙ G.obj)
  let β := fun t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s} =>
    ChowlaDraft.PointAux.etaleStalkToPresheafFiber B hX' (geometricPointLift (B.inclusion.map fB) y t) G.obj
  have hsq : ∀ z, (fun t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s} =>
      ChowlaDraft.PointAux.pushforwardFiberMap (𝔅 f)
        (etaleBaseChangeFiberMap f t.1 s t.2) G (α₂ (eα₁.hom z))) =
      (fun t => β t (finitePushforwardStalkToProductUniv.{u, 0} B fB y FB z t)) := by
    intro z
    obtain ⟨⟨U⟩, a, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) z
    funext t
    have e₁' : colimit.ι ((CategoryOfElements.π (geometricPointFiber B X hX y)).op ⋙
        PB.obj) (op U) ≫ eα₁.hom = G.obj.map (ι.inv.app U.1).op ≫ colimit.ι
        ((CategoryOfElements.π (geometricPointFiber B X hX y)).op ⋙
          (SmallEtale.toEtaleSite B X hX).op ⋙ (𝔅 f).op ⋙ G.obj) (op U) := by
      simp only [eα₁]
      first
        | (erw [Functor.mapIso_hom, colim_map, ι_colimMap]; rfl)
        | (erw [colim_map, ι_colimMap]; rfl)
        | (change _ ≫ colim.map _ = _
           erw [colim_map, ι_colimMap]; rfl)
    have e₁ : eα₁.hom (colimit.ι ((CategoryOfElements.π (geometricPointFiber B X hX y)).op ⋙
        PB.obj) (op U) a) = colimit.ι
        ((CategoryOfElements.π (geometricPointFiber B X hX y)).op ⋙
          (SmallEtale.toEtaleSite B X hX).op ⋙ (𝔅 f).op ⋙ G.obj) (op U)
        (G.obj.map (ι.inv.app U.1).op a) := ConcreteCategory.congr_hom e₁' a
    have e₂ := finitePushforwardStalkComponent_germ_univ.{u, 0} B fB y FB t U a
    change ChowlaDraft.PointAux.pushforwardFiberMap (𝔅 f)
        (etaleBaseChangeFiberMap f t.1 s t.2) G (α₂ (eα₁.hom (colimit.ι
          ((CategoryOfElements.π (geometricPointFiber B X hX y)).op ⋙ PB.obj) (op U) a))) =
      β t (finitePushforwardStalkComponentUniv.{u, 0} B fB y FB t (colimit.ι
          ((CategoryOfElements.π (geometricPointFiber B X hX y)).op ⋙ PB.obj) (op U) a))
    erw [e₁, e₂]
    let v := (toEtaleSiteFiberIso B X hX y).inv.app U.1 U.2
    let L := liftedEtaleNeighborhood B fB y t U
    have e₃ : α₂ (colimit.ι ((CategoryOfElements.π (geometricPointFiber B X hX y)).op ⋙
          (SmallEtale.toEtaleSite B X hX).op ⋙ (𝔅 f).op ⋙ G.obj) (op U)
          (G.obj.map (ι.inv.app U.1).op a)) =
        (pointSmallEtale s).toPresheafFiber ((SmallEtale.toEtaleSite B X hX).obj U.1) v
          ((𝔅 f).op ⋙ G.obj) (G.obj.map (ι.inv.app U.1).op a) :=
      ConcreteCategory.congr_hom (ChowlaDraft.PointAux.ι_etaleStalkToPresheafFiber B hX y ((𝔅 f).op ⋙ G.obj) U) _
    have e₄ : β t (colimit.ι ((CategoryOfElements.π (geometricPointFiber B X' hX'
          (geometricPointLift (B.inclusion.map fB) y t))).op ⋙ FB.obj) (op L) a) =
        (pointSmallEtale t.1).toPresheafFiber ((SmallEtale.toEtaleSite B X' hX').obj L.1)
          ((toEtaleSiteFiberIso B X' hX' _).inv.app L.1 L.2) G.obj a :=
      ConcreteCategory.congr_hom (ChowlaDraft.PointAux.ι_etaleStalkToPresheafFiber B hX'
        (geometricPointLift (B.inclusion.map fB) y t) G.obj L) a
    have e₅ := ConcreteCategory.congr_hom
      (ChowlaDraft.PointAux.toPresheafFiber_pushforwardFiberMap
      (𝔅 f) (etaleBaseChangeFiberMap f t.1 s t.2) G ((SmallEtale.toEtaleSite B X hX).obj U.1) v)
      (G.obj.map (ι.inv.app U.1).op a)
    have e₆ := (pointSmallEtale t.1).toPresheafFiber_w_apply (ι.inv.app U.1)
      ((etaleBaseChangeFiberMap f t.1 s t.2).app _ v) G.obj a
    have hfib : (pointSmallEtale t.1).fiber.map (ι.inv.app U.1)
        ((etaleBaseChangeFiberMap f t.1 s t.2).app _ v) =
        (toEtaleSiteFiberIso B X' hX' (geometricPointLift (B.inclusion.map fB) y t)).inv.app
          L.1 L.2 := by
      let sq := (IsPullback.of_hasPullback U.1.obj.hom fB).map B.inclusion
      refine Over.OverMorphism.ext ?_
      change pullback.lift U.2.1 t.1 _ ≫ sq.isoPullback.inv = L.2.1
      refine (Iso.comp_inv_eq _).2 (pullback.hom_ext ?_ ?_)
      · erw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
          liftedEtaleNeighborhood_point_fst]
      · erw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
        exact L.2.2.symm
    refine (congrArg _ e₃).trans (e₅.trans (e₆.trans (Eq.trans ?_ e₄.symm)))
    rw [hfib]
    rfl
  have hα₂ : Function.Bijective α₂ := (isIso_iff_bijective _).1 inferInstance
  have hα₁ : Function.Bijective eα₁.hom := (isIso_iff_bijective _).1 inferInstance
  have hβ : ∀ t, Function.Bijective (β t) := fun t => (isIso_iff_bijective _).1 inferInstance
  have key : (fun (z : (pointSmallEtale s).sheafFiber.obj
        (((𝔅 f).sheafPushforwardContinuous (Type (u + 1)) _ _).obj G))
        (t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s}) =>
      ChowlaDraft.PointAux.pushforwardFiberMap (𝔅 f)
        (etaleBaseChangeFiberMap f t.1 s t.2) G z) ∘ (α₂ ∘ eα₁.hom) =
      (fun w t => β t (w t)) ∘ finitePushforwardStalkToProductUniv.{u, 0} B fB y FB :=
    funext fun z => hsq z
  have h1 := Eq.mpr (congrArg Function.Bijective key) ((Function.Bijective.piMap hβ).comp hbij)
  exact (Function.Bijective.of_comp_iff _ (hα₂.comp hα₁)).1 h1

/-- Forgetting the group structure commutes with filtered colimits indexed in universe `0`. -/
instance preservesFilteredColimitsOfSize_zero_forget_addCommGrpCat :
    PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} (CategoryTheory.forget AddCommGrpCat.{u + 1})

/-- **The stalk of a finite direct image of an abelian sheaf** on the small étale site at a
geometric point is the product of the stalks at its lifts (Stacks 03QP). -/
theorem bijective_etalePushforwardFiberMaps [IsFinite f] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (G : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Function.Bijective (fun (z : ToType ((pointSmallEtale s).sheafFiber.obj
        (((𝔅 f).sheafPushforwardContinuous AddCommGrpCat.{u + 1} _ _).obj G)))
        (t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s}) =>
      ChowlaDraft.PointAux.pushforwardFiberMap (𝔅 f)
        (etaleBaseChangeFiberMap f t.1 s t.2) G z) := by
  let Gt := (sheafCompose X'.smallEtaleTopology (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj G
  have hT := bijective_etalePushforwardFiberMaps_type f s Gt
  let e := fun (Φ : X'.smallEtaleTopology.Point.{u}) =>
    (Φ.presheafFiberCompIso (CategoryTheory.forget AddCommGrpCat.{u + 1})).app G.obj
  let e' := ((pointSmallEtale s).presheafFiberCompIso (CategoryTheory.forget AddCommGrpCat.{u + 1})).app
    ((𝔅 f).op ⋙ G.obj)
  have hsq : ∀ t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s},
      ChowlaDraft.PointAux.pushforwardFiberMap (𝔅 f)
          (etaleBaseChangeFiberMap f t.1 s t.2) Gt ≫ (e (pointSmallEtale t.1)).hom =
        e'.hom ≫ (CategoryTheory.forget AddCommGrpCat.{u + 1}).map
          (ChowlaDraft.PointAux.pushforwardFiberMap
          (𝔅 f) (etaleBaseChangeFiberMap f t.1 s t.2) G) := by
    intro t
    refine (pointSmallEtale s).presheafFiber_hom_ext fun U v => ?_
    ext a
    have h1 := ConcreteCategory.congr_hom
      (ChowlaDraft.PointAux.toPresheafFiber_pushforwardFiberMap (𝔅 f)
        (etaleBaseChangeFiberMap f t.1 s t.2) Gt U v) a
    have h2 := ConcreteCategory.congr_hom
      (GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app (pointSmallEtale t.1)
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) _
        ((etaleBaseChangeFiberMap f t.1 s t.2).app U v) G.obj) a
    have h3 := ConcreteCategory.congr_hom
      (GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app (pointSmallEtale s)
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) U v ((𝔅 f).op ⋙ G.obj)) a
    have h4 := ConcreteCategory.congr_hom
      (ChowlaDraft.PointAux.toPresheafFiber_pushforwardFiberMap (𝔅 f)
        (etaleBaseChangeFiberMap f t.1 s t.2) G U v) a
    exact (congrArg _ h1).trans (h2.trans (h4.symm.trans (congrArg _ h3.symm)))
  have he : ∀ Φ : X'.smallEtaleTopology.Point.{u}, Function.Bijective (e Φ).hom :=
    fun Φ => (isIso_iff_bijective _).1 inferInstance
  have he' : Function.Bijective e'.hom := (isIso_iff_bijective _).1 inferInstance
  have key : (fun (w : ∀ t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s},
      ToType ((pointSmallEtale t.1).sheafFiber.obj Gt))
      (t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s}) => (e (pointSmallEtale t.1)).hom (w t)) ∘
      (fun (z : ToType ((pointSmallEtale s).sheafFiber.obj
        (((𝔅 f).sheafPushforwardContinuous (Type (u + 1)) _ _).obj Gt)))
      (t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s}) =>
        ChowlaDraft.PointAux.pushforwardFiberMap (𝔅 f)
          (etaleBaseChangeFiberMap f t.1 s t.2) Gt z) =
      (fun (z : ToType ((pointSmallEtale s).sheafFiber.obj
        (((𝔅 f).sheafPushforwardContinuous AddCommGrpCat.{u + 1} _ _).obj G)))
        (t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s}) =>
      ChowlaDraft.PointAux.pushforwardFiberMap (𝔅 f)
        (etaleBaseChangeFiberMap f t.1 s t.2) G z) ∘ e'.hom :=
    funext fun z => funext fun t => (ConcreteCategory.congr_hom (hsq t) z :)
  have hpi : Function.Bijective (fun (w : ∀ t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s},
      ToType ((pointSmallEtale t.1).sheafFiber.obj Gt))
      (t : {t : Spec (.of Ω) ⟶ X' // t ≫ f = s}) => (e (pointSmallEtale t.1)).hom (w t)) :=
    Function.Bijective.piMap fun t => he (pointSmallEtale t.1)
  have h1 := hpi.comp hT
  rw [key] at h1
  exact (Function.Bijective.of_comp_iff _ he').1 h1


end BoundedBaseChange

end ChowlaDraft.Pencil
