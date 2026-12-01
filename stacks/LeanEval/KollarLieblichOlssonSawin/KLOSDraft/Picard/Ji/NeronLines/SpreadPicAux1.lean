module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

set_option maxSynthPendingDepth 3

/-!
# `Spec K` as the cofiltered limit of the `Spec R_h` over `Spec R` (helper for `SpreadPic`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.SpreadPic

variable (R : Type u) [CommRing R]

/-- Nonzero elements of `R`, ordered by `i ≤ j ↔ j ∣ i`. -/
structure Idx where
  val : R
  ne : val ≠ 0

variable [IsDomain R]

instance : Preorder (Idx R) where
  le i j := j.val ∣ i.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ hij hjk := hjk.trans hij

instance : Nonempty (Idx R) := ⟨⟨1, one_ne_zero⟩⟩

instance : IsCodirectedOrder (Idx R) where
  directed a b := ⟨⟨a.val * b.val, mul_ne_zero a.ne b.ne⟩, Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩

instance : IsCofiltered (Idx R) := inferInstance

variable {R}

/-- `R_a → R_b` when `a ∣ b`. -/
def awayMap {a b : R} (h : a ∣ b) : Localization.Away a →+* Localization.Away b :=
  IsLocalization.Away.lift a (g := algebraMap R (Localization.Away b)) (by
    exact isUnit_of_dvd_unit ((map_dvd _ h)) (IsLocalization.Away.algebraMap_isUnit b))

theorem awayMap_algebraMap {a b : R} (h : a ∣ b) (x : R) :
    awayMap h (algebraMap R (Localization.Away a) x) = algebraMap R (Localization.Away b) x := by
  simp [awayMap]

theorem awayHom_ext {a : R} {S : Type*} [CommRing S] (f g : Localization.Away a →+* S)
    (h : ∀ x : R, f (algebraMap R _ x) = g (algebraMap R _ x)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext h)

theorem kHom_ext {S : Type*} [CommRing S] (f g : FractionRing R →+* S)
    (h : ∀ x : R, f (algebraMap R _ x) = g (algebraMap R _ x)) : f = g :=
  IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext h)

theorem awayMap_self (a : R) : awayMap (dvd_refl a) = RingHom.id _ :=
  IsLocalization.ringHom_ext (Submonoid.powers a) (by ext x; simp [awayMap_algebraMap])

theorem awayMap_awayMap {a b c : R} (h1 : a ∣ b) (h2 : b ∣ c) :
    (awayMap h2).comp (awayMap h1) = awayMap (h1.trans h2) :=
  IsLocalization.ringHom_ext (Submonoid.powers a) (by ext x; simp [awayMap_algebraMap])

/-- The diagram `h ↦ R_h` of rings, contravariant in `Idx R`. -/
def Gr : (Idx R)ᵒᵖ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (Localization.Away i.unop.val)
  map {i j} f := CommRingCat.ofHom (awayMap (leOfHom f.unop : i.unop.val ∣ j.unop.val))
  map_id i := by
    ext : 1
    exact awayMap_self _
  map_comp {i j k} f g := by
    ext : 1
    exact (awayMap_awayMap (leOfHom f.unop : i.unop.val ∣ j.unop.val)
      (leOfHom g.unop : j.unop.val ∣ k.unop.val)).symm

/-- `R_h → K`. -/
def toK (i : Idx R) : Localization.Away i.val →+* FractionRing R :=
  IsLocalization.Away.lift i.val (g := algebraMap R (FractionRing R))
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
      i.ne))

theorem toK_algebraMap (i : Idx R) (x : R) :
    toK i (algebraMap R (Localization.Away i.val) x) = algebraMap R (FractionRing R) x := by
  simp [toK]

/-- The cocone `R_h → K`. -/
def coconeK : Cocone (Gr (R := R)) where
  pt := CommRingCat.of (FractionRing R)
  ι :=
    { app := fun i => CommRingCat.ofHom (toK i.unop)
      naturality := fun {i j} f => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        ext : 1
        refine awayHom_ext _ _ fun x => ?_
        simp [Gr, awayMap_algebraMap, toK_algebraMap] }

section
variable (s : Cocone (Gr (R := R)))

/-- The structure map `R → s.pt` of a cocone. -/
def gS : R →+* s.pt :=
  (s.ι.app (Opposite.op ⟨1, one_ne_zero⟩)).hom.comp (algebraMap R (Localization.Away (1 : R)))

theorem gS_eq (i : Idx R) (x : R) :
    (s.ι.app (Opposite.op i)).hom (algebraMap R (Localization.Away i.val) x) = gS s x := by
  have hle : i ≤ (⟨1, one_ne_zero⟩ : Idx R) := one_dvd _
  have h2 : (Gr.map (homOfLE hle).op ≫ s.ι.app (Opposite.op i)).hom
      (algebraMap R (Localization.Away (1 : R)) x) =
      (s.ι.app (Opposite.op ⟨1, one_ne_zero⟩)).hom (algebraMap R (Localization.Away (1 : R)) x) := by
    rw [s.w]
  have h3 : (Gr.map (homOfLE hle).op).hom (algebraMap R (Localization.Away (1 : R)) x) =
      algebraMap R (Localization.Away i.val) x := awayMap_algebraMap (a := (1 : R)) (b := i.val) (one_dvd _) x
  have h4 : (s.ι.app (Opposite.op i)).hom ((Gr.map (homOfLE hle).op).hom
      (algebraMap R (Localization.Away (1 : R)) x)) =
      (s.ι.app (Opposite.op ⟨1, one_ne_zero⟩)).hom (algebraMap R (Localization.Away (1 : R)) x) :=
    h2
  rw [h3] at h4
  exact h4

theorem isUnit_gS (y : nonZeroDivisors R) : IsUnit (gS s y) := by
  have hy : (y : R) ≠ 0 := nonZeroDivisors.coe_ne_zero y
  rw [← gS_eq s ⟨y, hy⟩ y]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (y : R)) (y : R)).map
    (s.ι.app (Opposite.op ⟨y, hy⟩)).hom

end

/-- `K` is the colimit of the `R_h`. -/
def isColimitCoconeK : IsColimit (coconeK (R := R)) where
  desc s := CommRingCat.ofHom
    (IsLocalization.lift (M := nonZeroDivisors R) (S := FractionRing R) (isUnit_gS s))
  fac s i := by
    ext : 1
    refine awayHom_ext _ _ fun x => ?_
    show IsLocalization.lift (M := nonZeroDivisors R) (S := FractionRing R) (isUnit_gS s)
      (toK i.unop (algebraMap R (Localization.Away i.unop.val) x)) =
      (s.ι.app i).hom (algebraMap R (Localization.Away i.unop.val) x)
    rw [toK_algebraMap, IsLocalization.lift_eq]
    exact (gS_eq s i.unop x).symm
  uniq s m hm := by
    ext : 1
    refine kHom_ext _ _ fun x => ?_
    have h1 : (s.ι.app (Opposite.op ⟨1, one_ne_zero⟩)).hom (algebraMap R (Localization.Away (1 : R)) x)
        = m.hom (toK ⟨1, one_ne_zero⟩ (algebraMap R (Localization.Away (1 : R)) x)) :=
      (congrArg (fun φ => φ.hom (algebraMap R (Localization.Away (1 : R)) x))
        (hm (Opposite.op ⟨1, one_ne_zero⟩))).symm
    rw [toK_algebraMap, gS_eq s ⟨1, one_ne_zero⟩ x] at h1
    show m.hom (algebraMap R (FractionRing R) x) =
      IsLocalization.lift (M := nonZeroDivisors R) (S := FractionRing R) (isUnit_gS s)
        (algebraMap R (FractionRing R) x)
    rw [IsLocalization.lift_eq]
    exact h1.symm

/-- The diagram `h ↦ Spec R_h`. -/
def FS : Idx R ⥤ Scheme.{u} := Gr.rightOp ⋙ Scheme.Spec

/-- `Spec R_h → Spec R`. -/
def toBase (i : Idx R) : FS.obj i ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away i.val)))

/-- The diagram `h ↦ Spec R_h` over `Spec R`. -/
def Φ : Idx R ⥤ Over (Spec (CommRingCat.of R)) :=
  FS.toOver _ toBase (fun {i j} f => by
    have e : CommRingCat.ofHom (algebraMap R (Localization.Away j.val)) ≫ Gr.map f.op =
        CommRingCat.ofHom (algebraMap R (Localization.Away i.val)) := by
      ext x
      exact awayMap_algebraMap (leOfHom f : j.val ∣ i.val) x
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R (Localization.Away j.val)))
      (Gr.map f.op)).symm.trans (congrArg Spec.map e))

/-- `Spec K → Spec R_h`. -/
def specToK (i : Idx R) : Spec (CommRingCat.of (FractionRing R)) ⟶ FS.obj i :=
  Spec.map (CommRingCat.ofHom (toK i))

/-- The cone `Spec K ⟶ Spec R_h` over `Spec R`. -/
def coneO : Cone (Φ (R := R)) where
  pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))
  π :=
    { app := fun i => Over.homMk (specToK i) (by
        change Spec.map (CommRingCat.ofHom (toK i)) ≫ toBase i = _
        have e : CommRingCat.ofHom (algebraMap R (Localization.Away i.val)) ≫
            CommRingCat.ofHom (toK i) =
            CommRingCat.ofHom (algebraMap R (FractionRing R)) := by
          ext x
          exact toK_algebraMap i x
        exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map e))
      naturality := fun {i j} f => by
        ext
        have e : Gr.map f.op ≫ CommRingCat.ofHom (toK i) = CommRingCat.ofHom (toK j) := by
          ext : 1
          refine awayHom_ext _ _ fun x => ?_
          have := awayMap_algebraMap (leOfHom f : j.val ∣ i.val) x
          simp [Gr, this, toK_algebraMap]
        exact ((Category.id_comp _).trans
          (congrArg Spec.map e.symm)).trans (Spec.map_comp _ _) }

attribute [local instance] IsCofiltered.isConnected in
/-- `Spec K` is the limit of the `Spec R_h` over `Spec R`. -/
def isLimitConeO : IsLimit (coneO (R := R)) :=
  isLimitOfReflects (Over.forget _)
    (IsLimit.ofIsoLimit (isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone Gr isColimitCoconeK))
      (Cone.ext (Iso.refl _) (fun i => by simp; rfl)))

section Stage

variable {T' : Scheme.{u}} (q : T' ⟶ Spec (CommRingCat.of R))

/-- The stages `q⁻¹ D(h)`, as the pullbacks of `Spec R_h → Spec R` along `q`. -/
def stage : Idx R ⥤ Scheme.{u} := (Φ ⋙ Over.pullback q) ⋙ Over.forget T'

/-- The structure morphism `q⁻¹ D(h) ⟶ T'`. -/
def stageHom (i : Idx R) : (stage q).obj i ⟶ T' := ((Φ ⋙ Over.pullback q).obj i).hom

attribute [local instance] IsCofiltered.isConnected in
/-- The pullback of the cone. -/
def conePB : Cone (stage q) := (Over.forget T').mapCone ((Over.pullback q).mapCone coneO)

attribute [local instance] IsCofiltered.isConnected in
/-- The pulled-back cone `conePB` is a limit cone, since pullback along `q` and the forgetful functor preserve limits. -/
def isLimitConePB : IsLimit (conePB q) :=
  isLimitOfPreserves (Over.forget T') (isLimitOfPreserves (Over.pullback q) isLimitConeO)

theorem conePB_stageHom (i : Idx R) : (conePB q).π.app i ≫ stageHom q i = pullback.snd _ q :=
  Over.w (((Over.pullback q).mapCone coneO).π.app i)

instance (i : Idx R) : IsOpenImmersion (stageHom q i) := by
  change IsOpenImmersion (pullback.snd (toBase i) q)
  have : IsOpenImmersion (toBase i) := by
    exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of R) i.val
  infer_instance

theorem stage_map_stageHom {i j : Idx R} (f : i ⟶ j) :
    (stage q).map f ≫ stageHom q j = stageHom q i :=
  Over.w ((Φ ⋙ Over.pullback q).map f)

instance (i : Idx R) : IsAffineHom (stageHom q i) := by
  change IsAffineHom (pullback.snd (toBase i) q)
  have : IsAffine (FS.obj i) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (Localization.Away i.val))))
  have h1 : IsAffineHom (toBase i) := isAffineHom_of_isAffine _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback (toBase i) q) h1

instance {i j : Idx R} (f : i ⟶ j) : IsAffineHom ((stage q).map f) := by
  have : IsAffineHom ((stage q).map f ≫ stageHom q j) := by
    rw [stage_map_stageHom]; infer_instance
  exact IsAffineHom.of_comp _ (stageHom q j)

instance [QuasiCompact q] (i : Idx R) : CompactSpace ((stage q).obj i) := by
  change CompactSpace (_root_.CategoryTheory.Limits.pullback (toBase i) q : Scheme.{u})
  have : QuasiCompact (pullback.fst (toBase i) q) := inferInstance
  have : CompactSpace (FS.obj i) :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Localization.Away i.val))))
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst (toBase i) q)

instance [QuasiSeparated q] (i : Idx R) : QuasiSeparatedSpace ((stage q).obj i) := by
  change QuasiSeparatedSpace (_root_.CategoryTheory.Limits.pullback (toBase i) q : Scheme.{u})
  have : QuasiSeparated (pullback.fst (toBase i) q) := inferInstance
  have : QuasiSeparatedSpace (FS.obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of (Localization.Away i.val))))
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst (toBase i) q)

section T1

variable {T1 : Scheme.{u}} (ρ' : T1 ⟶ T') (q1 : T1 ⟶ Spec (CommRingCat.of (FractionRing R)))
  (sq : IsPullback ρ' q1 q (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))

/-- `T1 ≅ pullback`. -/
def isoT1 : T1 ≅ (conePB q).pt := sq.flip.isoPullback

/-- The cone with vertex `T1`. -/
def coneT1 : Cone (stage q) :=
  (conePB q).extend (isoT1 q ρ' q1 sq).hom

/-- The cone `coneT1` with vertex `T1` is a limit cone, transported from `isLimitConePB` along `isoT1`. -/
def isLimitConeT1 : IsLimit (coneT1 q ρ' q1 sq) :=
  IsLimit.extendIso (isoT1 q ρ' q1 sq).hom (isLimitConePB q)

theorem coneT1_stageHom (i : Idx R) : (coneT1 q ρ' q1 sq).π.app i ≫ stageHom q i = ρ' := by
  change (isoT1 q ρ' q1 sq).hom ≫ (conePB q).π.app i ≫ stageHom q i = ρ'
  rw [conePB_stageHom]
  exact sq.flip.isoPullback_hom_snd

end T1

end Stage

end KLOS.Ji.SpreadPic

end
