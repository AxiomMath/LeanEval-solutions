module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.AlgTriv
public import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFibreEulerCharacteristicUnconditional
public import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Formula

set_option maxSynthPendingDepth 3

/-!
# Euler characteristics of fibres of a flat family over a connected base
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.G3

variable {K : Type u} [Field K] {S : Scheme.{u}} (f : S ⟶ Spec (.of K))
  {V : Scheme.{u}} (g : V ⟶ Spec (.of K))

theorem isPullback_fibreInc (v : Spec (.of K) ⟶ V) (hv : v ≫ g = 𝟙 _) :
    IsPullback (fibreInc f g v hv) f (pullback.snd f g) v := by
  have h1 : fibreInc f g v hv ≫ pullback.fst f g = 𝟙 S := pullback.lift_fst _ _ _
  have h2 : fibreInc f g v hv ≫ pullback.snd f g = f ≫ v := pullback.lift_snd _ _ _
  have hc : pullback.fst f g ≫ f = pullback.snd f g ≫ g := pullback.condition
  refine ⟨⟨by rw [h2]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => s.fst ≫ pullback.fst f g) ?_ ?_ ?_⟩⟩
  · intro s
    have e : s.fst ≫ pullback.snd f g = s.snd ≫ v := s.condition
    have this : s.fst ≫ pullback.fst f g ≫ f = s.snd := by
      rw [hc]; rw [← Category.assoc, e]; simp [hv]
    apply pullback.hom_ext
    · simp [h1]
    · calc _ = (s.fst ≫ pullback.fst f g ≫ f) ≫ v := by simp [h2]
        _ = _ := by rw [this, e]
  · intro s
    have e : s.fst ≫ pullback.snd f g = s.snd ≫ v := s.condition
    show (s.fst ≫ pullback.fst f g) ≫ f = s.snd
    rw [Category.assoc, hc, ← Category.assoc, e]; simp [hv]
  · intro s m hm1 hm2
    have : m = m ≫ fibreInc f g v hv ≫ pullback.fst f g := by simp [h1]
    rw [this, ← Category.assoc]
    rw [hm1]

open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic in
/-- The Euler characteristic of the fibre over a `K`-point of a proper flat family over a connected
base is independent of the point. -/
theorem eulerSum_fibre_eq [IsProper f] [ConnectedSpace V]
    (hπ : FinitePresentation (pullback.snd f g)) (F : (pullback f g).Modules)
    (hF : F.IsFinitePresentation) (hflat : IsFlatOver (pullback.snd f g).toLRSHom.toShHom F)
    (v v' : Spec (.of K) ⟶ V) (hv : v ≫ g = 𝟙 _) (hv' : v' ≫ g = 𝟙 _) :
    eulerSum K f ((Scheme.Modules.pullback (fibreInc f g v hv)).obj F) =
      eulerSum K f ((Scheme.Modules.pullback (fibreInc f g v' hv')).obj F) := by
  have h1 := chiDerivedFibre_eq_eulerSum (pullback.snd f g) hπ F hF hflat K v
    (fibreInc f g v hv) f (isPullback_fibreInc f g v hv) (default : Spec (.of K))
  have h2 := chiDerivedFibre_eq_eulerSum (pullback.snd f g) hπ F hF hflat K v'
    (fibreInc f g v' hv') f (isPullback_fibreInc f g v' hv') (default : Spec (.of K))
  have hlc := DerivedFibreBetti.isLocallyConstant_chiDerivedFibre V _
    (perfectDerivedPushforward_of_baseChange baseChangeDerivedPushforward (pullback.snd f g) hπ
      inferInstance F hF hflat)
  rw [← h1, ← h2]
  exact hlc.apply_eq_of_preconnectedSpace _ _



variable {X Y : Scheme.{u}}

instance isInv_pullback (φ : X ⟶ Y) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ((Scheme.Modules.pullback φ).obj L) :=
  Stacks.RingedSpace.modulePullback_isInvertible φ.toLRSHom.toShHom L

theorem pullbackPicardHom_class (φ : X ⟶ Y) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    Stacks.SheafOfModules.pullbackPicardHom φ
      (Stacks.SheafOfModules.picardClass Y.presheaf Y.ringCatIsSheaf L inferInstance) =
    Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf
      ((Scheme.Modules.pullback φ).obj L) inferInstance := by
  exact Stacks.SheafOfModules.pullbackPicardHom_picardClass φ L _
end KLOS.Descent.Lnt.G3

namespace KLOS.Descent.Lnt.G3
open KLOS HodgeRR
variable {K : Type u} [Field K] {S : Scheme.{u}} (f : S ⟶ Spec (.of K)) [IsProper f]

theorem picardClass_tensorObj (L N : S.Modules)
    [hL : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    [hN : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 N] :
    Stacks.SheafOfModules.picardClass S.presheaf S.ringCatIsSheaf (L.tensorObj N) inferInstance =
    Stacks.SheafOfModules.picardClass S.presheaf S.ringCatIsSheaf L inferInstance +
    Stacks.SheafOfModules.picardClass S.presheaf S.ringCatIsSheaf N inferInstance :=
  Stacks.SheafOfModules.picardClass_schemeTensor S L N hL hN

/-- Euler characteristic as a function on `Pic`. -/
def chiHat (x : Pic S) : ℤ := chiInv f (AlgebraicGeometry.picardRep x)

theorem chiHat_class (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] :
    chiHat f (Stacks.SheafOfModules.picardClass S.presheaf S.ringCatIsSheaf L inferInstance) =
      chiInv f L :=
  chiInv_congr f (AlgebraicGeometry.nonempty_picardRep_picardClass_iso L inferInstance).some

theorem pic2_eq_chiHat (hd : topologicalKrullDim S ≤ 2) (x y : Pic S) :
    pic2 f hd x y = chiHat f (x + y) - chiHat f x - chiHat f y + chiInv f (unitMod S) := by
  rw [pic2_eq_intersect2_rep, intersect2_eq_chi]
  have h : chiInv f ((AlgebraicGeometry.picardRep x).tensorObj (AlgebraicGeometry.picardRep y)) =
      chiHat f (x + y) := by
    rw [← chiHat_class f, picardClass_tensorObj, AlgebraicGeometry.picardClass_picardRep,
      AlgebraicGeometry.picardClass_picardRep]
  rw [h]; rfl

open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic in
theorem chiInv_eq_eulerSum (M : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 M] :
    chiInv f M = eulerSum K f M := by
  have := SheafOfModules.isCoherent_of_isInvertible K f M
  exact AlgebraicGeometry.eulerCharacteristic_eq_finsum K f M

/-- An invertible module on a scheme flat over a base is finitely presented and flat over it. -/
theorem isFlatOver_of_isInvertible' {X T : Scheme.{u}} (π : X ⟶ T) [Flat π] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    IsFlatOver π.toLRSHom.toShHom L := by
  have hL1 := Stacks.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible
    (X := X.toRingedSpace) L
  have : SheafOfModules.IsFiniteLocallyFree.{u, u, u} L :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L 1
  have : L.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree L
  exact VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree π L


section
variable {V : Scheme.{u}} (g : V ⟶ Spec (.of K))

open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic in
/-- `χ(L_v ⊗ M)` does not depend on the `K`-point `v` of a connected base. -/
theorem chiHat_fibre_eq [ConnectedSpace V] (c : Pic (pullback f g)) (y : Pic S)
    (v v' : Spec (.of K) ⟶ V) (hv : v ≫ g = 𝟙 _) (hv' : v' ≫ g = 𝟙 _) :
    chiHat f (fibreClass f g c v hv + y) = chiHat f (fibreClass f g c v' hv' + y) := by
  have hπ : FinitePresentation (pullback.snd f g) := ⟨inferInstance, inferInstance, inferInstance⟩
  set z : Pic (pullback f g) :=
    c + Stacks.SheafOfModules.pullbackPicardHom (pullback.fst f g) y with hz
  set G := AlgebraicGeometry.picardRep z
  have key : ∀ (w : Spec (.of K) ⟶ V) (hw : w ≫ g = 𝟙 _),
      chiHat f (fibreClass f g c w hw + y) =
        eulerSum K f ((Scheme.Modules.pullback (fibreInc f g w hw)).obj G) := by
    intro w hw
    have h1 : Stacks.SheafOfModules.pullbackPicardHom (fibreInc f g w hw) z =
        fibreClass f g c w hw + y := by
      rw [hz, map_add, fibreClass, ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply]
      have : fibreInc f g w hw ≫ pullback.fst f g = 𝟙 S := pullback.lift_fst _ _ _
      rw [this, Stacks.SheafOfModules.pullbackPicardHom_id]; rfl
    have h2 := pullbackPicardHom_class (fibreInc f g w hw) G
    rw [AlgebraicGeometry.picardClass_picardRep z] at h2
    rw [← h1, h2, chiHat_class, chiInv_eq_eulerSum]
  rw [key v hv, key v' hv']
  exact eulerSum_fibre_eq f g hπ G inferInstance (isFlatOver_of_isInvertible' _ G) v v' hv hv'
end

end KLOS.Descent.Lnt.G3
