module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.PicardCurveRepresentable

set_option maxSynthPendingDepth 3

/-!
# Base change of the Picard functor along a morphism of the base

Let `B` be a big fppf site containing a pullback square `X' → X`, `S' → S`.  Then the
Picard functor of `X'/S'` is the restriction of the Picard functor of `X/S` along
`Over.map g : BigFppfOver B S' ⥤ BigFppfOver B S`.

* `KLOS.MordellWeil.Jacobian.sheafifyWhiskerIso`: generic fact: sheafification commutes with
  restriction along a continuous cocontinuous functor.
* `KLOS.MordellWeil.Jacobian.picardPresheafBaseChangeIso`: the presheaves of Picard groups agree.
* `KLOS.MordellWeil.Jacobian.picardFunctor_baseChange_iso`: the Picard functors agree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor

universe w v₁ v₂ u₁ u₂ u

namespace KLOS.MordellWeil.Jacobian

section Sheafify

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (H : C ⥤ D)
  [H.IsContinuous J K] [H.IsCocontinuous J K]
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
  [J.WEqualsLocallyBijective (Type w)] [K.WEqualsLocallyBijective (Type w)]
  (P : Dᵒᵖ ⥤ Type w)

theorem toSheafify_isLocallyBijective (Q : Cᵒᵖ ⥤ Type w) (L : GrothendieckTopology C)
    [HasWeakSheafify L (Type w)] [L.WEqualsLocallyBijective (Type w)] :
    Presheaf.IsLocallyInjective L (toSheafify L Q) ∧
      Presheaf.IsLocallySurjective L (toSheafify L Q) :=
  (GrothendieckTopology.W_iff_isLocallyBijective L _).1 (GrothendieckTopology.W_toSheafify L Q)

/-- Sheafification commutes with restriction along a continuous cocontinuous functor. -/
def sheafifyWhiskerIso : sheafify J (H.op ⋙ P) ≅ H.op ⋙ sheafify K P := by
  let Q := H.op ⋙ P
  haveI := (toSheafify_isLocallyBijective P K).1
  haveI := (toSheafify_isLocallyBijective P K).2
  let φ : Q ⟶ H.op ⋙ sheafify K P := Functor.whiskerLeft H.op (toSheafify K P)
  haveI : Presheaf.IsLocallyInjective J φ := Presheaf.isLocallyInjective_whisker J K H _
  haveI : Presheaf.IsLocallySurjective J φ := Presheaf.isLocallySurjective_whisker J K H _
  have hs := Functor.op_comp_isSheaf H J K ((presheafToSheaf K (Type w)).obj P)
  let ψ := sheafifyLift J φ hs
  have h : toSheafify J Q ≫ ψ = φ := toSheafify_sheafifyLift _ _ _
  haveI := (toSheafify_isLocallyBijective Q J).1
  haveI := (toSheafify_isLocallyBijective Q J).2
  have h1 : Presheaf.IsLocallyInjective J ψ := by
    have : Presheaf.IsLocallyInjective J (toSheafify J Q ≫ ψ) := by rw [h]; infer_instance
    exact Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective J
      (toSheafify J Q) ψ
  have h2 : Presheaf.IsLocallySurjective J ψ :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J h
  let ψ' : (presheafToSheaf J (Type w)).obj Q ⟶ ⟨_, hs⟩ := ⟨ψ⟩
  have := (Sheaf.isLocallyBijective_iff_isIso ψ').1 ⟨h1, h2⟩
  exact asIso ((sheafToPresheaf J _).map ψ')

end Sheafify

section Geometry

section Paste

variable {X X' S S' T T' : Scheme.{u}} {p : X' ⟶ X} {fb' : X' ⟶ S'} {fb : X ⟶ S} {g : S' ⟶ S}
  (hp : IsPullback p fb' fb g)

/-- `X' ×_{S'} T ≅ X ×_S T` for `T ⟶ S'`, by pasting pullback squares. -/
def pasteIso (t : T ⟶ S') : pullback fb' t ≅ pullback fb (t ≫ g) :=
  ((IsPullback.of_hasPullback fb' t).paste_horiz hp).isoPullback

@[reassoc (attr := simp)]
theorem pasteIso_hom_fst (t : T ⟶ S') :
    (pasteIso hp t).hom ≫ pullback.fst fb (t ≫ g) = pullback.fst fb' t ≫ p :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
theorem pasteIso_hom_snd (t : T ⟶ S') :
    (pasteIso hp t).hom ≫ pullback.snd fb (t ≫ g) = pullback.snd fb' t :=
  IsPullback.isoPullback_hom_snd _

theorem pasteIso_naturality (t : T ⟶ S') (t' : T' ⟶ S') (a : T ⟶ T') (ha : a ≫ t' = t) :
    pullback.map fb' t fb' t' (𝟙 _) a (𝟙 _) (by simp) (by simp [ha]) ≫ (pasteIso hp t').hom =
      (pasteIso hp t).hom ≫
        pullback.map fb (t ≫ g) fb (t' ≫ g) (𝟙 _) a (𝟙 _) (by simp)
          (by simp [← ha]) := by
  apply pullback.hom_ext <;> simp

end Paste

variable (B : BigFppfSite.{u}) {X X' S S' : Scheme.{u}} (hX : B.Contains X)
  (hX' : B.Contains X') (hS : B.Contains S) (hS' : B.Contains S')
  (fb : B.obj hX ⟶ B.obj hS) (fb' : B.obj hX' ⟶ B.obj hS')
  (p : B.obj hX' ⟶ B.obj hX) (g : B.obj hS' ⟶ B.obj hS)
  (hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb') (B.inclusion.map fb)
    (B.inclusion.map g))

/-- `X' ×_{S'} T ≅ X ×_S T` for an `S'`-scheme `T` of the site. -/
def baseChangeIso (T : BigFppfOver B S' hS') :
    Stacks.PicardFunctor.baseChange B hX' hS' fb' T ≅
      Stacks.PicardFunctor.baseChange B hX hS fb ((Over.map g).obj T) :=
  pasteIso hp (B.inclusion.map T.hom)

theorem baseChangeIso_naturality {T U : BigFppfOver B S' hS'} (a : T ⟶ U) :
    Stacks.PicardFunctor.baseChangeMap B hX' hS' fb' a ≫
        (baseChangeIso B hX hX' hS hS' fb fb' p g hp U).hom =
      (baseChangeIso B hX hX' hS hS' fb fb' p g hp T).hom ≫
        Stacks.PicardFunctor.baseChangeMap B hX hS fb ((Over.map g).map a) :=
  pasteIso_naturality hp (B.inclusion.map T.hom) (B.inclusion.map U.hom)
    (B.inclusion.map a.left) (by rw [← Functor.map_comp]; exact congrArg _ (Over.w a))

/-- Isomorphic schemes have equivalent Picard groups. -/
def picardEquivOfIso {A A' : Scheme.{u}} (e : A ≅ A') :
    Stacks.Picard.ofScheme A ≃ Stacks.Picard.ofScheme A' where
  toFun := Stacks.Picard.schemePullbackClass e.inv
  invFun := Stacks.Picard.schemePullbackClass e.hom
  left_inv x := by
    show Stacks.Picard.schemePullbackClass e.hom (Stacks.Picard.schemePullbackClass e.inv x) = x
    rw [Stacks.Picard.schemePullbackClass_comp, e.hom_inv_id]
    exact Stacks.Picard.schemePullbackClass_id _ x
  right_inv x := by
    show Stacks.Picard.schemePullbackClass e.inv (Stacks.Picard.schemePullbackClass e.hom x) = x
    rw [Stacks.Picard.schemePullbackClass_comp, e.inv_hom_id]
    exact Stacks.Picard.schemePullbackClass_id _ x

theorem picardEquivOfIso_naturality {A A' C C' : Scheme.{u}} (e : A ≅ A') (e' : C ≅ C')
    (u : A ⟶ C) (u' : A' ⟶ C') (h : e.hom ≫ u' = u ≫ e'.hom) (x : Stacks.Picard.ofScheme C) :
    Stacks.Picard.schemePullbackClass u' (picardEquivOfIso e' x) =
      picardEquivOfIso e (Stacks.Picard.schemePullbackClass u x) := by
  show Stacks.Picard.schemePullbackClass u' (Stacks.Picard.schemePullbackClass e'.inv x) =
    Stacks.Picard.schemePullbackClass e.inv (Stacks.Picard.schemePullbackClass u x)
  rw [Stacks.Picard.schemePullbackClass_comp, Stacks.Picard.schemePullbackClass_comp]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, h]
  simp

/-- The presheaves of Picard groups of `X'/S'` and of `X/S` restricted to `S'`-schemes agree. -/
def picardPresheafBaseChangeIso :
    picardPresheaf B hX' hS' fb' ≅ (Over.map g).op ⋙ picardPresheaf B hX hS fb :=
  NatIso.ofComponents
    (fun T =>
      { hom := TypeCat.ofHom (picardEquivOfIso
          (baseChangeIso B hX hX' hS hS' fb fb' p g hp T.unop))
        inv := TypeCat.ofHom (picardEquivOfIso
          (baseChangeIso B hX hX' hS hS' fb fb' p g hp T.unop)).symm
        hom_inv_id := by ext x; exact Equiv.symm_apply_apply _ x
        inv_hom_id := by ext x; exact Equiv.apply_symm_apply _ x })
    (by
      intro T U a
      ext x
      exact (picardEquivOfIso_naturality _ _ _ _
        (baseChangeIso_naturality B hX hX' hS hS' fb fb' p g hp a.unop).symm x).symm)

include hp in
/-- **Base change of the Picard functor** along a pullback square of the site. -/
theorem picardFunctor_baseChange_iso :
    Nonempty ((Over.map g).op ⋙ picardFunctor B hX hS fb ≅ picardFunctor B hX' hS' fb') := by
  have e1 : picardFunctor B hX' hS' fb' ≅
      sheafify (BigFppfOver.topology B S' hS') ((Over.map g).op ⋙ picardPresheaf B hX hS fb) :=
    (sheafification (BigFppfOver.topology B S' hS') _).mapIso
      (picardPresheafBaseChangeIso B hX hX' hS hS' fb fb' p g hp)
  exact ⟨((sheafifyWhiskerIso (BigFppfOver.topology B S' hS') (BigFppfOver.topology B S hS)
    (Over.map g) (picardPresheaf B hX hS fb)).symm ≪≫ e1.symm)⟩

end Geometry

end KLOS.MordellWeil.Jacobian

end
