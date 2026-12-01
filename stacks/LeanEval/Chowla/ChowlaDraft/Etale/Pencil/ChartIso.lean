module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroBase
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroUnique
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafGeneral
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StalkwiseCriterion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleAbelianBaseChange

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Pullback of extensions by zero, and base change of the Kummer sheaf

Auxiliary results for `nonempty_pullback_chart_iso` (`ULA.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

/-- The stalk of the derived inverse image `h⁻¹ K` at `x` vanishes when the stalk of `K` at `x ≫ h` does. -/
theorem isZero_derivedStalk_pullback {W X : Scheme.{u}} (h : W ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ W) (K : smallEtaleDerivedCategory X)
    (hK : IsZero ((smallEtaleDerivedStalkAb (x ≫ h)).obj K)) :
    IsZero ((smallEtaleDerivedStalkAb x).obj ((smallEtaleDerivedPullbackAb h).obj K)) := by
  refine isZero_of_forall_isZero_homology _ fun q => ?_
  have e1 := ((smallEtaleStalkAb x).mapDerivedCategoryHomologyIso q).app
    ((smallEtalePullbackAb h).mapDerivedCategory.obj K)
  have e2 := (smallEtaleStalkAb x).mapIso (((smallEtalePullbackAb h).mapDerivedCategoryHomologyIso q).app K)
  have e3 := (smallEtalePullbackStalkAbIso h x).app ((DerivedCategory.homologyFunctor _ q).obj K)
  have e4 := ((smallEtaleStalkAb (x ≫ h)).mapDerivedCategoryHomologyIso q).app K
  have h4 : IsZero ((DerivedCategory.homologyFunctor Ab.{u + 1} q).obj
      ((smallEtaleDerivedStalkAb (x ≫ h)).obj K)) := Functor.map_isZero _ hK
  exact h4.of_iso (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4.symm)

/-- **Pullback of an extension by zero** along a pullback square of an open immersion `j` with a morphism
`h`: `h⁻¹ K` is the extension by zero along `p : T → W` of `q⁻¹ L`. -/
theorem isExtensionByZero_pullback {U X W T : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (h : W ⟶ X)
    (p : T ⟶ W) [IsOpenImmersion p] (q : T ⟶ U) (sq : IsPullback q p j h)
    {K : smallEtaleDerivedCategory X} {L : smallEtaleDerivedCategory U} (hK : IsExtensionByZero j K L) :
    IsExtensionByZero p ((smallEtaleDerivedPullbackAb h).obj K) ((smallEtaleDerivedPullbackAb q).obj L) where
  iso := by
    obtain ⟨e⟩ := hK.iso
    exact ⟨((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso p h)).app K) ≪≫
      eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj K) sq.w.symm) ≪≫
      ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso q j)).app K).symm ≪≫
      (smallEtaleDerivedPullbackAb q).mapIso e⟩
  stalk_zero x hx := by
    refine isZero_derivedStalk_pullback h x K (hK.stalk_zero (x ≫ h) fun p0 ⟨u, hu⟩ => ?_)
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := h) u (x.base p0)
      (by rw [hu]; rfl)
    refine hx p0 ⟨sq.isoPullback.inv.base z, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]
    exact hz

section Sqrt

open ChowlaDraft.QuadraticCover

lemma appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := rfl

/-- The morphism `S ⟶ Spec R` attached to a ring map `R ⟶ Γ(S, ⊤)`. -/
def homOfHom {R : Type u} [CommRing R] (S : Scheme.{u}) (φ : R →+* Γ(S, ⊤)) : S ⟶ Spec (.of R) :=
  S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

@[simp] lemma appTop_homOfHom {R : Type u} [CommRing R] (S : Scheme.{u}) (φ : R →+* Γ(S, ⊤)) (r : R) :
    (homOfHom S φ).appTop ((Scheme.ΓSpecIso (.of R)).inv r) = φ r := by
  have h1 : (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
      (Scheme.ΓSpecIso (.of Γ(S, ⊤))).inv (φ r) :=
    (congrArg (fun F => F r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm
  rw [homOfHom, appTop_comp_apply, h1, Scheme.toSpecΓ_appTop]
  exact congrArg (fun F => F (φ r)) (Scheme.ΓSpecIso (.of Γ(S, ⊤))).inv_hom_id

lemma hom_ext_appTop_toSpec {R : Type u} [CommRing R] {S : Scheme.{u}} {f g : S ⟶ Spec (.of R)}
    (h : ∀ r, f.appTop ((Scheme.ΓSpecIso (.of R)).inv r) = g.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) :
    f = g := by
  apply ext_to_Spec
  ext r
  exact h r

/-- The ring map `A ⟶ Γ(S, ⊤)` of a morphism `S ⟶ Spec A`. -/
def specHom {A : Type u} [CommRing A] {S : Scheme.{u}} (g : S ⟶ Spec (.of A)) : A →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom

lemma homOfHom_specHom {A : Type u} [CommRing A] {S : Scheme.{u}} (g : S ⟶ Spec (.of A)) :
    homOfHom S (specHom g) = g :=
  hom_ext_appTop_toSpec fun r => by rw [appTop_homOfHom]; rfl

variable {A : Type u} [CommRing A] (a : A) {S : Scheme.{u}}

lemma coverHom_appTop (r : A) : (coverHom a).appTop ((Scheme.ΓSpecIso (.of A)).inv r) =
    (Scheme.ΓSpecIso (.of (QuadraticCover.Ring a))).inv (algebraMap A _ r) :=
  (congrArg (fun F => F r) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap A (QuadraticCover.Ring a))))).symm

/-- A square root `s` of `g^* a` on `S` gives a lift `S ⟶ Spec A[Y]/(Y² - a)` of `g`. -/
def sqrtHom (g : S ⟶ Spec (.of A)) (s : Γ(S, ⊤)) (hs : s ^ 2 = specHom g a) :
    S ⟶ Spec (.of (QuadraticCover.Ring a)) :=
  homOfHom S (AdjoinRoot.lift (specHom g) s (by simp [poly, hs]))

lemma sqrtHom_coverHom (g : S ⟶ Spec (.of A)) (s : Γ(S, ⊤)) (hs : s ^ 2 = specHom g a) :
    sqrtHom a g s hs ≫ coverHom a = g := by
  refine hom_ext_appTop_toSpec fun r => ?_
  rw [appTop_comp_apply, coverHom_appTop, sqrtHom, appTop_homOfHom]
  erw [AdjoinRoot.lift_of]
  rfl

lemma appTop_sqrtHom_root (g : S ⟶ Spec (.of A)) (s : Γ(S, ⊤)) (hs : s ^ 2 = specHom g a) :
    (sqrtHom a g s hs).appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly a))) = s := by
  rw [sqrtHom, appTop_homOfHom, AdjoinRoot.lift_root]

lemma hom_ext_sqrt {f g : S ⟶ Spec (.of (QuadraticCover.Ring a))} (h1 : f ≫ coverHom a = g ≫ coverHom a)
    (h2 : f.appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly a))) =
      g.appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly a)))) : f = g := by
  refine hom_ext_appTop_toSpec fun r => ?_
  have key : ((Scheme.ΓSpecIso _).inv ≫ f.appTop).hom = ((Scheme.ΓSpecIso _).inv ≫ g.appTop).hom := by
    refine AdjoinRoot.ringHom_ext ?_ h2
    ext x
    have := congrArg (fun m => m.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) h1
    simp only [appTop_comp_apply] at this
    rw [coverHom_appTop] at this
    exact this
  exact congrArg (fun F => F r) key

/-- The section `Y` of `S` pulled back from the root `Y ∈ A[Y]/(Y² - a)`. -/
abbrev rootSec (f : S ⟶ Spec (.of (QuadraticCover.Ring a))) : Γ(S, ⊤) :=
  f.appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly a)))

lemma rootSec_sq {g : S ⟶ Spec (.of A)} (f : S ⟶ Spec (.of (QuadraticCover.Ring a)))
    (hf : f ≫ coverHom a = g) : rootSec a f ^ 2 = specHom g a := by
  have hr : rootSec a f ^ 2 = f.appTop ((Scheme.ΓSpecIso _).inv ((AdjoinRoot.root (poly a)) ^ 2)) := by
    simp only [rootSec, map_pow]
  rw [hr, QuadraticCover.root_sq, ← coverHom_appTop, ← appTop_comp_apply, hf]
  rfl

variable {B : Type u} [CommRing B] (b : B) {T : Scheme.{u}} (qq : T ⟶ Spec (.of A))
  (ee : T ⟶ Spec (.of B))

lemma sqrtPhi_aux (u : Γ(T, ⊤)ˣ) (h : specHom qq a = (u : Γ(T, ⊤)) ^ 2 * specHom ee b) :
    ((pullback.snd (coverHom b) ee).appTop (u : Γ(T, ⊤)) * rootSec b (pullback.fst (coverHom b) ee)) ^ 2 =
      specHom (pullback.snd (coverHom b) ee ≫ qq) a := by
  rw [mul_pow, rootSec_sq b _ (pullback.condition (f := coverHom b) (g := ee)), ← map_pow]
  have : specHom (pullback.snd (coverHom b) ee ≫ qq) a =
      (pullback.snd (coverHom b) ee).appTop (specHom qq a) := rfl
  rw [this, h, map_mul]
  rfl

/-- The map `T ×_{Spec B} Spec B[Y]/(Y² - b) ⟶ T ×_{Spec A} Spec A[Y]/(Y² - a)`, `Y ↦ u Y`, when
`a = u² b` on `T`. -/
def sqrtPhi (u : Γ(T, ⊤)ˣ) (h : specHom qq a = (u : Γ(T, ⊤)) ^ 2 * specHom ee b) :
    pullback (coverHom b) ee ⟶ pullback (coverHom a) qq :=
  pullback.lift (sqrtHom a (pullback.snd _ _ ≫ qq) _ (sqrtPhi_aux a b qq ee u h)) (pullback.snd _ _)
    (sqrtHom_coverHom a _ _ _)

@[reassoc (attr := simp)] lemma sqrtPhi_snd (u : Γ(T, ⊤)ˣ) (h : specHom qq a = (u : Γ(T, ⊤)) ^ 2 * specHom ee b) :
    sqrtPhi a b qq ee u h ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

lemma sqrtPhi_comp (u u' : Γ(T, ⊤)ˣ) (h : specHom qq a = (u : Γ(T, ⊤)) ^ 2 * specHom ee b)
    (h' : specHom ee b = (u' : Γ(T, ⊤)) ^ 2 * specHom qq a) (hu : (u' : Γ(T, ⊤)) * u = 1) :
    sqrtPhi a b qq ee u h ≫ sqrtPhi b a ee qq u' h' = 𝟙 _ := by
  apply pullback.hom_ext
  · apply hom_ext_sqrt
    · simp only [Category.assoc, Category.id_comp]
      rw [pullback.condition]
      simp
    · simp only [Category.assoc, Category.id_comp]
      have e1 : sqrtPhi a b qq ee u h ≫ pullback.fst (coverHom a) qq =
          sqrtHom a (pullback.snd _ _ ≫ qq) _ (sqrtPhi_aux a b qq ee u h) := pullback.lift_fst _ _ _
      have e2 : sqrtPhi b a ee qq u' h' ≫ pullback.fst (coverHom b) ee =
          sqrtHom b (pullback.snd _ _ ≫ ee) _ (sqrtPhi_aux b a ee qq u' h') :=
        pullback.lift_fst _ _ _
      rw [e2, appTop_comp_apply, appTop_sqrtHom_root, map_mul,
        ← appTop_comp_apply, sqrtPhi_snd, ← appTop_comp_apply, e1, appTop_sqrtHom_root, ← mul_assoc,
        ← map_mul, hu, map_one, one_mul]
  · simp

/-- The isomorphism `T ×_{Spec B} Spec B[Y]/(Y² - b) ≅ T ×_{Spec A} Spec A[Y]/(Y² - a)` of double covers of
`T`, when `a = u² b` on `T`. -/
def sqrtIso (u : Γ(T, ⊤)ˣ) (h : specHom qq a = (u : Γ(T, ⊤)) ^ 2 * specHom ee b) :
    pullback (coverHom b) ee ≅ pullback (coverHom a) qq :=
  have h' : specHom ee b = ((u⁻¹ : Γ(T, ⊤)ˣ) : Γ(T, ⊤)) ^ 2 * specHom qq a := by
    rw [h, ← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel]; simp
  { hom := sqrtPhi a b qq ee u h
    inv := sqrtPhi b a ee qq u⁻¹ h'
    hom_inv_id := sqrtPhi_comp a b qq ee u u⁻¹ h h' (by simp)
    inv_hom_id := sqrtPhi_comp b a ee qq u⁻¹ u h' h (by simp) }

@[simp] lemma sqrtIso_hom_snd (u : Γ(T, ⊤)ˣ) (h : specHom qq a = (u : Γ(T, ⊤)) ^ 2 * specHom ee b) :
    (sqrtIso a b qq ee u h).hom ≫ pullback.snd _ _ = pullback.snd _ _ := sqrtPhi_snd _ _ _ _ _ h

end Sqrt

section KummerBaseChange

open ChowlaAndTwinPrimeOverFqT

/-- **Base change of the Kummer sheaf, up to squares.** If `qq : T → Spec A` and `ee : T → Spec B` and
`qq^* a = u² · ee^* b` for a unit `u` of `Γ(T, ⊤)`, then `qq⁻¹ L_a ≅ ee⁻¹ L_b` (`L_a = kummerSheafN N a`). -/
theorem nonempty_inverseImage_kummerSheafN_iso (N : ℕ) {A B : Type u} [CommRing A] [CommRing B]
    (a : A) (b : B) {T : Scheme.{u}} (qq : T ⟶ Spec (.of A)) (ee : T ⟶ Spec (.of B)) (u : Γ(T, ⊤)ˣ)
    (h : specHom qq a = (u : Γ(T, ⊤)) ^ 2 * specHom ee b) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod N) qq).obj (kummerSheafN N a) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod N) ee).obj (kummerSheafN N b)) := by
  obtain ⟨e1⟩ := KummerBridge.nonempty_inverseImage_cokernel_unit_iso (ZMod N) (QuadraticCover.coverHom a) qq
    (pullback.fst (QuadraticCover.coverHom a) qq) (pullback.snd (QuadraticCover.coverHom a) qq) (IsPullback.of_hasPullback _ _)
    (constSheafN N (Spec (.of A)))
  obtain ⟨e2⟩ := KummerBridge.nonempty_inverseImage_cokernel_unit_iso (ZMod N) (QuadraticCover.coverHom b) ee
    (pullback.fst (QuadraticCover.coverHom b) ee) (pullback.snd (QuadraticCover.coverHom b) ee) (IsPullback.of_hasPullback _ _)
    (constSheafN N (Spec (.of B)))
  let c : (etaleModuleInverseImage.{u, 0} (ZMod N) qq).obj (constSheafN N (Spec (.of A))) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod N) ee).obj (constSheafN N (Spec (.of B))) :=
    (etaleModuleInverseImageConstantIso.{u, 0} (ZMod N) qq).app _ ≪≫
      ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod N) ee).app _).symm
  let e3 := Limits.cokernel.mapIso _ _ c
    ((etaleModuleInverseImage.{u, 0} (ZMod N) (pullback.snd (QuadraticCover.coverHom a) qq) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod N) (pullback.snd (QuadraticCover.coverHom a) qq)).mapIso c)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) (pullback.snd (QuadraticCover.coverHom a) qq)).unit.naturality c.hom).symm
  have : IsIso (sqrtIso a b qq ee u h).hom := inferInstance
  let e4 := KummerBridge.cokernelUnitIsoOfIsIso N (pullback.snd (QuadraticCover.coverHom a) qq) (sqrtIso a b qq ee u h).hom
    (pullback.snd (QuadraticCover.coverHom b) ee) (sqrtIso_hom_snd a b qq ee u h).symm
    ((etaleModuleInverseImage.{u, 0} (ZMod N) ee).obj (constSheafN N (Spec (.of B))))
  exact ⟨e1 ≪≫ e3 ≪≫ e4 ≪≫ e2.symm⟩

end KummerBaseChange
/-- The quadratic Kummer sheaf `L = coker (Λ ⟶ cover_* Λ)` of `Y² = G` on `Spec A` (`Λ = ℤ/ℓ`), as a
complex concentrated in degree `0` (`ChowlaAndTwinPrimeOverFqT.kummerSheafN`). -/
noncomputable def kummerSheafComplex {A : Type u} [CommRing A] (G : A) (ℓ : ℕ) :
    smallEtaleDerivedCategory (Spec (CommRingCat.of A)) :=
  (DerivedCategory.singleFunctor _ 0).obj
    ((etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of A))).obj
      (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ G))

/-- `IsExtensionByZero` is invariant under isomorphism of the sheaf on `U`. -/
theorem IsExtensionByZero.congr_right {U X : Scheme.{u}} {j : U ⟶ X} [IsOpenImmersion j]
    {K : smallEtaleDerivedCategory X} {L L' : smallEtaleDerivedCategory U} (h : IsExtensionByZero j K L)
    (e : L ≅ L') : IsExtensionByZero j K L' where
  iso := by obtain ⟨e0⟩ := h.iso; exact ⟨e0 ≪≫ e⟩
  stalk_zero := h.stalk_zero

/-- Base change of the Kummer sheaf complex up to squares (`nonempty_inverseImage_kummerSheafN_iso` on
`D(T_ét)`). -/
theorem nonempty_pullback_kummerSheafComplex_iso (ℓ : ℕ) {A B : Type u} [CommRing A] [CommRing B]
    (a : A) (b : B) {T : Scheme.{u}} (qq : T ⟶ Spec (.of A)) (ee : T ⟶ Spec (.of B)) (u : Γ(T, ⊤)ˣ)
    (h : specHom qq a = (u : Γ(T, ⊤)) ^ 2 * specHom ee b) :
    Nonempty ((smallEtaleDerivedPullbackAb qq).obj (kummerSheafComplex a ℓ) ≅
      (smallEtaleDerivedPullbackAb ee).obj (kummerSheafComplex b ℓ)) := by
  obtain ⟨e⟩ := nonempty_inverseImage_kummerSheafN_iso ℓ a b qq ee u h
  refine ⟨((smallEtalePullbackAb qq).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((etaleModuleForgetPullbackAbIso (ZMod ℓ) qq).app _ ≪≫ (etaleModuleForgetAb (ZMod ℓ) T).mapIso e ≪≫
        ((etaleModuleForgetPullbackAbIso (ZMod ℓ) ee).app _).symm) ≪≫
    (((smallEtalePullbackAb ee).mapDerivedCategorySingleFunctor 0).app _).symm⟩

end ChowlaDraft.Pencil

end
