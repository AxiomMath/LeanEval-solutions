module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ExtensionByZeroOplaxMonoidal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoUnbounded
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Transport lemmas for `Kummer.Hc`

* `Hc_iso_of_compactification`: `H^i_c(U_G, L_G)` can be computed with any compactification
  (Stacks Tag 0F7I).
* `Hc_iso_of_algEquiv`: an isomorphism of `k`-algebras `k[x][1/G] ≃ k[y][1/G']` carrying `G` to
  `G'` times a square of a unit induces `Hc G i ≅ Hc G' i`.
* `Hc_iso_of_aut`, `Hc_iso_smul`: change of variables and scaling by a unit.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace Kummer

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (G : MvPolynomial (Fin n) k)

attribute [local instance] HasDerivedCategory.standard

/-- **Independence of the compactification** (Stacks 0F7I): `H^i_c(U_G, L_G)` computed through any
compactification `j` of `U_G` over `Spec k` is isomorphic to `Hc`. -/
def HcIsoOfCompactification (hk : ringChar k ≠ 2) (i : ℤ)
    (j : CompactificationOf (Over.mk (toSpec G))) :
    (compactlySupportedCohomologyGroup k (toSpec G) j (ZMod ℓ) i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (kummerSheaf k ℓ G hk)) ≅ Hc k ℓ G hk i :=
  let hK : isTorsionPlus.{u, 0} (ZMod ℓ) (U k G)
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (kummerSheaf k ℓ G hk)) :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ (Fact.out : ℓ.Prime).pos
      (ZMod.natCast_self ℓ) _
  let e := (derivedLowerShriekCompactificationIso (toSpec G) j (compactification k G) (ZMod ℓ)).app
    ⟨_, hK⟩
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).mapIso
    ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso e)


/-! ### Transport of the Kummer sheaf along an isomorphism -/

section SheafTransport

open KummerBridge QuadraticCover

/-- Square classes at the level of cokernels of units: for `G'' = G u²` the cokernels of the
adjunction units of the double covers `y² = G` and `y² = G''` are isomorphic. -/
def cokernelUnitCoverSqIso (N : ℕ) {A : Type u} [CommRing A] {G : A} (u : Aˣ) {G'' : A}
    (hGG : G'' = G * (u : A) ^ 2) (K : EtaleModules.{u, 0} (ZMod N) (Spec (.of A))) :
    Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) (coverHom G)).unit.app K) ≅
      Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod N) (coverHom G'')).unit.app K) :=
  let φ := sqAlgEquiv (G := G) u G'' hGG
  let e : Spec (.of (QuadraticCover.Ring G'')) ⟶ Spec (.of (QuadraticCover.Ring G)) :=
    Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom)
  haveI : IsIso e := inferInstanceAs
    (IsIso (Spec.map (RingEquiv.toCommRingCatIso φ.toRingEquiv).hom))
  cokernelUnitIsoOfIsIso N (coverHom G) e (coverHom G'') (by
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact (φ.commutes a).symm) K


/-- The scheme isomorphism `U_{G'} ⟶ U_G` induced by an algebra isomorphism `k[x][1/G] ≃ k[y][1/G']`. -/
def specIso {m : ℕ} {G' : MvPolynomial (Fin m) k}
    (e : PrincipalOpenRing k n G ≃ₐ[k] PrincipalOpenRing k m G') : U k G' ⟶ U k G :=
  Spec.map (CommRingCat.ofHom (e : PrincipalOpenRing k n G →+* PrincipalOpenRing k m G'))

/-- The morphism of spectra `specIso G e` induced by a `k`-algebra equivalence of principal open rings is an isomorphism. -/
instance isIso_specIso {m : ℕ} {G' : MvPolynomial (Fin m) k}
    (e : PrincipalOpenRing k n G ≃ₐ[k] PrincipalOpenRing k m G') : IsIso (specIso G e) :=
  inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso e.toRingEquiv).hom))

/-- **Inverse image of the Kummer sheaf along a `k`-algebra map**: if `φ : k[x][1/G] → k[y][1/G']`
carries `G` to `G'` times a square of a unit, then `(Spec φ)⁻¹ L_G ≅ L_{G'}`. -/
theorem nonempty_inverseImage_kummerSheaf_iso_of_hom {m : ℕ} (G' : MvPolynomial (Fin m) k)
    (hk : ringChar k ≠ 2) (φ : PrincipalOpenRing k n G →+* PrincipalOpenRing k m G')
    (u : (PrincipalOpenRing k m G')ˣ)
    (he : φ (algebraMap _ _ G) = algebraMap _ _ G' * (u : PrincipalOpenRing k m G') ^ 2) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
      (Spec.map (CommRingCat.ofHom φ))).obj (kummerSheaf k ℓ G hk) ≅ kummerSheaf k ℓ G' hk) := by
  let g0 := algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G
  obtain ⟨g', hg'⟩ := exists_isPullback_coverHom (G := g0) φ
  obtain ⟨e₁⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ) (coverHom g0)
    (Spec.map (CommRingCat.ofHom φ)) g'
    (coverHom (φ g0)) hg' (constSheaf ℓ (U k G))
  let e₂ : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (Spec.map (CommRingCat.ofHom φ))).obj
      (constSheaf ℓ (U k G)) ≅ constSheaf ℓ (U k G') :=
    (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) (Spec.map (CommRingCat.ofHom φ))).app _
  let e₃ := e₁ ≪≫ Limits.cokernel.mapIso _ _ e₂
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (coverHom (φ g0)) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod ℓ) (coverHom (φ g0))).mapIso e₂)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (coverHom (φ g0))).unit.naturality
      e₂.hom).symm
  exact ⟨e₃ ≪≫ (cokernelUnitCoverSqIso ℓ (G := algebraMap _ _ G') u he (constSheaf ℓ (U k G'))).symm⟩

/-- **The Kummer sheaf is transported by an isomorphism** carrying `G` to `G'` times a square of a
unit: the inverse image of `L_G` along `U_{G'} ≅ U_G` is `L_{G'}`. -/
theorem nonempty_inverseImage_kummerSheaf_iso {m : ℕ} (G' : MvPolynomial (Fin m) k)
    (hk : ringChar k ≠ 2) (e : PrincipalOpenRing k n G ≃ₐ[k] PrincipalOpenRing k m G')
    (u : (PrincipalOpenRing k m G')ˣ)
    (he : e (algebraMap _ _ G) = algebraMap _ _ G' * (u : PrincipalOpenRing k m G') ^ 2) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (specIso G e)).obj
      (kummerSheaf k ℓ G hk) ≅ kummerSheaf k ℓ G' hk) :=
  by
  have := nonempty_inverseImage_kummerSheaf_iso_of_hom ℓ G G' hk
    (RingHomClass.toRingHom e) u he
  exact this

end SheafTransport


/-! ### Compactly supported cohomology is invariant under isomorphism -/

section Iso

open KummerBridge

/-- Extension by zero along an isomorphism undoes inverse image: `σ_! σ⁻¹ F ≅ F`. -/
def extensionByZeroInverseImageIso {X X' : Scheme.{u}} (σ : X' ⟶ X) [IsIso σ] (N : ℕ)
    (F : EtaleModules.{u, 0} (ZMod N) X) :
    (etaleModuleExtensionByZero.{u, 0} (ZMod N) σ).obj
      ((etaleModuleInverseImage.{u, 0} (ZMod N) σ).obj F) ≅ F := by
  let adj := etaleModuleExtensionByZeroInverseImageAdj.{u} (ZMod N) σ
  let adj0 := etaleModuleInverseImageAdj.{u, 0} (ZMod N) σ
  haveI : ∀ K, IsIso (adj0.unit.app K) := fun K =>
    isIso_unit_etaleModuleInverseImageAdj_of_isIso (Λ := ZMod N) σ K
  haveI : IsIso adj0.unit := NatIso.isIso_of_isIso_app _
  haveI : (etaleModuleInverseImage.{u, 0} (ZMod N) σ).Full := adj0.fullyFaithfulLOfIsIsoUnit.full
  haveI : (etaleModuleInverseImage.{u, 0} (ZMod N) σ).Faithful :=
    adj0.fullyFaithfulLOfIsIsoUnit.faithful
  exact asIso (adj.counit.app F)


attribute [local instance] HasDerivedCategory.standard in
/-- **`H^i_c` is invariant under isomorphism of `k`-schemes** (with sheaf transport): if
`σ : X' ≅ X` is an isomorphism over `Spec k` and `F' ≅ σ⁻¹ F`, then `H^i_c(X, F) ≅ H^i_c(X', F')`
for sheaves of `ZMod ℓ`-modules, computed through arbitrary compactifications.  Uses Stacks 0F7I
(independence of the compactification) and `R(j ∘ σ)_! = Rj_! ∘ Rσ_!`. -/
theorem nonempty_compactlySupportedCohomologyGroup_iso_of_iso (ℓ : ℕ) (hℓ : 0 < ℓ)
    {X X' : Scheme.{u}} (σ : X' ⟶ X) [IsIso σ] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] (f' : X' ⟶ Spec (.of k)) (hf : σ ≫ f = f')
    [LocallyOfFiniteType f'] [QuasiCompact f'] [IsSeparated f']
    (j : CompactificationOf (Over.mk f)) (j' : CompactificationOf (Over.mk f'))
    (F : EtaleModules.{u, 0} (ZMod ℓ) X) (F' : EtaleModules.{u, 0} (ZMod ℓ) X')
    (hF : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) σ).obj F ≅ F') (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup k f j (ZMod ℓ) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≅
      (compactlySupportedCohomologyGroup k f' j' (ZMod ℓ) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F')) := by
  subst hf
  let hK : isTorsionPlus.{u, 0} (ZMod ℓ) X' ((DerivedCategory.Plus.singleFunctor _ 0).obj F') :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ hℓ (ZMod.natCast_self ℓ) _
  have e₁ := (derivedLowerShriekCompactificationIso (σ ≫ f) j' (j.restrictOpen σ) (ZMod ℓ)).app
    ⟨_, hK⟩
  have e₂ := (derivedLowerShriekRestrictOpenIso.{u, 0} (ZMod ℓ) j σ).app
    ((DerivedCategory.Plus.singleFunctor _ 0).obj F')
  have e₃ : (DerivedCategory.Plus.singleFunctor _ 0).obj F ≅
      (etaleModuleDerivedExtensionByZero.{u, 0} (ZMod ℓ) σ).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F') :=
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso
      ((extensionByZeroInverseImageIso σ ℓ F).symm ≪≫
        (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) σ).mapIso hF) ≪≫
    ((Stacks.EtaleCohomology.singleFunctorCompRightDerivedFunctorPlusIso
      (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) σ)).app F').symm
  exact ⟨(DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).mapIso
    ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso
      ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).mapIso e₃ ≪≫ e₂.symm ≪≫ e₁.symm))⟩

end Iso

/-- Transport along an isomorphism of principal opens carrying `G` to `G'` times a square of a
unit (Stacks 0F7I plus functoriality of `H^i_c` for isomorphisms of `k`-schemes).  -/
theorem Hc_nonempty_iso_of_algEquiv {m : ℕ} (G' : MvPolynomial (Fin m) k) (hk : ringChar k ≠ 2)
    (e : PrincipalOpenRing k n G ≃ₐ[k] PrincipalOpenRing k m G')
    (u : (PrincipalOpenRing k m G')ˣ)
    (he : e (algebraMap _ _ G) = algebraMap _ _ G' * (u : PrincipalOpenRing k m G') ^ 2)
    (i : ℤ) : Nonempty (Hc k ℓ G hk i ≅ Hc k ℓ G' hk i) := by
  have hf : specIso G e ≫ toSpec G = toSpec G' := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact e.commutes a
  obtain ⟨F⟩ := nonempty_inverseImage_kummerSheaf_iso ℓ G G' hk e u he
  obtain ⟨iso⟩ := nonempty_compactlySupportedCohomologyGroup_iso_of_iso ℓ
    (Fact.out : ℓ.Prime).pos (specIso G e) (toSpec G) (toSpec G') hf (compactification k G)
    (compactification k G') (kummerSheaf k ℓ G hk) (kummerSheaf k ℓ G' hk) F i
  exact ⟨iso⟩

/-- Change of variables: an automorphism of the polynomial ring. -/
theorem Hc_nonempty_iso_of_aut (hk : ringChar k ≠ 2)
    (φ : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) (i : ℤ) :
    Nonempty (Hc k ℓ G hk i ≅ Hc k ℓ (φ G) hk i) := by
  have H : Submonoid.map φ (Submonoid.powers G) = Submonoid.powers (φ G) := by
    simp [Submonoid.map_powers]
  refine Hc_nonempty_iso_of_algEquiv ℓ G (φ G) hk
    (IsLocalization.algEquivOfAlgEquiv (PrincipalOpenRing k n G) (PrincipalOpenRing k n (φ G))
      φ H) 1 ?_ i
  have := IsLocalization.algEquivOfAlgEquiv_eq (S := PrincipalOpenRing k n G)
    (Q := PrincipalOpenRing k n (φ G)) (h := φ) H G
  simpa using this

/-- Scaling by a nonzero constant that is a square (e.g. any unit if `k` is algebraically
closed). -/
theorem Hc_nonempty_iso_smul (hk : ringChar k ≠ 2) (c : k) (hc : IsSquare c) (hc0 : c ≠ 0)
    (i : ℤ) : Nonempty (Hc k ℓ G hk i ≅ Hc k ℓ (c • G) hk i) := by
  obtain ⟨d, rfl⟩ := hc
  have hd : d ≠ 0 := by rintro rfl; simp at hc0
  have hdd : d * d ≠ 0 := hc0
  have hass : Associated G ((d * d) • G) := by
    refine ⟨Units.map (algebraMap k (MvPolynomial (Fin n) k)).toMonoidHom
      (Units.mk0 (d * d) hdd), ?_⟩
    simp [MvPolynomial.smul_eq_C_mul, mul_comm]
  haveI : IsLocalization.Away ((d * d) • G) (PrincipalOpenRing k n G) :=
    IsLocalization.Away.of_associated hass
  let eR : PrincipalOpenRing k n G ≃ₐ[MvPolynomial (Fin n) k] PrincipalOpenRing k n ((d * d) • G) :=
    IsLocalization.algEquiv (Submonoid.powers ((d * d) • G)) _ _
  let e : PrincipalOpenRing k n G ≃ₐ[k] PrincipalOpenRing k n ((d * d) • G) :=
    eR.restrictScalars k
  refine Hc_nonempty_iso_of_algEquiv ℓ G _ hk e
    (Units.map (algebraMap k _).toMonoidHom (Units.mk0 d⁻¹ (by simp [hd]))) ?_ i
  have h1 : e (algebraMap _ _ G) = algebraMap _ _ G := eR.commutes G
  rw [h1]
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mk0]
  have h2 : algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n ((d * d) • G)) ((d * d) • G)
      = algebraMap k _ (d * d) * algebraMap _ _ G := by
    have h0 : ((d * d) • G) = algebraMap k _ (d * d) * G := Algebra.smul_def _ _
    calc _ = algebraMap (MvPolynomial (Fin n) k) _ (algebraMap k _ (d * d) * G) :=
          congrArg _ h0
      _ = _ := by rw [map_mul, ← IsScalarTower.algebraMap_apply]
  rw [h2]
  have hu : (algebraMap k (PrincipalOpenRing k n ((d * d) • G)) d⁻¹) * algebraMap k _ d = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  simp only [map_mul, pow_two] at *
  linear_combination (-(algebraMap (MvPolynomial (Fin n) k)
    (PrincipalOpenRing k n ((d * d) • G)) G *
    (1 + algebraMap k (PrincipalOpenRing k n ((d * d) • G)) d⁻¹ *
      algebraMap k (PrincipalOpenRing k n ((d * d) • G)) d))) * hu

end Kummer
end ChowlaDraft
