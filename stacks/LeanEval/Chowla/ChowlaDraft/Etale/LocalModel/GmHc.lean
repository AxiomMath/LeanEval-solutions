module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.OpenClosedExcision
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.SepClosedConst
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportCurveFiniteness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportFinitenessAlgClosed
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineConstantCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineUnitCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSchemeIsoTransport

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `H^i_c(𝔾_m, Λ)`

`H^i_c(𝔾_m, Λ) = Λ` for `i = 1, 2` and `0` otherwise, `k` algebraically closed.

Proof: `𝔾_m = 𝔸¹ ∖ {0}`; the open-closed long exact sequence
(`ChowlaDraft.nonempty_Hc_iso_openClosed`) with `H^*_c(𝔸¹, Λ) = Λ[-2]`
(`Stacks.EtaleCohomology.subsingleton_compactSupportSheafCohomology_unitSheaf_affineLine`)
and `H^*_c(pt, Λ) = Λ[0]`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.ArtinSchreier

namespace ChowlaDraft
namespace GmHc

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Short name: `H^i_c(X, single F)` for `f : X ⟶ Spec k` with compactification `jc`. -/
abbrev Hc {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f] (jc : CompactificationOf (Over.mk f)) (i : ℤ)
    (F : EtaleModules.{u, 0} (ZMod ℓ) X) : ModuleCat.{u + 1} (ZMod ℓ) :=
  (compactlySupportedCohomologyGroup.{u, 0} k f jc (ZMod ℓ) i).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj F)

/-- The affine line `Spec k[x]` (as the spectrum of `MvPolynomial (Fin 1) k`). -/
abbrev A1 : Scheme.{u} := Spec (.of (MvPolynomial (Fin 1) k))

/-- Inverse image of the constant sheaf is the constant sheaf. -/
def inverseImageConstSheafIso {X Y : Scheme.{u}} (g : Y ⟶ X) :
    (etaleModuleInverseImage.{u, 0} (ZMod ℓ) g).obj (Kummer.constSheaf ℓ X) ≅
      Kummer.constSheaf ℓ Y :=
  (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) g).app _

/-- `Hc` is functorial in isomorphisms of coefficient sheaves. -/
def HcIso {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f] (jc : CompactificationOf (Over.mk f)) (i : ℤ)
    {F G : EtaleModules.{u, 0} (ZMod ℓ) X} (e : F ≅ G) : Hc k ℓ f jc i F ≅ Hc k ℓ f jc i G :=
  (compactlySupportedCohomologyGroup.{u, 0} k f jc (ZMod ℓ) i).mapIso
    ((DerivedCategory.Plus.singleFunctor _ 0).mapIso e)

/-- Transport of compactly supported cohomology along an isomorphism `φ : Y ⟶ X` of `k`-schemes: `H_c(Y) ≅ H_c(X)` for compactifications. -/
def HcIsoOfIsIso {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f] (jX : CompactificationOf (Over.mk f)) (φ : Y ⟶ X) [IsIso φ]
    (fY : Y ⟶ Spec (.of k)) (h : φ ≫ f = fY)
    [LocallyOfFiniteType fY] [QuasiCompact fY] [IsSeparated fY]
    (jY : CompactificationOf (Over.mk fY)) (H : EtaleModules.{u, 0} (ZMod ℓ) X) (i : ℤ) :
    Hc k ℓ fY jY i ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) φ).obj H) ≅ Hc k ℓ f jX i H := by
  subst h
  haveI : Fintype (ZMod ℓ) := ZMod.fintype ℓ
  let M := (DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} (ZMod ℓ) Y) 0).obj
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) φ).obj H)
  refine (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).mapIso ?_
  refine (etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso
    ((derivedLowerShriekCompactificationIso (φ ≫ f) jY (jX.restrictOpen φ) (ZMod ℓ)).app
      ⟨M, isTorsionPlus_of_finite (ZMod ℓ) _ M⟩) ≪≫ ?_
  refine (etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso
    ((derivedLowerShriekRestrictOpenIso (Λ := ZMod ℓ) jX φ).app M) ≪≫ ?_
  refine (etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso
    ((derivedLowerShriek f jX (ZMod ℓ)).mapIso ?_)
  refine ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
    (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) φ) 0).app _).symm ≪≫ ?_
  exact (DerivedCategory.Plus.singleFunctor _ 0).mapIso
    ((etaleModuleInverseImageExtensionByZeroIsoOfIsIso (ZMod ℓ) φ).app H)

open Polynomial in
/-- The iso `A1 ⟶ Spec k[X]`. -/
def alpha : A1 k ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv.toRingHom)

open Polynomial in
/-- The comparison map `alpha k` from the affine line (as `Spec k[x₀]` over `MvPolynomial (Fin 1) k`) to `Spec k[X]` is an isomorphism. -/
instance : IsIso (alpha k) := by
  unfold alpha
  haveI : IsIso (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv.toRingHom) :=
    (RingEquiv.toCommRingCatIso (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv).isIso_hom
  infer_instance

open Polynomial in
/-- `alpha k` is compatible with the structure maps to `Spec k`. -/
theorem alpha_comp : alpha k ≫ affineLineStructureMap k = specStructureMap k (MvPolynomial (Fin 1) k) := by
  unfold alpha affineLineStructureMap specStructureMap
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.commutes a

/-- The `Spec` of the identity-type algebra map `k → k` is an isomorphism of schemes. -/
instance : IsIso (Stacks.Frobenius.specAlgebraMap k k) := by
  have : Stacks.Frobenius.specAlgebraMap k k = 𝟙 _ := by
    unfold Stacks.Frobenius.specAlgebraMap
    rw [← Spec.map_id]
    congr 1
  rw [this]; infer_instance

open Polynomial Stacks.Frobenius in
/-- Comparison of `Hc` with Stacks' `compactSupportSheafCohomology` on `𝔸¹`. -/
def HcIsoCSSC [IsAlgClosed k]
    (j0 : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (jc : CompactificationOf (Over.mk (specStructureMap k (MvPolynomial (Fin 1) k)))) (i : ℤ) :
    Hc k ℓ _ jc i (Kummer.constSheaf ℓ (A1 k)) ≅
      (compactSupportSheafCohomology (ZMod ℓ) (affineLineStructureMap k) j0 k i).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of k[X])) ℓ) := by
  haveI : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  let f0 := affineLineStructureMap k
  let g := specAlgebraMap k k
  let X0' := pullback f0 g
  let ψ : A1 k ⟶ X0' := alpha k ≫ inv (pullback.fst f0 g)
  haveI : IsIso ψ := inferInstance
  have hg : g = 𝟙 _ := by
    unfold g Stacks.Frobenius.specAlgebraMap
    rw [← Spec.map_id]
    congr 1
  have hψ : ψ ≫ pullback.snd f0 g = specStructureMap k (MvPolynomial (Fin 1) k) := by
    have h1 := pullback.condition (f := f0) (g := g)
    have h2 : pullback.snd f0 g = pullback.fst f0 g ≫ f0 := by
      rw [hg] at h1 ⊢
      simpa using h1.symm
    simp only [ψ, h2, Category.assoc, IsIso.inv_hom_id_assoc]
    exact alpha_comp k
  let H := (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst f0 g)).obj
    (ExtensionTorsor.unitSheaf (X := Spec (.of k[X])) ℓ)
  let e : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) ψ).obj H ≅ Kummer.constSheaf ℓ (A1 k) :=
    (etaleModuleInverseImage.{u, 0} (ZMod ℓ) ψ).mapIso (inverseImageConstSheafIso ℓ (pullback.fst f0 g)) ≪≫
      inverseImageConstSheafIso ℓ ψ
  exact HcIso k ℓ _ jc i e.symm ≪≫
    HcIsoOfIsIso k ℓ (pullback.snd f0 g) (compactificationFieldBaseChange f0 j0 k) ψ _ hψ jc H i ≪≫
    (compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup (ZMod ℓ) f0 j0 k
      (ExtensionTorsor.unitSheaf (X := Spec (.of k[X])) ℓ) i).symm

/-- A `ZMod ℓ`-module with `ℓ` elements is `ZMod ℓ`. -/
theorem nonempty_iso_ulift_of_natCard_eq (M : ModuleCat.{u + 1} (ZMod ℓ)) (h : Nat.card M = ℓ) :
    Nonempty (M ≅ ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))) := by
  have hℓ : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  haveI : Finite M := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨x, hx⟩ : ∃ x : M, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Subsingleton M := ⟨fun a b => (hcon a).trans (hcon b).symm⟩
    have := Nat.card_unique (α := M)
    omega
  let L : ULift.{u + 1} (ZMod ℓ) →ₗ[ZMod ℓ] M :=
    { toFun := fun a => a.down • x
      map_add' := fun a b => add_smul _ _ _
      map_smul' := fun c a => by simp [mul_smul] }
  have hinj : Function.Injective L := fun a b hab => by
    exact ULift.ext (smul_left_injective (ZMod ℓ) hx hab)
  have hbij : Function.Bijective L := by
    refine hinj.bijective_of_nat_card_le ?_
    rw [h]; simp
  exact ⟨(LinearEquiv.ofBijective L hbij).symm.toModuleIso⟩

/-- **`H^i_c(𝔸¹, Λ)`**, the main statement, for `ℓ` invertible in the algebraically closed
field `k`. -/
theorem Hc_affineLine [IsAlgClosed k] [NeZero (ℓ : k)]
    (jc : CompactificationOf (Over.mk (specStructureMap k (MvPolynomial (Fin 1) k))))
    (i : ℤ) :
    (i = 2 → Nonempty (Hc k ℓ _ jc i (Kummer.constSheaf ℓ (A1 k)) ≅
        ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) ∧
    (i ≠ 2 → IsZero (Hc k ℓ _ jc i (Kummer.constSheaf ℓ (A1 k)))) := by
  haveI : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  obtain ⟨j0⟩ : Nonempty (CompactificationOf (Over.mk (affineLineStructureMap k))) :=
    IsCofiltered.nonempty
  have hℓ : IsUnit (ℓ : k) := (NeZero.ne (ℓ : k)).isUnit
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · subst hi
    have hc := natCard_compactSupportSheafCohomology_two_unitSheaf_affineLine k k hℓ j0
    obtain ⟨e⟩ := nonempty_iso_ulift_of_natCard_eq ℓ _ hc
    exact ⟨HcIsoCSSC k ℓ j0 jc 2 ≪≫ e⟩
  · have := subsingleton_compactSupportSheafCohomology_unitSheaf_affineLine k k hℓ j0 i hi
    exact (ModuleCat.isZero_of_subsingleton _).of_iso (HcIsoCSSC k ℓ j0 jc i)

/-- `H^i_c(Spec k, Λ)` for the trivial compactification `𝟙` of `𝟙`. -/
theorem Hc_point_ofProper [IsAlgClosed k] (i : ℤ) :
    (i = 0 → Nonempty (Hc k ℓ _ (CompactificationOf.ofProper (𝟙 (Spec (.of k)))) i
        (Kummer.constSheaf ℓ (Spec (.of k))) ≅
        ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) ∧
    (i ≠ 0 → IsZero (Hc k ℓ _ (CompactificationOf.ofProper (𝟙 (Spec (.of k)))) i
        (Kummer.constSheaf ℓ (Spec (.of k))))) := by
  haveI : IsSepClosed k := inferInstance
  haveI := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod ℓ) k
  let G := etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))
  let j := CompactificationOf.ofProper (𝟙 (Spec (.of k)))
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact ⟨fun h => absurd h hi.ne, fun _ =>
      isZero_compactlySupportedCohomologyGroup_single_of_neg k _ j (ZMod ℓ) _ i hi⟩
  · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    let e1 := compactlySupportedCohomologyGroupSingleIso.{u, 0} (ZMod ℓ) k (𝟙 (Spec (.of k))) j 0
      (Kummer.constSheaf ℓ (Spec (.of k)))
    refine ⟨e1 ≪≫ ?_⟩
    refine (G.rightDerivedZeroIsoSelf.app _) ≪≫ ?_
    refine G.mapIso ((etaleModuleExtensionByZeroIdIso (ZMod ℓ) (Spec (.of k))).app _) ≪≫ ?_
    exact constSheaf_globalSections_iso' k (ZMod ℓ) _
  · refine ⟨fun h => absurd h hi.ne', fun _ => ?_⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
    have hn : 0 < n := by exact_mod_cast hi
    exact (Functor.isZero_rightDerived_of_exact G _ n hn).of_iso
      (compactlySupportedCohomologyGroupSingleIso.{u, 0} (ZMod ℓ) k (𝟙 (Spec (.of k))) j n
        (Kummer.constSheaf ℓ (Spec (.of k))))

/-- `H^i_c(Spec k, Λ)` is `Λ` for `i = 0` and `0` otherwise
(`k` algebraically closed; independence of the compactification of `𝟙`, then the trivial
compactification, where `Rf_! = RΓ` and `Γ` is an exact equivalence). -/
theorem Hc_point [IsAlgClosed k] (jc : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))))
    (i : ℤ) :
    (i = 0 → Nonempty (Hc k ℓ _ jc i (Kummer.constSheaf ℓ (Spec (.of k))) ≅
        ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) ∧
    (i ≠ 0 → IsZero (Hc k ℓ _ jc i (Kummer.constSheaf ℓ (Spec (.of k))))) := by
  have e := compactCohomologyCompactificationIso k ℓ (𝟙 (Spec (.of k))) jc
    (CompactificationOf.ofProper (𝟙 (Spec (.of k))))
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ (Spec (.of k)))) i
  obtain ⟨h1, h2⟩ := Hc_point_ofProper k ℓ i
  exact ⟨fun h => (h1 h).elim fun f => ⟨e ≪≫ f⟩, fun h => (h2 h).of_iso e⟩

/-- `𝔾_m = 𝔸¹ ∖ {0}`: the open immersion `U_{x₀} ⟶ 𝔸¹` and the closed
immersion of the origin `Spec k ⟶ 𝔸¹` with complementary ranges. -/
theorem exists_gm_excision :
    ∃ (jU : Kummer.U k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ⟶ A1 k)
      (_ : IsOpenImmersion jU) (iZ : Spec (.of k) ⟶ A1 k) (_ : IsClosedImmersion iZ),
      jU ≫ specStructureMap k (MvPolynomial (Fin 1) k) =
        Kummer.toSpec (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ∧
      iZ ≫ specStructureMap k (MvPolynomial (Fin 1) k) = 𝟙 _ ∧
      Set.range jU.base = (Set.range iZ.base)ᶜ := by
  classical
  let X0 : MvPolynomial (Fin 1) k := MvPolynomial.X 0
  let ev : MvPolynomial (Fin 1) k →ₐ[k] k := MvPolynomial.aeval fun _ => (0 : k)
  have hev : Function.Surjective ev := fun a => ⟨MvPolynomial.C a, by simp [ev]⟩
  have hker : RingHom.ker (ev : MvPolynomial (Fin 1) k →+* k) ≤ Ideal.span {X0} := by
    have key : ∀ p : MvPolynomial (Fin 1) k, p - MvPolynomial.C (ev p) ∈ Ideal.span {X0} := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [ev]
      | add p q hp hq =>
        have := Ideal.add_mem _ hp hq
        convert this using 1
        simp only [map_add, map_add]; ring
      | mul_X p i hp =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        have : p * MvPolynomial.X 0 - MvPolynomial.C (ev (p * MvPolynomial.X 0)) =
            p * X0 := by simp [ev, X0]
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    intro p hp
    have := key p
    have h0 : ev p = 0 := hp
    rw [h0] at this
    simpa using this
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 1) k)
      (Localization.Away X0))), ?_, Spec.map (CommRingCat.ofHom (ev : MvPolynomial (Fin 1) k →+* k)),
    ?_, ?_, ?_, ?_⟩
  · exact IsOpenImmersion.of_isLocalization (R := MvPolynomial (Fin 1) k) X0
  · exact IsClosedImmersion.spec_of_surjective _ hev
  · rw [← Spec.map_comp]; rfl
  · rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    simp [ev]
  · have h1 : Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin 1) k)
        (Localization.Away X0))) = (PrimeSpectrum.basicOpen X0 : Set (PrimeSpectrum _)) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away X0) X0
    have h2 : Set.range (PrimeSpectrum.comap (ev : MvPolynomial (Fin 1) k →+* k)) =
        PrimeSpectrum.zeroLocus (RingHom.ker (ev : MvPolynomial (Fin 1) k →+* k)) :=
      range_comap_of_surjective _ _ hev
    change Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin 1) k)
        (Localization.Away X0))) = (Set.range (PrimeSpectrum.comap (ev : MvPolynomial (Fin 1) k →+* k)))ᶜ
    rw [h1, h2]
    ext x
    have hX : X0 ∈ RingHom.ker (ev : MvPolynomial (Fin 1) k →+* k) := by simp [ev, X0]
    have hspan : Ideal.span {X0} ≤ RingHom.ker (ev : MvPolynomial (Fin 1) k →+* k) :=
      Ideal.span_le.2 (by simpa using hX)
    have heq := le_antisymm hker hspan
    simp only [Set.mem_compl_iff, SetLike.mem_coe, PrimeSpectrum.mem_zeroLocus,
      PrimeSpectrum.mem_basicOpen, heq]
    rw [SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]

/-- **`H^i_c(𝔾_m, Λ) ≅ Λ` for `i = 1, 2` and `0` otherwise** (`𝔾_m = U_{x₀}` with its chosen
compactification), `k` algebraically closed. -/
theorem gm_Hc_const [IsAlgClosed k] [NeZero (ℓ : k)] (i : ℤ) :
    (i = 1 ∨ i = 2 →
      Nonempty (Hc k ℓ (Kummer.toSpec (MvPolynomial.X 0 : MvPolynomial (Fin 1) k))
        (Kummer.compactification k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) i
        (Kummer.constSheaf ℓ (Kummer.U k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k))) ≅
        ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) ∧
    (i ≠ 1 → i ≠ 2 →
      IsZero (Hc k ℓ (Kummer.toSpec (MvPolynomial.X 0 : MvPolynomial (Fin 1) k))
        (Kummer.compactification k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) i
        (Kummer.constSheaf ℓ (Kummer.U k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k))))) := by
  obtain ⟨jU, hjU, iZ, hiZ, hU, hZ, hr⟩ := exists_gm_excision k
  let fX := specStructureMap k (MvPolynomial (Fin 1) k)
  let jcX : CompactificationOf (Over.mk fX) :=
    (hasCompactification_of_compactSpace_quasiSeparatedSpace fX).choose
  let jcZ : CompactificationOf (Over.mk (𝟙 (Spec (.of k)))) :=
    (hasCompactification_of_compactSpace_quasiSeparatedSpace (𝟙 (Spec (.of k)))).choose
  let jcU := Kummer.compactification k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)
  let L := Kummer.constSheaf ℓ (A1 k)
  have key := nonempty_Hc_iso_openClosed k ℓ fX (Kummer.toSpec (MvPolynomial.X 0 : MvPolynomial (Fin 1) k))
    (𝟙 (Spec (.of k))) jU hU iZ hZ hr jcX jcU jcZ L
  have eU := inverseImageConstSheafIso ℓ jU
  have eZ := inverseImageConstSheafIso ℓ iZ
  have hX := Hc_affineLine k ℓ jcX
  have hP := Hc_point k ℓ jcZ
  have zZ : ∀ j : ℤ, j ≠ 0 →
      IsZero (Hc k ℓ (𝟙 (Spec (.of k))) jcZ j ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L)) :=
    fun j hj => ((hP j).2 hj).of_iso (HcIso k ℓ _ jcZ j eZ)
  have zU : ∀ j : ℤ, IsZero (Hc k ℓ _ jcU j ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU).obj L)) →
      IsZero (Hc k ℓ _ jcU j (Kummer.constSheaf ℓ (Kummer.U k (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)))) :=
    fun j h => h.of_iso (HcIso k ℓ _ jcU j eU.symm)
  by_cases h1 : i = 1
  · subst h1
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    obtain ⟨e⟩ := (key 1).1 ((hX 0).2 (by norm_num)) ((hX 1).2 (by norm_num))
    obtain ⟨e0⟩ := (hP (1 - 1)).1 (by norm_num)
    exact ⟨HcIso k ℓ _ jcU 1 eU.symm ≪≫ e.symm ≪≫ HcIso k ℓ _ jcZ (1 - 1) eZ ≪≫ e0⟩
  by_cases h2 : i = 2
  · subst h2
    refine ⟨fun _ => ?_, fun _ h => absurd rfl h⟩
    obtain ⟨e⟩ := (key 2).2 (zZ (2 - 1) (by norm_num)) (zZ 2 (by norm_num))
    obtain ⟨e2⟩ := (hX 2).1 rfl
    exact ⟨HcIso k ℓ _ jcU 2 eU.symm ≪≫ e ≪≫ e2⟩
  refine ⟨fun h => by tauto, fun _ _ => zU i ?_⟩
  by_cases h0 : i = 0
  · subst h0
    obtain ⟨e⟩ := (key 0).1 ((hX (0 - 1)).2 (by norm_num)) ((hX 0).2 (by norm_num))
    exact (zZ (0 - 1) (by norm_num)).of_iso e.symm
  · obtain ⟨e⟩ := (key i).2 (zZ (i - 1) (by omega)) (zZ i h0)
    exact ((hX i).2 h2).of_iso e

end GmHc
end ChowlaDraft
