import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Basic
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.GmHc
import LeanEval.Chowla.ChowlaDraft.Etale.ModuleTrace
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.GmProdRing
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.DerivedSplit
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.SepClosedConst
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictHenselizationStalkReduction
import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Variants
import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport
import LeanEval.Chowla.ChowlaDraft.Etale.KummerConstSq
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.Monoidal
import LeanEval.Chowla.ChowlaDraft.Etale.PowerSumMultiset
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.FrobeniusDatum
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.KummerPullback
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Projectivisation
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.HcFinitePushforward
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.GmSquareCover
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.GmProdRingMul
import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafMul
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2Assembly
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.KunnethVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The central fibre of the conical local model

Skeleton for node `LOC`, step (iii): the special fibre `U'_0 = {h' ∈ 𝔸^t : h' prime to g'}` of the
model is a central arrangement; `𝔾_m` acts freely by scaling, with `L(λh') = L(λ^d) ⊗ L(h')`.

* `d` odd: the Kummer character `λ ↦ λ^d` is non-trivial, so `H_c(U'_0, L) = 0`
  (Leray for `U'_0 → U'_0/𝔾_m` with fibres `𝔾_m` carrying a non-trivial Kummer sheaf).
* `d` even: `L` descends to `V = ℙ^{t-1} ∖ (d hyperplanes)` (general position),
  `H^i_c(U'_0) ≅ H^{i-1}_c(V) ⊕ H^{i-2}_c(V)`; `V` is concentrated in degree `t-1` (CONC) with
  `dim ≤ binom(d-2,t-1)` (DPC with `L1(2)`).
-/

section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial TensorProduct

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The fibre at `c = 0` of the linear form `h(α) + c α^t` is the homogeneous linear form
`∑_{j<t} α^j x_j`. -/
theorem isHomogeneous_fibrePoly_linForm (t : ℕ) (α : k) :
    (fibrePoly (linForm t α) 0).IsHomogeneous 1 := by
  have h : fibrePoly (linForm t α) 0 = ∑ j : Fin t, C (α ^ (j : ℕ)) * X j := by
    simp [fibrePoly, linForm]
  rw [h]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C_mul_X (α ^ (j : ℕ)) j)

/-- The fibre `G_{g'}(·, 0)` of the model norm form is homogeneous of degree `d = deg g'`. -/
theorem isHomogeneous_fibrePoly_rootsNorm (αs : Multiset k) (t : ℕ) :
    (fibrePoly (rootsNorm αs t) 0).IsHomogeneous (Multiset.card αs) := by
  have h : fibrePoly (rootsNorm αs t) 0 = (αs.map fun α => fibrePoly (linForm t α) 0).prod := by
    simp only [fibrePoly, rootsNorm, map_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [h]
  clear h
  induction αs using Multiset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one _ _
  | cons a s ih =>
    simpa [add_comm] using (isHomogeneous_fibrePoly_linForm t a).mul ih

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The product `𝔾_m ×_k U_G` (`𝔾_m = U_{x_0} = Spec k[x_0, x_0⁻¹]`). -/
noncomputable abbrev GmProd {n : ℕ} (G : MvPolynomial (Fin n) k) : Scheme.{u} :=
  CategoryTheory.Limits.pullback (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G)

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The structure map `𝔾_m ×_k U_G ⟶ Spec k`. -/
noncomputable abbrev GmProd.toSpec {n : ℕ} (G : MvPolynomial (Fin n) k) :
    GmProd G ⟶ Spec (.of k) :=
  CategoryTheory.Limits.pullback.snd (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
    (Kummer.toSpec G) ≫ Kummer.toSpec G

/-- The ring hom `k[x_0..x_n][1/(x_0² G)] → k[x_0,x_0⁻¹] ⊗_k k[x][1/G]`. -/
noncomputable abbrev GmProd.ringHom {n : ℕ} (G : MvPolynomial (Fin n) k) :
    RingA G →+* RingB1 (k := k) ⊗[k] RingB2 G :=
  ((ringEquiv G).symm : RingA G ≃ₐ[k] _).toRingEquiv.toRingHom

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The scheme iso `𝔾_m ×_k U_G ⟶ U_{x_0² G}` (Spec of the ring iso `ringEquiv`). -/
noncomputable def GmProd.sigma {n : ℕ} (G : MvPolynomial (Fin n) k) :
    GmProd G ⟶ Kummer.U k (X 0 ^ 2 * liftSucc G) :=
  (pullbackSpecIso k (RingB1 (k := k)) (RingB2 G)).hom ≫
    Spec.map (CommRingCat.ofHom (GmProd.ringHom G))

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The map `σ : 𝔾_m × U_G → ...` (`GmProd.sigma G`) is an isomorphism of schemes. -/
instance GmProd.isIso_sigma {n : ℕ} (G : MvPolynomial (Fin n) k) : IsIso (GmProd.sigma G) :=
  have : IsIso (Spec.map (CommRingCat.ofHom (GmProd.ringHom G))) :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
      ((ringEquiv G).symm : RingA G ≃ₐ[k] _).toRingEquiv).hom))
  inferInstanceAs (IsIso (_ ≫ _))

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- **Geometric identification** `U_{x_0² G} ≅ 𝔾_m ×_k U_G` over `Spec k`,
under which the Kummer sheaf `L_{x_0² G}` is the pullback `pr₂⁻¹ L_G` (the square `x_0²` is
a square of a unit on `𝔾_m`, and `x_0² G ↦ G` on the second factor). -/
theorem exists_iso_GmProd_kummerSheaf [IsAlgClosed k]
    (hk : ringChar k ≠ 2) {n : ℕ} (G : MvPolynomial (Fin n) k) :
    ∃ (σ : GmProd G ⟶ Kummer.U k (X 0 ^ 2 * liftSucc G)) (_ : IsIso σ),
      σ ≫ Kummer.toSpec (X 0 ^ 2 * liftSucc G) = GmProd.toSpec G ∧
      Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) σ).obj
          (Kummer.kummerSheaf k ℓ (X 0 ^ 2 * liftSucc G) hk) ≅
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj
          (Kummer.kummerSheaf k ℓ G hk)) := by
  have hψF2 : ∀ b, GmProd.ringHom G (ringF2 G b) = incR G b := fun b => by
    have := (ringEquiv G).symm_apply_apply (incR G b)
    rw [show ringEquiv G (incR G b) = ringF2 G b from ringPhi_incR G b] at this
    exact this
  have hσq : GmProd.sigma G ≫ Spec.map (CommRingCat.ofHom (ringF2 G).toRingHom) =
      CategoryTheory.Limits.pullback.snd (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
        (Kummer.toSpec G) := by
    rw [GmProd.sigma, Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (ringF2 G).toRingHom ≫ CommRingCat.ofHom (GmProd.ringHom G) =
        CommRingCat.ofHom (incR G).toRingHom := by
      refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
      exact hψF2 b
    rw [this]
    rw [← cancel_epi (pullbackSpecIso k (RingB1 (k := k)) (RingB2 G)).inv, Iso.inv_hom_id_assoc,
      pullbackSpecIso_inv_snd]
    rfl
  have hq : Spec.map (CommRingCat.ofHom (ringF2 G).toRingHom) ≫ Kummer.toSpec G =
      Kummer.toSpec (X 0 ^ 2 * liftSucc G) := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun b => (ringF2 G).commutes b)
  refine ⟨GmProd.sigma G, inferInstance, ?_, ?_⟩
  · rw [GmProd.toSpec, ← hσq, Category.assoc, hq]
  · obtain ⟨x, hx⟩ := isUnit_X0_RingA G
    obtain ⟨e1⟩ := Kummer.nonempty_inverseImage_kummerSheaf_iso_of_hom ℓ G
      (X 0 ^ 2 * liftSucc G) hk (ringF2 G).toRingHom x⁻¹ (by
        have h1 : ((x⁻¹ : (RingA G)ˣ) : RingA G) * (x : RingA G) = 1 := x.inv_mul
        have h2 : (ringF2 G).toRingHom (algebraMap _ _ G) =
            algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (liftSucc G) :=
          ringF2_algebraMap G G
        rw [h2, map_mul, map_pow, ← hx]
        linear_combination (-(algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (liftSucc G) *
          (((x⁻¹ : (RingA G)ˣ) : RingA G) * (x : RingA G) + 1))) * h1)
    let c := (etaleModuleInverseImageCompIso.{u, 0} (ZMod ℓ)
      (GmProd.sigma G) (Spec.map (CommRingCat.ofHom (ringF2 G).toRingHom))).app
        (Kummer.kummerSheaf k ℓ G hk)
    rw [hσq] at c
    exact ⟨((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (GmProd.sigma G)).mapIso e1).symm ≪≫
      c.symm⟩

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- Auxiliary instance: the derived global-sections functor on étale `Λ`-modules over `Y` commutes with shifts. -/
noncomputable instance etaleModuleDerivedGlobalSections_commShift_aux (Y : Scheme.{u}) (Λ : Type)
    [Ring Λ] : (etaleModuleDerivedGlobalSections.{u, 0} Λ Y).CommShift ℤ :=
  Stacks.DerivedIndexing.commShiftRightDerivedFunctorPlus _

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- `H^i_c(X, K⟦n⟧) ≅ H^{i+n}_c(X, K)`. -/
noncomputable def compactlySupportedCohomologyGroupShiftIso {X : Scheme.{u}} (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (Λ : Type) [Ring Λ] (i n : ℤ) (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) :
    (compactlySupportedCohomologyGroup.{u, 0} k f j Λ i).obj (K⟦n⟧) ≅
      (compactlySupportedCohomologyGroup.{u, 0} k f j Λ (i + n)).obj K := by
  let e : (compactlySupportedCohomology.{u, 0} k f j Λ).obj (K⟦n⟧) ≅
      ((compactlySupportedCohomology.{u, 0} k f j Λ).obj K)⟦n⟧ :=
    ((derivedLowerShriek.{u, 0} f j Λ ⋙ etaleModuleDerivedGlobalSections.{u, 0} Λ
      (Spec (.of k))).commShiftIso n).app K
  exact (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).mapIso e ≪≫
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) 0).shiftIso n i (i + n)
      (add_comm n i)).app _

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- If `A ≅ S⟦-1⟧ ⊞ S⟦-2⟧` in `D⁺(X)` then `H^i_c(X, A) ≅ H^{i-1}_c(X, S) × H^{i-2}_c(X, S)`. -/
theorem nonempty_Hc_linearEquiv_of_iso_biprod_shift {X : Scheme.{u}} (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (Λ : Type) [CommRing Λ] (i : ℤ) (A S : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (e : A ≅ S⟦(-1 : ℤ)⟧ ⊞ S⟦(-2 : ℤ)⟧) :
    Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k f j Λ i).obj A ≃ₗ[Λ]
      ((compactlySupportedCohomologyGroup.{u, 0} k f j Λ (i - 1)).obj S ×
        (compactlySupportedCohomologyGroup.{u, 0} k f j Λ (i - 2)).obj S)) := by
  haveI : (etaleModuleDerivedGlobalSections.{u, 0} Λ (Spec (.of k))).IsTriangulated := by
    haveI := Stacks.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
      (etaleModuleGlobalSections.{u, 0} Λ (Spec (.of k)))
    exact Stacks.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus _
  let Φ := compactlySupportedCohomologyGroup.{u, 0} k f j Λ i
  haveI : Φ.Additive := by
    dsimp [Φ, compactlySupportedCohomologyGroup, compactlySupportedCohomology]
    infer_instance
  haveI : PreservesFiniteBiproducts Φ := Functor.preservesFiniteBiproductsOfAdditive Φ
  haveI : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBiproducts Φ
  have e1 : Φ.obj A ≅ Φ.obj (S⟦(-1 : ℤ)⟧) ⊞ Φ.obj (S⟦(-2 : ℤ)⟧) :=
    Φ.mapIso e ≪≫ Φ.mapBiprod _ _
  have e2 := e1 ≪≫ biprod.mapIso (compactlySupportedCohomologyGroupShiftIso k f j Λ i (-1) S)
    (compactlySupportedCohomologyGroupShiftIso k f j Λ i (-2) S)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at e2
  exact ⟨(e2 ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv⟩

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- The statement `RΓ_c(𝔾_m, Λ) ≅ Λ[-1] ⊕ Λ[-2]` in `D⁺(Spec k)`, for `𝔾_m = U_{x_0} → Spec k`
with its chosen compactification. -/
def GmCohomologySplit (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  Nonempty ((derivedLowerShriek (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
      (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) (ZMod ℓ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (Kummer.constSheaf ℓ (Kummer.U k (X 0 : MvPolynomial (Fin 1) k)))) ≅
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ (Spec (.of k))))⟦(-1 : ℤ)⟧ ⊞
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ (Spec (.of k))))⟦(-2 : ℤ)⟧)

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- **(Sorried, task)** `H^i_c(𝔾_m, Λ) ≅ Λ` for `i = 1, 2` and `0` otherwise
(`𝔾_m = ℙ¹ ∖ {0, ∞}`: excision triangles with `H^*(ℙ¹) = Λ, 0, Λ` and `H^0 = Λ` of the two points). -/
theorem gm_Hc_const [IsAlgClosed k] [NeZero (ℓ : k)] (i : ℤ) :
    (i = 1 ∨ i = 2 →
      Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k
        (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
        (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) (ZMod ℓ) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          (Kummer.constSheaf ℓ (Kummer.U k (X 0 : MvPolynomial (Fin 1) k)))) ≅
        ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) ∧
    (i ≠ 1 → i ≠ 2 →
      Limits.IsZero ((compactlySupportedCohomologyGroup.{u, 0} k
        (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
        (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) (ZMod ℓ) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          (Kummer.constSheaf ℓ (Kummer.U k (X 0 : MvPolynomial (Fin 1) k)))))) := by
  exact GmHc.gm_Hc_const k ℓ i

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- Over a separably closed base, `Γ` is an equivalence on derived categories
(`Sh(Spec k) ≅ Mod_Λ`) and complexes over the field `ZMod ℓ` split: an object `K` of `D⁺(Spec k)`
whose `RΓ` has cohomology `Λ` in degrees `1, 2` and `0` elsewhere is `Λ[-1] ⊕ Λ[-2]`. -/
theorem nonempty_iso_biprod_of_homology_derivedGlobalSections [IsAlgClosed k]
    (K : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k))))
    (h : ∀ i : ℤ, (i = 1 ∨ i = 2 →
      Nonempty ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).obj
        ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj K) ≅
        ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) ∧
      (i ≠ 1 → i ≠ 2 →
        Limits.IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).obj
        ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj K)))) :
    Nonempty (K ≅
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ (Spec (.of k))))⟦(-1 : ℤ)⟧ ⊞
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ (Spec (.of k))))⟦(-2 : ℤ)⟧) := by
  haveI : IsSepClosed k := inferInstance
  haveI := isEquivalence_etaleModuleGlobalSections_of_isSepClosed (ZMod ℓ) k
  let G := etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))
  haveI : G.Additive := inferInstance
  let P := ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))
  haveI : CategoryTheory.Projective P :=
    ModuleCat.projective_of_free (M := P)
      ((Module.Basis.singleton Unit (ZMod ℓ)).map (ULift.moduleEquiv (R := ZMod ℓ)).symm)
  refine ChowlaDraft.nonempty_iso_biprod_shift_of_equivalence G (Kummer.constSheaf ℓ (Spec (.of k)))
    P (ChowlaDraft.constSheaf_globalSections_iso' k (ZMod ℓ) P) K ?_
  refine ChowlaDraft.nonempty_iso_biprod_shift_of_homology P (G.mapDerivedCategoryPlus.obj K) ?_
  intro i
  have iso : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).obj
      (G.mapDerivedCategoryPlus.obj K) ≅
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).obj
        ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj K) :=
    (G.mapDerivedCategoryPlusHomologyIso i).app K ≪≫
      (etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed k (ZMod ℓ) K i).symm
  obtain ⟨h1, h2⟩ := h i
  exact ⟨fun hi => (h1 hi).elim fun e => ⟨iso ≪≫ e⟩, fun a b => (h2 a b).of_iso iso⟩

/-- `RΓ_c(𝔾_m, Λ) ≅ Λ[-1] ⊕ Λ[-2]` in `D⁺(Spec k)`, `k` algebraically closed
(`𝔾_m = ℙ¹ ∖ {0, ∞}`: `H^i_c(𝔾_m, Λ) = Λ` for `i = 1, 2` and `0` otherwise, and complexes over the
field `ZMod ℓ` split). -/
theorem gmCohomologySplit [IsAlgClosed k] [NeZero (ℓ : k)] : GmCohomologySplit k ℓ :=
  nonempty_iso_biprod_of_homology_derivedGlobalSections _ fun i => gm_Hc_const i

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- **(Sorried, task)** Künneth core at the level of derived categories: for
`pr₂ : 𝔾_m ×_k U_G → U_G`, given `RΓ_c(𝔾_m, Λ) ≅ Λ[-1] ⊕ Λ[-2]`,
`Rpr₂_! pr₂⁻¹F ≅ F[-1] ⊕ F[-2]` in `D⁺(U_G)`.  Proof: projection formula
(`derivedLowerShriekUnboundedTensorMap`, Tag 0GL5) `Rpr₂_!pr₂⁻¹F ≅ F ⊗ˡ Rpr₂_!Λ`, base change
(`derivedLowerShriekBaseChange`, independence of the compactification)
`Rpr₂_!Λ = π_U⁻¹ RΓ_c(𝔾_m, Λ)`, then `π_U⁻¹` is additive and commutes with shifts. -/
theorem nonempty_derivedLowerShriek_pr2_iso_of_split [IsAlgClosed k] (hGm : GmCohomologySplit k ℓ)
    {n : ℕ} (G : MvPolynomial (Fin n) k)
    (jf : CompactificationOf (Over.mk (CategoryTheory.Limits.pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))))
    (F : EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) :
    Nonempty ((derivedLowerShriek (CategoryTheory.Limits.pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G)) jf (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj F)) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-2 : ℤ)⟧) := by
  obtain ⟨h⟩ := hGm
  exact ChowlaDraft.PR2.nonempty_derivedLowerShriek_snd_iso_of_split
    (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G)
    (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) jf ⟨h⟩ F

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- Compatibility of `Rpr₂_!` with the compactification of the fibre product `𝔾_m ×_k U_G`: the derived lower-shriek of the second projection is isomorphic to the expected Künneth model. -/
theorem nonempty_derivedLowerShriek_pr2_iso [IsAlgClosed k] [NeZero (ℓ : k)] {n : ℕ} (G : MvPolynomial (Fin n) k)
    (jf : CompactificationOf (Over.mk (CategoryTheory.Limits.pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))))
    (F : EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) :
    Nonempty ((derivedLowerShriek (CategoryTheory.Limits.pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G)) jf (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj F)) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-2 : ℤ)⟧) :=
  nonempty_derivedLowerShriek_pr2_iso_of_split gmCohomologySplit G jf F

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- Künneth core (reduces to `nonempty_derivedLowerShriek_pr2_iso`): `Rpr₂_! pr₂⁻¹F` has the same compactly supported
cohomology over `Spec k` as `F[-1] ⊕ F[-2]`.  Proof: projection formula
`Rpr₂_! pr₂⁻¹F ≅ F ⊗ˡ π_U⁻¹ Rpr₂_!Λ`, base change `Rpr₂_!Λ = π_U⁻¹ RΓ_c(𝔾_m, Λ)` (`𝔾_m → Spec k`
base changed along `U → Spec k`), and `RΓ_c(𝔾_m, Λ) ≅ Λ[-1] ⊕ Λ[-2]` (`𝔾_m = ℙ¹ ∖ {0,∞}`). -/
theorem nonempty_Hc_derivedLowerShriek_pr2_equiv [IsAlgClosed k] [NeZero (ℓ : k)] {n : ℕ} (G : MvPolynomial (Fin n) k)
    (jf : CompactificationOf (Over.mk (CategoryTheory.Limits.pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))))
    (F : EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup k (Kummer.toSpec G) (Kummer.compactification k G)
        (ZMod ℓ) i).obj ((derivedLowerShriek (CategoryTheory.Limits.pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G)) jf (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj F))) ≃ₗ[ZMod ℓ]
      (((compactlySupportedCohomologyGroup k (Kummer.toSpec G) (Kummer.compactification k G)
          (ZMod ℓ) (i - 1)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ×
        ((compactlySupportedCohomologyGroup k (Kummer.toSpec G) (Kummer.compactification k G)
          (ZMod ℓ) (i - 2)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)))) := by
  obtain ⟨e⟩ := nonempty_derivedLowerShriek_pr2_iso (ℓ := ℓ) G jf F
  exact nonempty_Hc_linearEquiv_of_iso_biprod_shift k (Kummer.toSpec G)
    (Kummer.compactification k G) (ZMod ℓ) i _ _ e

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- **(b.)** Künneth for compactly supported cohomology of `𝔾_m ×_k U` with a
sheaf pulled back from `U`: `H_c(𝔾_m, Λ) = Λ[-1] ⊕ Λ[-2]`, so
`H^i_c(𝔾_m × U, pr₂⁻¹ F) ≅ H^{i-1}_c(U, F) ⊕ H^{i-2}_c(U, F)`. -/
theorem nonempty_Hc_GmProd_equiv [IsAlgClosed k] [NeZero (ℓ : k)] {n : ℕ} (G : MvPolynomial (Fin n) k)
    (j : CompactificationOf (Over.mk (GmProd.toSpec G)))
    (F : EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup k (GmProd.toSpec G) j (ZMod ℓ) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj F)) ≃ₗ[ZMod ℓ]
      (((compactlySupportedCohomologyGroup k (Kummer.toSpec G) (Kummer.compactification k G)
          (ZMod ℓ) (i - 1)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ×
        ((compactlySupportedCohomologyGroup k (Kummer.toSpec G) (Kummer.compactification k G)
          (ZMod ℓ) (i - 2)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)))) := by
  have hK : isTorsionPlus.{u, 0} (ZMod ℓ) (GmProd G)
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
          (CategoryTheory.Limits.pullback.snd
            (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj F)) :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ (Fact.out : ℓ.Prime).pos
      (ZMod.natCast_self ℓ) _
  obtain ⟨jf⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    (CategoryTheory.Limits.pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))
  obtain ⟨e⟩ := nonempty_Hc_derivedLowerShriek_pr2_equiv (ℓ := ℓ) G jf F i
  let L := (compactlySupportedCohomologyGroupLerayIso k
    (CategoryTheory.Limits.pullback.snd
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))
    (Kummer.toSpec G) jf (Kummer.compactification k G) j (ZMod ℓ) i).app ⟨_, hK⟩
  exact ⟨L.toLinearEquiv.trans e⟩

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- `H^i_c(U_G, F)` for an étale `ZMod ℓ`-module `F` on `U_G` (compactification
`Kummer.compactification`); `Kummer.Hc k ℓ G hk i = HcOf k ℓ G (kummerSheaf k ℓ G hk) i`. -/
noncomputable abbrev HcOf (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (G : MvPolynomial (Fin n) k) (F : EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) (i : ℤ) :
    ModuleCat.{u + 1} (ZMod ℓ) :=
  (compactlySupportedCohomologyGroup k (Kummer.toSpec G) (Kummer.compactification k G)
    (ZMod ℓ) i).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- `π_* π⁻¹ Λ` for the Kummer double cover `π : y² = G` of `U_G`. -/
noncomputable abbrev kummerPushforwardConst (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (G : MvPolynomial (Fin n) k) (hk : ringChar k ≠ 2) :
    EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G) :=
  (etaleModuleDirectImage.{u, 0} (ZMod ℓ) (Kummer.cover k G hk).hom).obj
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (Kummer.cover k G hk).hom).obj
      (Kummer.constSheaf ℓ (Kummer.U k G)))
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in

/-- `H^i_c(𝔾_m, Λ)` is finite dimensional (Stacks 0GLH, as `Kummer.finite_Hc`). -/
theorem finite_HcOf_constSheaf_X_one [IsAlgClosed k] (hk : ringChar k ≠ 2) (i : ℤ) :
    Module.Finite (ZMod ℓ)
      (HcOf k ℓ (X 0 : MvPolynomial (Fin 1) k) (Kummer.constSheaf ℓ (Kummer.U k _)) i) := by
  set G : MvPolynomial (Fin 1) k := X 0
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small.{u} ({Kummer.U k G} : Set Scheme.{u})
  have hU : B.Contains (Kummer.U k G) := hB _ (by simp)
  have : CompactSpace (B.obj _ hU).obj := inferInstanceAs (CompactSpace (Kummer.U k G))
  have : QuasiSeparatedSpace (B.obj _ hU).obj :=
    inferInstanceAs (QuasiSeparatedSpace (Kummer.U k G))
  have hc : IsBigSiteConstructibleEtaleModule B (B.obj _ hU) (ZMod ℓ)
      (Kummer.constSheaf ℓ (Kummer.U k G)) :=
    isConstructibleEtaleModule_constantSheaf_of_finite B (B.obj _ hU) (ZMod ℓ) _
      (inferInstanceAs (Module.Finite (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))))
  have key : ∀ N : ℕ, N = ℓ ^ 1 → ∀ F : EtaleModules.{u, 0} (ZMod N) (Kummer.U k G),
      IsBigSiteConstructibleEtaleModule B (B.obj _ hU) (ZMod N) F →
      IsTorsionEtaleModule (ZMod N) (Kummer.U k G) F →
      Module.Finite (ZMod N) ((compactlySupportedCohomologyGroup.{u, 0} k (Kummer.toSpec G)
        (Kummer.compactification k G) (ZMod N) i).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
    intro N hN
    subst hN
    exact fun F hF hT => TorsionModules.module_finite_compactlySupportedCohomologyGroup_zmod
      B (B.obj _ hU) (Kummer.toSpec G) (Kummer.compactification k G) ℓ 1
      (Kummer.stacks_0GKV B) F hF hT i
  rw [pow_one] at key
  exact key ℓ rfl _ hc (isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ
    (Fact.out : ℓ.Prime).pos (ZMod.natCast_self ℓ) _)

/-- For `π : y² = x` on `𝔾_m` (`Y = Spec k[x^{±1}][y]/(y²-x) ≅ 𝔾_m`, `y ↦ y`),
`π` finite so `H_c(𝔾_m, π_*π⁻¹Λ) = H_c(Y, Λ) ≅ H_c(𝔾_m, Λ)`.  The two `H^i_c` are abstractly
isomorphic for every `i`. -/
theorem nonempty_HcOf_pushforwardConst_X_one [IsAlgClosed k] (hk : ringChar k ≠ 2) (i : ℤ) :
    Nonempty (HcOf k ℓ (X 0 : MvPolynomial (Fin 1) k) (kummerPushforwardConst k ℓ _ hk) i ≃ₗ[ZMod ℓ]
      HcOf k ℓ (X 0 : MvPolynomial (Fin 1) k) (Kummer.constSheaf ℓ (Kummer.U k _)) i) :=
  GmSquare.nonempty_Hc_pushforwardConst k hk ℓ i

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- If `A ≅ S ⊞ T` in `D⁺(X)` then `H^i_c(X, A) ≅ H^i_c(X, S) × H^i_c(X, T)` (additivity of `H_c`). -/
theorem nonempty_Hc_linearEquiv_prod_of_iso_biprod {X : Scheme.{u}} (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (Λ : Type) [CommRing Λ] (i : ℤ) (A S T : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (e : A ≅ S ⊞ T) :
    Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k f j Λ i).obj A ≃ₗ[Λ]
      ((compactlySupportedCohomologyGroup.{u, 0} k f j Λ i).obj S ×
        (compactlySupportedCohomologyGroup.{u, 0} k f j Λ i).obj T)) := by
  haveI : (etaleModuleDerivedGlobalSections.{u, 0} Λ (Spec (.of k))).IsTriangulated := by
    haveI := Stacks.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
      (etaleModuleGlobalSections.{u, 0} Λ (Spec (.of k)))
    exact Stacks.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus _
  let Φ := compactlySupportedCohomologyGroup.{u, 0} k f j Λ i
  haveI : Φ.Additive := by
    dsimp [Φ, compactlySupportedCohomologyGroup, compactlySupportedCohomology]
    infer_instance
  haveI : PreservesFiniteBiproducts Φ := Functor.preservesFiniteBiproductsOfAdditive Φ
  haveI : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBiproducts Φ
  exact ⟨(Φ.mapIso e ≪≫ Φ.mapBiprod _ _ ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv⟩

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- **(Sorried, task)** For the Kummer double cover `π : y² = G` of `U_G` (`ℓ ≠ 2`, `char k ≠ 2`)
the adjunction unit `Λ ⟶ π_* π⁻¹ Λ` has a retraction (`½ · trace`).  Same as
`exists_retraction_unit_kummerCoverHom`, for `Kummer.cover`. -/
theorem exists_retraction_unit_kummer_cover (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2)
    {n : ℕ} (G : MvPolynomial (Fin n) k) :
    ∃ ρ : kummerPushforwardConst k ℓ G hk ⟶ Kummer.constSheaf ℓ (Kummer.U k G),
      (etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (Kummer.cover k G hk).hom).unit.app
        (Kummer.constSheaf ℓ (Kummer.U k G)) ≫ ρ = 𝟙 _ := by
  have hfin : IsFinite (Kummer.cover k G hk).hom :=
    ChowlaDraft.QuadraticCover.isFinite_coverHom _
  have het : Etale (Kummer.cover k G hk).hom :=
    ChowlaDraft.QuadraticCover.etale_coverHom (Kummer.isUnit_two k G hk) (Kummer.isUnit_G G)
  haveI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (Kummer.cover k G hk).hom 2 :=
    isFiniteLocallyFreeOfRank_quadraticCoverHom _
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have h2ℓ : IsUnit (((2 : ℕ)) : ZMod ℓ) := by
    refine IsUnit.mk0 _ ?_
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).1 h)
  exact exists_retraction_unit_of_isFiniteLocallyFreeOfRank (Kummer.cover k G hk).hom 2 ℓ
    (by norm_num) h2ℓ _

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- `Λ → π_*π⁻¹Λ → L_G` splits, so `π_*π⁻¹Λ ≅ Λ ⊞ L_G`. -/
theorem nonempty_kummerPushforwardConst_iso_biprod (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2)
    {n : ℕ} (G : MvPolynomial (Fin n) k) :
    Nonempty (kummerPushforwardConst k ℓ G hk ≅
      Kummer.constSheaf ℓ (Kummer.U k G) ⊞ Kummer.kummerSheaf k ℓ G hk) := by
  obtain ⟨ρ, hρ⟩ := exists_retraction_unit_kummer_cover (ℓ := ℓ) hℓ2 hk G
  let un := (etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (Kummer.cover k G hk).hom).unit.app
    (Kummer.constSheaf ℓ (Kummer.U k G))
  let S : ShortComplex (EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) :=
    ShortComplex.mk un (Limits.cokernel.π un) (Limits.cokernel.condition un)
  have hS : S.Exact := ShortComplex.exact_cokernel un
  haveI : Epi S.g := inferInstanceAs (Epi (Limits.cokernel.π un))
  exact ⟨(ShortComplex.Splitting.ofExactOfRetraction S hS ρ hρ inferInstance).isoBinaryBiproduct⟩

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- Splitting `π_*π⁻¹Λ ≅ Λ ⊕ L_G` (`2` invertible: the trace
`π_*π⁻¹Λ → Λ`, divided by `2`, retracts the unit) gives `H_c(π_*π⁻¹Λ) ≅ H_c(Λ) × H_c(L_G)`. -/
theorem nonempty_HcOf_pushforwardConst_equiv_prod [IsAlgClosed k] (hℓ2 : ℓ ≠ 2)
    (hk : ringChar k ≠ 2)
    {n : ℕ} (G : MvPolynomial (Fin n) k) (i : ℤ) :
    Nonempty (HcOf k ℓ G (kummerPushforwardConst k ℓ G hk) i ≃ₗ[ZMod ℓ]
      (HcOf k ℓ G (Kummer.constSheaf ℓ (Kummer.U k G)) i × Kummer.Hc k ℓ G hk i)) := by
  obtain ⟨e⟩ := nonempty_kummerPushforwardConst_iso_biprod (ℓ := ℓ) hℓ2 hk G
  let F := DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) 0
  haveI : F.Additive := inferInstance
  haveI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  exact nonempty_Hc_linearEquiv_prod_of_iso_biprod k (Kummer.toSpec G)
    (Kummer.compactification k G) (ZMod ℓ) i _ _ _ (F.mapIso e ≪≫ F.mapBiprod _ _)

/-- `H_c(𝔾_m, L_x) = 0` in all degrees, `𝔾_m = U_x`
(`L_x` the Kummer sheaf of the identity character; also for `ℓ = p`). `π_*Λ = Λ ⊕ L`
for `π : x ↦ x²`, `H_c(𝔾_m, π_*Λ) ≅ H_c(𝔾_m, Λ)`, so by finite dimensions the summand `L` has no
cohomology. -/
theorem subsingleton_Hc_X_one [IsAlgClosed k] (hℓ2 : ℓ ≠ 2)
    (hk : ringChar k ≠ 2) (j : ℤ) :
    Subsingleton (Kummer.Hc k ℓ (X 0 : MvPolynomial (Fin 1) k) hk j) := by
  have hA := finite_HcOf_constSheaf_X_one (k := k) (ℓ := ℓ) hk j
  have hL : Module.Finite (ZMod ℓ) (Kummer.Hc k ℓ (X 0 : MvPolynomial (Fin 1) k) hk j) :=
    Kummer.finite_Hc ℓ _ hk j
  obtain ⟨e1⟩ := nonempty_HcOf_pushforwardConst_X_one (k := k) (ℓ := ℓ) hk j
  obtain ⟨e2⟩ := nonempty_HcOf_pushforwardConst_equiv_prod (k := k) (ℓ := ℓ) hℓ2 hk
    (X 0 : MvPolynomial (Fin 1) k) j
  have h := (e2.symm.trans e1).finrank_eq
  rw [Module.finrank_prod] at h
  have h0 : Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (X 0 : MvPolynomial (Fin 1) k) hk j) = 0 := by
    omega
  exact Module.finrank_zero_iff.1 h0

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The scheme iso `𝔾_m ×_k U_G ⟶ U_{x_0 G}` (Spec of the ring iso `ringEquivm`). -/
noncomputable def GmProd.sigmaMul {n : ℕ} (G : MvPolynomial (Fin n) k) :
    GmProd G ⟶ Kummer.U k (X 0 * liftSucc G) :=
  (pullbackSpecIso k (RingB1 (k := k)) (RingB2 G)).hom ≫
    Spec.map (CommRingCat.ofHom ((ringEquivm G).symm : RingAm G ≃ₐ[k] _).toRingEquiv.toRingHom)

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The multiplicative variant `GmProd.sigmaMul G` of the comparison map is an isomorphism of schemes. -/
instance GmProd.isIso_sigmaMul {n : ℕ} (G : MvPolynomial (Fin n) k) :
    IsIso (GmProd.sigmaMul G) :=
  have : IsIso (Spec.map (CommRingCat.ofHom
      ((ringEquivm G).symm : RingAm G ≃ₐ[k] _).toRingEquiv.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
      ((ringEquivm G).symm : RingAm G ≃ₐ[k] _).toRingEquiv).hom))
  inferInstanceAs (IsIso (_ ≫ _))

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- **Geometric identification** `U_{x_0 G} ≅ 𝔾_m ×_k U_G` over `Spec k`
(`Spec` of `k[x][1/(x_0 G)] ≅ k[x_0,x_0⁻¹] ⊗_k k[x][1/G]`, cf. `GmProd.sigma` for `x_0² G`), under
which `L_{x_0 G} = pr₁⁻¹ L_{x_0} ⊗ pr₂⁻¹ L_G` (`QuadraticCoverMul.quadraticCoverCharacter_mul`). -/
theorem exists_iso_GmProd_kummerSheaf_mul [IsAlgClosed k]
    (hk : ringChar k ≠ 2) {n : ℕ} (G : MvPolynomial (Fin n) k) :
    ∃ (σ : GmProd G ⟶ Kummer.U k (X 0 * liftSucc G)) (_ : IsIso σ),
      σ ≫ Kummer.toSpec (X 0 * liftSucc G) = GmProd.toSpec G ∧
      Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) σ).obj
          (Kummer.kummerSheaf k ℓ (X 0 * liftSucc G) hk) ≅
        ((etaleModuleTensor.{u, 0} (ZMod ℓ) (GmProd G)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.fst
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj
            (Kummer.kummerSheaf k ℓ (X 0 : MvPolynomial (Fin 1) k) hk))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj
            (Kummer.kummerSheaf k ℓ G hk))) := by
  have hψF1 : ∀ b, (ringEquivm G).symm (ringF1m G b) = incL G b := fun b => by
    have := (ringEquivm G).symm_apply_apply (incL G b)
    rw [show ringEquivm G (incL G b) = ringF1m G b from ringPhi_incLm G b] at this
    exact this
  have hψF2 : ∀ b, (ringEquivm G).symm (ringF2m G b) = incR G b := fun b => by
    have := (ringEquivm G).symm_apply_apply (incR G b)
    rw [show ringEquivm G (incR G b) = ringF2m G b from ringPhi_incRm G b] at this
    exact this
  have hσ1 : GmProd.sigmaMul G ≫ Spec.map (CommRingCat.ofHom (ringF1m G).toRingHom) =
      CategoryTheory.Limits.pullback.fst (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
        (Kummer.toSpec G) := by
    rw [GmProd.sigmaMul, Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (ringF1m G).toRingHom ≫
        CommRingCat.ofHom ((ringEquivm G).symm : RingAm G ≃ₐ[k] _).toRingEquiv.toRingHom =
        CommRingCat.ofHom (incL G).toRingHom := by
      refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
      exact hψF1 b
    rw [this]
    rw [← cancel_epi (pullbackSpecIso k (RingB1 (k := k)) (RingB2 G)).inv, Iso.inv_hom_id_assoc,
      pullbackSpecIso_inv_fst]
    rfl
  have hσ2 : GmProd.sigmaMul G ≫ Spec.map (CommRingCat.ofHom (ringF2m G).toRingHom) =
      CategoryTheory.Limits.pullback.snd (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k))
        (Kummer.toSpec G) := by
    rw [GmProd.sigmaMul, Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (ringF2m G).toRingHom ≫
        CommRingCat.ofHom ((ringEquivm G).symm : RingAm G ≃ₐ[k] _).toRingEquiv.toRingHom =
        CommRingCat.ofHom (incR G).toRingHom := by
      refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
      exact hψF2 b
    rw [this]
    rw [← cancel_epi (pullbackSpecIso k (RingB1 (k := k)) (RingB2 G)).inv, Iso.inv_hom_id_assoc,
      pullbackSpecIso_inv_snd]
    rfl
  have hq2 : Spec.map (CommRingCat.ofHom (ringF2m G).toRingHom) ≫ Kummer.toSpec G =
      Kummer.toSpec (X 0 * liftSucc G) := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun b => (ringF2m G).commutes b)
  refine ⟨GmProd.sigmaMul G, inferInstance, ?_, ?_⟩
  · rw [GmProd.toSpec, ← hσ2, Category.assoc, hq2]
  · by_cases hG0 : G = 0
    · subst hG0
      have h := IsLocalization.Away.algebraMap_isUnit
        (S := RingAm (0 : MvPolynomial (Fin n) k)) (X 0 * liftSucc (0 : MvPolynomial (Fin n) k))
      simp only [map_zero, mul_zero, isUnit_zero_iff] at h
      haveI : Subsingleton (RingAm (0 : MvPolynomial (Fin n) k)) := subsingleton_of_zero_eq_one h
      haveI : IsEmpty (Kummer.U k (X 0 * liftSucc (0 : MvPolynomial (Fin n) k))) :=
        inferInstanceAs (IsEmpty (PrimeSpectrum (RingAm (0 : MvPolynomial (Fin n) k))))
      haveI : IsEmpty (GmProd (0 : MvPolynomial (Fin n) k)) :=
        Function.isEmpty (GmProd.sigmaMul (0 : MvPolynomial (Fin n) k)).base
      exact ⟨(isZero_etaleModules_of_isEmpty (ZMod ℓ) _ _).iso
        (isZero_etaleModules_of_isEmpty (ZMod ℓ) _ _)⟩
    · have hne : (X 0 * liftSucc G : MvPolynomial (Fin (n + 1)) k) ≠ 0 :=
        mul_ne_zero (X_ne_zero 0) (fun h => hG0 (rename_injective _ (Fin.succ_injective _)
          (by simpa using h)))
      haveI := PrincipalOpenRing.connectedSpace hne
      have ha := isUnit_X0_RingAm G
      have hb := isUnit_liftSucc_RingAm G
      have h2 := Kummer.isUnit_two k (X 0 * liftSucc G) hk
      obtain ⟨em⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_kummerSheafN_mul_iso ℓ h2 ha hb
      obtain ⟨eL1⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_inverseImage_kummerSheafN_iso ℓ
        (ringF1m G).toRingHom (algebraMap (MvPolynomial (Fin 1) k) (RingB1 (k := k)) (X 0))
        (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (X 0)) (by
          show ringF1m G _ = _
          rw [ringF1_algebraMapm]; simp)
      obtain ⟨eL2⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_inverseImage_kummerSheafN_iso ℓ
        (ringF2m G).toRingHom (algebraMap (MvPolynomial (Fin n) k) (RingB2 G) G)
        (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (liftSucc G)) (by
          show ringF2m G _ = _
          rw [ringF2_algebraMapm])
      have c1 := (etaleModuleInverseImageCompIso.{u, 0} (ZMod ℓ)
        (GmProd.sigmaMul G) (Spec.map (CommRingCat.ofHom (ringF1m G).toRingHom))).app
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin 1) k) (RingB1 (k := k)) (X 0)))
      have c2 := (etaleModuleInverseImageCompIso.{u, 0} (ZMod ℓ)
        (GmProd.sigmaMul G) (Spec.map (CommRingCat.ofHom (ringF2m G).toRingHom))).app
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin n) k) (RingB2 G) G))
      rw [hσ1] at c1
      rw [hσ2] at c2
      have e0 : Kummer.kummerSheaf k ℓ (X 0 * liftSucc G) hk ≅
          ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (X 0) *
              algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (liftSucc G)) :=
        eqToIso (by rw [← map_mul]; rfl)
      letI := Stacks.EtaleCohomology.etaleModuleMonoidalCategory.{u, 0} (ZMod ℓ) (GmProd G)
      exact ⟨(etaleModuleInverseImage.{u, 0} (ZMod ℓ) (GmProd.sigmaMul G)).mapIso
          (e0 ≪≫ em) ≪≫
        ChowlaAndTwinPrimeOverFqT.etaleModuleInverseImageTensorIso (ZMod ℓ) _ _ _ ≪≫
        MonoidalCategory.tensorIso
          (((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (GmProd.sigmaMul G)).mapIso eL1.symm) ≪≫
            c1.symm)
          (((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (GmProd.sigmaMul G)).mapIso eL2.symm) ≪≫
            c2.symm)⟩

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- Künneth vanishing for compact support over an algebraically closed
field, torsion coefficients: since `H_c(𝔾_m, L_{x₀}) = 0` in all degrees,
`H_c(𝔾_m ×_k U_G, pr₁⁻¹ L_{x₀} ⊗ pr₂⁻¹ B) = 0` (LEAD: specialised from an arbitrary `A`, which was false:
`A = Λ` has `H^1_c(𝔾_m) = H^2_c(𝔾_m) = Λ`). -/
theorem subsingleton_Hc_GmProd_tensor [IsAlgClosed k]
    (hk : ringChar k ≠ 2)
    (h : ∀ j : ℤ, Subsingleton (Kummer.Hc k ℓ (X 0 : MvPolynomial (Fin 1) k) hk j))
    {n : ℕ} (G : MvPolynomial (Fin n) k)
    (j : CompactificationOf (Over.mk (GmProd.toSpec G)))
    (B : EtaleModules.{u, 0} (ZMod ℓ) (Kummer.U k G)) (i : ℤ) :
    Subsingleton ((compactlySupportedCohomologyGroup k (GmProd.toSpec G) j (ZMod ℓ) i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (((etaleModuleTensor.{u, 0} (ZMod ℓ) (GmProd G)).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.fst
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj
              (Kummer.kummerSheaf k ℓ (X 0 : MvPolynomial (Fin 1) k) hk))).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
            (CategoryTheory.Limits.pullback.snd
              (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (Kummer.toSpec G))).obj B)))) :=
  ChowlaDraft.PR2.subsingleton_Hc_pullback_kummer_tensor hk h G j B i

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- **(Sorried, task)** Künneth for `U_{x_0 G} = 𝔾_m × U_G`: with
`L_{x_0 G} = pr₁^* L_{x_0} ⊗ pr₂^* L_G` (`QuadraticCoverMul.quadraticCoverCharacter_mul`) and the
Künneth formula for compact support over an algebraically closed field (torsion coefficients),
`H^i_c(U_{x_0 G}) ≅ ⊕_{a+b=i} H^a_c(𝔾_m, L_{x_0}) ⊗ H^b_c(U_G, L_G)` (plus Tor terms), so it
vanishes if `H_c(𝔾_m, L_{x_0})` does. -/
theorem subsingleton_Hc_X_mul_of_subsingleton [IsAlgClosed k]
    (hk : ringChar k ≠ 2)
    (h : ∀ j : ℤ, Subsingleton (Kummer.Hc k ℓ (X 0 : MvPolynomial (Fin 1) k) hk j))
    {n : ℕ} (G : MvPolynomial (Fin n) k) (i : ℤ) :
    Subsingleton (Kummer.Hc k ℓ (X 0 * liftSucc G) hk i) := by
  obtain ⟨σ, hσ, hcomp, ⟨hF⟩⟩ := exists_iso_GmProd_kummerSheaf_mul (ℓ := ℓ) hk G
  let j : CompactificationOf (Over.mk (GmProd.toSpec G)) :=
    (hasCompactification_of_compactSpace_quasiSeparatedSpace (GmProd.toSpec G)).choose
  obtain ⟨iso₁⟩ := Kummer.nonempty_compactlySupportedCohomologyGroup_iso_of_iso ℓ
    (Fact.out : ℓ.Prime).pos σ (Kummer.toSpec (X 0 * liftSucc G)) (GmProd.toSpec G) hcomp
    (Kummer.compactification k _) j (Kummer.kummerSheaf k ℓ _ hk) _ hF i
  have hs := subsingleton_Hc_GmProd_tensor (ℓ := ℓ) hk h G j (Kummer.kummerSheaf k ℓ G hk) i
  have e := (Kummer.HcIsoOfCompactification (ℓ := ℓ) (X 0 * liftSucc G) hk i
    (Kummer.compactification k _)).symm.toLinearEquiv.toEquiv.trans iso₁.toLinearEquiv.toEquiv
  haveI := hs
  exact e.subsingleton

/-- Künneth for `𝔾_m × U_G = U_{x_0 G}`: `H_c(𝔾_m, L_{x_0}) = 0`
(the Kummer sheaf of the identity character of `𝔾_m`), hence `H^i_c(U_{x_0 G}, L_{x_0 G}) = 0`. -/
theorem subsingleton_Hc_X_mul [IsAlgClosed k] (hℓ2 : ℓ ≠ 2)
    (hk : ringChar k ≠ 2) {n : ℕ} (G : MvPolynomial (Fin n) k) (i : ℤ) :
    Subsingleton (Kummer.Hc k ℓ (X 0 * liftSucc G) hk i) :=
  subsingleton_Hc_X_mul_of_subsingleton hk (subsingleton_Hc_X_one hℓ2 hk) G i

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- Künneth for `𝔾_m × U_G = U_{x_0² G}` with the pulled back sheaf:
`H_c(𝔾_m, Λ) = Λ[-1] ⊕ Λ[-2]`, so `H^i_c(U_{x_0² G}) ≅ H^{i-1}_c(U_G) ⊕ H^{i-2}_c(U_G)`.
Reduced to `exists_iso_GmProd_kummerSheaf` and `nonempty_Hc_GmProd_equiv`. -/
theorem nonempty_Hc_X_sq_mul_equiv [IsAlgClosed k] [NeZero (ℓ : k)]
    (hk : ringChar k ≠ 2) {n : ℕ} (G : MvPolynomial (Fin n) k) (i : ℤ) :
    Nonempty (Kummer.Hc k ℓ (X 0 ^ 2 * liftSucc G) hk i ≃ₗ[ZMod ℓ]
      (Kummer.Hc k ℓ G hk (i - 1) × Kummer.Hc k ℓ G hk (i - 2))) := by
  obtain ⟨σ, hσ, hcomp, ⟨hF⟩⟩ := exists_iso_GmProd_kummerSheaf (ℓ := ℓ) hk G
  -- `P := GmProd G`; compactification of `P` over `Spec k`.
  have : CompactSpace (GmProd G) := inferInstance
  have : QuasiSeparatedSpace (GmProd G) := inferInstance
  let j : CompactificationOf (Over.mk (GmProd.toSpec G)) :=
    (hasCompactification_of_compactSpace_quasiSeparatedSpace (GmProd.toSpec G)).choose
  obtain ⟨iso₁⟩ := Kummer.nonempty_compactlySupportedCohomologyGroup_iso_of_iso ℓ
    (Fact.out : ℓ.Prime).pos σ (Kummer.toSpec (X 0 ^ 2 * liftSucc G)) (GmProd.toSpec G) hcomp
    (Kummer.compactification k _) j (Kummer.kummerSheaf k ℓ _ hk) _ hF i
  obtain ⟨iso₂⟩ := nonempty_Hc_GmProd_equiv (ℓ := ℓ) G j (Kummer.kummerSheaf k ℓ G hk) i
  exact ⟨iso₁.toLinearEquiv.trans iso₂⟩

end LocalModel
end ChowlaDraft
