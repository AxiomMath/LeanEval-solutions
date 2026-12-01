module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SeparatedCohomologicalDimensionBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.VCoveringRefinement

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Artin vanishing for lisse sheaves on an affine variety over an algebraically closed field

Leaf 5 of the Artin vanishing route (see `ArtinVanishing.lean`): for `X` affine, locally of finite
type over an algebraically closed field `K` with `dim X ≤ n`, `F` a finite type locally constant
sheaf of `ℤ/ℓ`-modules and `G` any sheaf of `ℤ/ℓ`-modules on `X_ét`, `Ext^q_X(F, G) = 0` for
`q > n`.

Proof: `H^q(T, K) = Ext^q(ℤ/ℓ, K) = 0` for `q > n` on every affine `T` of dimension `≤ n` finite
type over `K` by Artin vanishing (Tag 0F0V, `cd(Spec K) = 0`); the finite étale covers `T` of the
connected components `W` of `X` are affine since `W` is clopen in the affine `X`.  The reduction
to such `T` is `Stacks.EtaleCohomology.subsingleton_ext_of_isFiniteTypeLocallyConstant`, copied
below with the extra hypothesis that `W` is clopen (the original quantifies over all connected
opens `W`, which need not be affine).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology.ExtensionTorsor
open ZeroObject

universe u

namespace DirichletWeylBound.CharSum.PV

open Stacks.EtaleCohomology

attribute [local instance] moduleCat_hasLimitsOfSize
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

/-- In a space with finitely many connected components, every union of components is open. -/
private theorem isOpen_preimage_connectedComponentsMk_of_finite {α : Type*} [TopologicalSpace α]
    [Finite (_root_.ConnectedComponents α)] (S : Set (_root_.ConnectedComponents α)) :
    IsOpen (ConnectedComponents.mk ⁻¹' S) := by
  rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
  refine isOpen_biUnion fun c _ ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite x

section Vanishing

variable {p : ℕ} [Fact p.Prime]

/-- `Ext^q(j_{W!} F|_W, G) = 0` for `F` lisse and a connected open `W`, from the vanishing of
`Ext^q(ℤ/p_T, -)` on the finite étale covers `T` of `W`. -/
private theorem subsingleton_ext_etaleModuleExtensionByZeroOfRestriction_of_connectedSpace
    {X : Scheme.{u}} (q : ℕ) (W : X.Opens) [ConnectedSpace W]
    (hvan : ∀ (T : Scheme.{u}) (π : T ⟶ W) [IsFinite π] [Etale π]
      (K : EtaleModules.{u, 0} (ZMod p) T), Subsingleton (Ext (unitSheaf (X := T) p) K q))
    (F : EtaleModules.{u, 0} (ZMod p) X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod p) X.smallEtaleTopology F)
    (G : EtaleModules.{u, 0} (ZMod p) X) :
    Subsingleton
      (Ext ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod p) W.ι).obj F) G q) := by
  have hFW : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod p)
      W.toScheme.smallEtaleTopology ((etaleModuleRestriction.{u, 0} (ZMod p) W.ι).obj F) :=
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ (ZMod p)
      ((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod p) W.ι).app F)
      (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom W.ι (ZMod p) F hF)
  have := subsingleton_ext_of_isFiniteTypeLocallyConstant_of_connectedSpace q
    hvan _ hFW ((etaleModuleRestriction.{u, 0} (ZMod p) W.ι).obj G)
  exact (Stacks.ExtAdjunction.extMap_bijective (etaleModuleExtensionByZeroAdj.{u, 0} (ZMod p)
    W.ι) _ G q).2.subsingleton

/-- **`Ext^q(F, G) = 0` for `F` lisse, on a scheme with finitely many connected components**,
from the vanishing of `Ext^q(ℤ/p_T, -)` on the finite étale covers `T` of its connected
components.  This is `Stacks.EtaleCohomology.subsingleton_ext_of_isFiniteTypeLocallyConstant`
with the vanishing hypothesis only required over the *clopen* connected `W`. -/
theorem subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isClopen {X : Scheme.{u}}
    [Finite (_root_.ConnectedComponents X)] (q : ℕ)
    (hvan : ∀ (W : X.Opens) [ConnectedSpace W], IsClopen (W : Set X) →
      ∀ (T : Scheme.{u}) (π : T ⟶ W) [IsFinite π]
      [Etale π] (K : EtaleModules.{u, 0} (ZMod p) T),
        Subsingleton (Ext (unitSheaf (X := T) p) K q))
    (F : EtaleModules.{u, 0} (ZMod p) X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod p) X.smallEtaleTopology F)
    (G : EtaleModules.{u, 0} (ZMod p) X) : Subsingleton (Ext F G q) := by
  have : DecidableEq (_root_.ConnectedComponents X) := Classical.decEq _
  have := Fintype.ofFinite (_root_.ConnectedComponents X)
  let WS : Set (_root_.ConnectedComponents X) → X.Opens :=
    fun S ↦ ⟨_, isOpen_preimage_connectedComponentsMk_of_finite S⟩
  have hmem : ∀ (S : Set (_root_.ConnectedComponents X)) (x : X),
      x ∈ WS S ↔ ConnectedComponents.mk x ∈ S := fun _ _ ↦ Iff.rfl
  have hone : ∀ c : _root_.ConnectedComponents X, Subsingleton (Ext
      ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod p) (WS {c}).ι).obj F) G q) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hW : ((WS {ConnectedComponents.mk x} : X.Opens) : Set X) = connectedComponent x :=
      connectedComponents_preimage_singleton
    have : ConnectedSpace (WS {ConnectedComponents.mk x}) := by
      have h := isConnected_connectedComponent (x := x)
      rw [← hW] at h
      exact isConnected_iff_connectedSpace.1 h
    have hclo : IsClopen ((WS {ConnectedComponents.mk x} : X.Opens) : Set X) := by
      rw [hW]
      exact ⟨isClosed_connectedComponent,
        Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite x⟩
    exact subsingleton_ext_etaleModuleExtensionByZeroOfRestriction_of_connectedSpace q
      (WS {ConnectedComponents.mk x}) (hvan _ hclo) F hF G
  have hfin : ∀ S : Finset (_root_.ConnectedComponents X), Subsingleton (Ext
      ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod p) (WS ↑S).ι).obj F) G q) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      exact subsingleton_ext_of_isZero_left
        (isZero_etaleModuleExtensionByZeroOfRestriction_of_forall_notMem (ZMod p)
          (WS ↑(∅ : Finset (_root_.ConnectedComponents X)))
          (fun x hx ↦ by simpa using (hmem _ x).1 hx) F) G
    | cons c S hc ih =>
      have hsup : WS ↑(Finset.cons c S hc) = WS {c} ⊔ WS ↑S := by
        ext x
        rw [TopologicalSpace.Opens.coe_sup, Set.mem_union]
        show ConnectedComponents.mk x ∈ (↑(Finset.cons c S hc) : Set _) ↔
          ConnectedComponents.mk x ∈ ({c} : Set _) ∨ ConnectedComponents.mk x ∈ (↑S : Set _)
        simp only [Finset.coe_cons, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
      have hinf : ∀ x : X, x ∉ WS {c} ⊓ WS ↑S := by
        intro x hx
        rw [TopologicalSpace.Opens.mem_inf, hmem, hmem] at hx
        rw [Set.mem_singleton_iff.1 hx.1] at hx
        exact hc hx.2
      rw [hsup]
      exact subsingleton_ext_X₃_of_shortExact_of_isZero
        (Purity.shortExact_relativeCover (ZMod p) (WS {c}) (WS ↑S) F)
        (isZero_etaleModuleExtensionByZeroOfRestriction_of_forall_notMem (ZMod p) _ hinf F) G
        (subsingleton_ext_biprod _ _ G (hone c) ih)
  have := isIso_etaleModuleExtensionByZeroAdj_counit_of_forall_mem (ZMod p)
    (WS ↑(Finset.univ : Finset (_root_.ConnectedComponents X)))
    (fun x ↦ (hmem _ x).2 (Finset.mem_coe.2 (Finset.mem_univ _))) F
  exact AdequateFunctor.subsingleton_ext_of_iso_left
    (asIso ((etaleModuleExtensionByZeroAdj.{u, 0} (ZMod p)
      (WS ↑(Finset.univ : Finset (_root_.ConnectedComponents X))).ι).counit.app F)) q (hfin _)

end Vanishing

/-- **Artin vanishing at the constant sheaf**: `H^q(T, G) = Ext^q(ℤ/ℓ, G) = 0` for `q > n`, for
`T` affine, locally of finite type over an algebraically closed field with `dim T ≤ n`. -/
theorem subsingleton_ext_unitSheaf_of_isAffine (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K]
    [IsAlgClosed K] (T : Scheme.{u}) [IsAffine T] (p : T ⟶ Spec (.of K))
    [LocallyOfFiniteType p] (n : ℕ) (hn : topologicalKrullDim T ≤ n)
    (G : EtaleModules.{u, 0} (ZMod ℓ) T) (q : ℕ) (hq : n < q) :
    Subsingleton (Ext (unitSheaf (X := T) ℓ) G q) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hcd : Scheme.etaleCohomologicalDimension T ≤ n := by
    refine (Scheme.etaleCohomologicalDimension_le_add_of_topologicalKrullDim_le K T p n hn).trans ?_
    have := Scheme.etaleCohomologicalDimension_spec_le_zero_of_isSepClosed K
    rw [le_zero_iff.1 this, add_zero]
  have hH : Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian T (ZMod ℓ)).obj G) q) :=
    (Scheme.etaleCohomologicalDimension_le_iff T n).1 hcd _
      (torsionSheafProperty_etaleModuleUnderlyingAbelian_zmod ℓ G) q (by exact_mod_cast hq)
  exact (extForgetSheafHAddEquiv (ZMod ℓ) T G q).toEquiv.subsingleton

/-- **Artin vanishing for lisse sheaves** (Tag 0F0V + finite étale trivialisation): for `X` affine,
locally of finite type over an algebraically closed field `K`, with `dim X ≤ n`, `F` a finite type
locally constant sheaf of `ℤ/ℓ`-modules and `G` any sheaf of `ℤ/ℓ`-modules on `X_ét`,
`Ext^q_X(F, G) = 0` for `q > n`. -/
theorem subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isAffine (ℓ : ℕ) [Fact ℓ.Prime]
    (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u}) [IsAffine X] (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] (n : ℕ) (hn : topologicalKrullDim X ≤ n)
    (F G : EtaleModules.{u, 0} (ZMod ℓ) X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) X.smallEtaleTopology F)
    (q : ℕ) (hq : n < q) : Subsingleton (Ext F G q) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := {}
  have := Stacks.AlgebraicGeometry.ProperGeomConnected.finite_connectedComponents_of_noetherianSpace
    (α := X)
  refine subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isClopen q
    (fun W _ hW T π _ _ M ↦ ?_) F hF G
  have : IsAffine W.toScheme := isAffine_of_isClopen W hW
  have : IsAffine T := isAffine_of_isAffineHom π
  exact subsingleton_ext_unitSheaf_of_isAffine ℓ K T (π ≫ W.ι ≫ p) n
    ((topologicalKrullDim_le_of_etale (π ≫ W.ι)).trans hn) M q hq

end DirichletWeylBound.CharSum.PV
