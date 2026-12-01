module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.ArtinVanishing.AffineLisseExt
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.ArtinVanishing.Duality
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.ArtinVanishing.ExtShriekAdjunction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelPoincareDuality

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`, `S` smooth affine irreducible of dimension `d`

Assembly of steps 3–5 of the Artin vanishing route (see `ArtinVanishing.lean`): Poincaré duality
(`Duality.lean`), `Ext^q_{S̄}(j_! F, j_! Λ) ≅ Ext^q_S(F, Λ)` (`ExtShriekAdjunction.lean`) and
Artin vanishing (`AffineLisseExt.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum.PV

attribute [local instance] HasDerivedCategory.standard

/-- **`Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`**, for `S` smooth affine irreducible of relative
dimension `d` over an algebraically closed field `K` (`ℓ` invertible), `j : S → S̄` a
compactification of dimension `≤ d` and `F` a locally constant sheaf of finite type of `ℤ/ℓ`-modules
on `S`. -/
theorem subsingleton_ext_unitSheaf_extensionByZero_of_lt_dim_affine_of_irreducible (ℓ : ℕ) [Fact
    ℓ.Prime]
    (K : Type u) [Field K] [IsAlgClosed K] (hℓ : IsUnit (ℓ : K)) (d : ℕ)
    {S : Scheme.{u}} [IsAffine S] (q : S ⟶ Spec (.of K)) [SmoothOfRelativeDimension d q]
    [TopologicalSpace.NoetherianSpace S] [IrreducibleSpace S]
    (jS : CompactificationOf (Over.mk q)) (hdim : topologicalKrullDim jS.space ≤ d)
    (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) i) := by
  have : Smooth q := SmoothOfRelativeDimension.smooth d q
  have : LocallyOfFiniteType q := inferInstance
  have hS : topologicalKrullDim S ≤ d := by
    have : Nonempty S := IrreducibleSpace.toNonempty
    exact (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d q).le
  refine subsingleton_ext_unitSheaf_extensionByZero_of_subsingleton_ext ℓ K hℓ d q jS hdim F hF i
    (2 * d - i) (by omega) ?_
  have hsub : Subsingleton (Ext F (unitSheaf (X := S) ℓ) (2 * d - i)) :=
    subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isAffine ℓ K S q d hS F _ hF _ (by omega)
  exact (bijective_mapExtAddHom_extensionByZero (ZMod ℓ) jS.immersion F (unitSheaf (X := S) ℓ)
    (2 * d - i)).surjective.subsingleton

/-- `Ext^q(Y, A ⊞ B) = 0` when `Ext^q(Y, A) = 0` and `Ext^q(Y, B) = 0`. -/
theorem subsingleton_ext_right_biprod {C : Type*} [Category C] [Abelian C] [HasExt C]
    (Y A B : C) {q : ℕ} (hA : Subsingleton (Ext Y A q)) (hB : Subsingleton (Ext Y B q)) :
    Subsingleton (Ext Y (A ⊞ B) q) := by
  let S := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd biprod.inl_snd
  have hS : S.ShortExact := ShortComplex.Splitting.shortExact
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ Y hS x (Subsingleton.elim _ _)
  rw [← hx₁, Subsingleton.elim x₁ 0, Ext.zero_comp]

/-- `Ext^q(Y, Z) = 0` for a zero object `Z`. -/
theorem subsingleton_ext_of_isZero_right {C : Type*} [Category C] [Abelian C] [HasExt C] {Z : C}
    (hZ : IsZero Z) (Y : C) {q : ℕ} : Subsingleton (Ext Y Z q) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  rw [← Ext.comp_mk₀_id z, hZ.eq_of_src (𝟙 Z) 0, Ext.mk₀_zero, Ext.comp_zero]

/-- In a space with finitely many connected components, every union of components is open. -/
theorem isOpen_preimage_connectedComponentsMk_of_finite' {α : Type*} [TopologicalSpace α]
    [Finite (_root_.ConnectedComponents α)] (S : Set (_root_.ConnectedComponents α)) :
    IsOpen (ConnectedComponents.mk ⁻¹' S) := by
  rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
  refine isOpen_biUnion fun c _ ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite x

/-- `Ext^q(Y, X₃) = 0` for a short exact sequence with `X₁ = 0` once `Ext^q(Y, X₂) = 0`. -/
theorem subsingleton_ext_right_X₃_of_shortExact_of_isZero {C : Type*} [Category C] [Abelian C]
    [HasExt C] {S : ShortComplex C} (hS : S.ShortExact) (h₁ : IsZero S.X₁) (Y : C) {q : ℕ}
    (h₂ : Subsingleton (Ext Y S.X₂ q)) : Subsingleton (Ext Y S.X₃ q) := by
  have := hS.exact.mono_g (h₁.eq_of_src _ _)
  have := hS.epi_g
  have : IsIso S.g := isIso_of_mono_of_epi _
  exact subsingleton_ext_of_iso_right (asIso S.g).symm q h₂

/-- **Leaf (components of `S`)**: `Ext^i_{S̄}(Λ, j_! F) = 0` for `i < d`, `S` smooth affine of
relative dimension `d` over an algebraically closed field, *not necessarily irreducible*.
`S` is the finite disjoint union of its connected (= irreducible, as `S` is smooth) clopen
components `W_c`, and `F = ⨁ (ι_c)_! (F|_{W_c})`, so `j_! F = ⨁ (j ι_c)_! (F|_{W_c})`
(finite induction using the relative Mayer–Vietoris sequence); each `j ∘ ι_c : W_c → S̄` is a
compactification of the irreducible affine smooth `W_c` of dimension `≤ d`, so
`subsingleton_ext_unitSheaf_extensionByZero_of_lt_dim_affine_of_irreducible` applies. -/
theorem subsingleton_ext_unitSheaf_extensionByZero_of_lt_dim_affine (ℓ : ℕ) [Fact ℓ.Prime]
    (K : Type u) [Field K] [IsAlgClosed K] (hℓ : IsUnit (ℓ : K)) (d : ℕ)
    {S : Scheme.{u}} [IsAffine S] (q : S ⟶ Spec (.of K)) [SmoothOfRelativeDimension d q]
    [TopologicalSpace.NoetherianSpace S]
    (jS : CompactificationOf (Over.mk q)) (hdim : topologicalKrullDim jS.space ≤ d)
    (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i : ℕ) (hi : i < d) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) i) := by
  classical
  set Φ := etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion with hΦ
  have : Φ.Additive := etaleModuleExtensionByZero_additive (ZMod ℓ) jS.immersion
  have : PreservesFiniteLimits Φ := inferInstance
  have : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBinaryProducts Φ
  have : Smooth q := SmoothOfRelativeDimension.smooth d q
  have : LocallyOfFiniteType q := inferInstance
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian q
  have : LocallyConnectedSpace S :=
    (isLocallyNoetherianSpace_of_isLocallyNoetherian S).locallyConnectedSpace S
  have : Finite (_root_.ConnectedComponents S) := inferInstance
  have := Fintype.ofFinite (_root_.ConnectedComponents S)
  let WS : Set (_root_.ConnectedComponents S) → S.Opens :=
    fun T ↦ ⟨_, isOpen_preimage_connectedComponentsMk_of_finite' T⟩
  have hmem : ∀ (T : Set (_root_.ConnectedComponents S)) (x : S),
      x ∈ WS T ↔ ConnectedComponents.mk x ∈ T := fun _ _ ↦ Iff.rfl
  have hone : ∀ c : _root_.ConnectedComponents S, Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      (Φ.obj ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) (WS {c}).ι).obj F)) i) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hW : ((WS {ConnectedComponents.mk x} : S.Opens) : Set S) = connectedComponent x :=
      connectedComponents_preimage_singleton
    set W := WS {ConnectedComponents.mk x} with hWdef
    have hconn : ConnectedSpace W := by
      have h := isConnected_connectedComponent (x := x)
      rw [← hW] at h
      exact isConnected_iff_connectedSpace.1 h
    have hcl : IsClosed (Set.range W.ι.base) := by
      rw [Scheme.Opens.range_ι, hW]; exact isClosed_connectedComponent
    have hcl' : IsClosed (W : Set S) := by rw [hW]; exact isClosed_connectedComponent
    have : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion W.ι hcl
    have : IsAffine W.toScheme := isAffine_of_isAffineHom W.ι
    have hsmd : SmoothOfRelativeDimension (0 + d) (W.ι ≫ q) :=
      smoothOfRelativeDimension_comp (n := 0) (m := d) W.ι q
    rw [zero_add] at hsmd
    have : Smooth (W.ι ≫ q) := SmoothOfRelativeDimension.smooth d _
    have : CompactSpace W := isCompact_iff_compactSpace.1 (hcl'.isCompact)
    have : IrreducibleSpace W :=
      irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace (W.ι ≫ q)
    have : TopologicalSpace.NoetherianSpace W := TopologicalSpace.NoetherianSpace.set _
    let jhom : Over.mk (W.ι ≫ q) ⟶ jS.obj.right :=
      Over.homMk (W.ι ≫ jS.immersion) (by simp [CompactificationOf.immersion])
    let jW : CompactificationOf (Over.mk (W.ι ≫ q)) :=
      ⟨StructuredArrow.mk (Y := jS.obj.right) jhom,
        ⟨(inferInstance : IsOpenImmersion (W.ι ≫ jS.immersion)), jS.property.2⟩⟩
    have hFW : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ)
        W.toScheme.smallEtaleTopology ((etaleModuleRestriction.{u, 0} (ZMod ℓ) W.ι).obj F) :=
      Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ (ZMod ℓ)
        ((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) W.ι).app F)
        (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom W.ι (ZMod ℓ) F hF)
    have key := subsingleton_ext_unitSheaf_extensionByZero_of_lt_dim_affine_of_irreducible ℓ K hℓ d
      (W.ι ≫ q) jW hdim _ hFW i hi
    exact subsingleton_ext_of_iso_right
      (((etaleModuleExtensionByZeroCompIso.{u, 0} (ZMod ℓ) W.ι jS.immersion).app _).symm) i key
  have hfin : ∀ T : Finset (_root_.ConnectedComponents S),
      Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
        (Φ.obj ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) (WS ↑T).ι).obj F)) i) := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
      exact subsingleton_ext_of_isZero_right
        (Functor.map_isZero Φ
          (isZero_etaleModuleExtensionByZeroOfRestriction_of_forall_notMem (ZMod ℓ)
            (WS ↑(∅ : Finset (_root_.ConnectedComponents S)))
            (fun x hx ↦ by simpa using (hmem _ x).1 hx) F)) _
    | cons c T hc ih =>
      have hsup : WS ↑(Finset.cons c T hc) = WS {c} ⊔ WS ↑T := by
        ext x
        rw [TopologicalSpace.Opens.coe_sup, Set.mem_union]
        show ConnectedComponents.mk x ∈ (↑(Finset.cons c T hc) : Set _) ↔
          ConnectedComponents.mk x ∈ ({c} : Set _) ∨ ConnectedComponents.mk x ∈ (↑T : Set _)
        simp only [Finset.coe_cons, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
      have hinf : ∀ x : S, x ∉ WS {c} ⊓ WS ↑T := by
        intro x hx
        rw [TopologicalSpace.Opens.mem_inf, hmem, hmem] at hx
        rw [Set.mem_singleton_iff.1 hx.1] at hx
        exact hc hx.2
      rw [hsup]
      exact subsingleton_ext_right_X₃_of_shortExact_of_isZero
        ((Stacks.EtaleCohomology.Purity.shortExact_relativeCover (ZMod ℓ) (WS {c}) (WS ↑T)
          F).map_of_exact Φ)
        (Functor.map_isZero Φ
          (isZero_etaleModuleExtensionByZeroOfRestriction_of_forall_notMem (ZMod ℓ) _ hinf F)) _
        (subsingleton_ext_of_iso_right (Φ.mapBiprod
            ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) (WS {c}).ι).obj F)
            ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) (WS ↑T).ι).obj F)) i
          (subsingleton_ext_right_biprod _ _ _ (hone c) ih))
  have := isIso_etaleModuleExtensionByZeroAdj_counit_of_forall_mem (ZMod ℓ)
    (WS ↑(Finset.univ : Finset (_root_.ConnectedComponents S)))
    (fun x ↦ (hmem _ x).2 (Finset.mem_coe.2 (Finset.mem_univ _))) F
  exact subsingleton_ext_of_iso_right
    (Φ.mapIso (asIso ((etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ)
      (WS ↑(Finset.univ : Finset (_root_.ConnectedComponents S))).ι).counit.app F))).symm i (hfin _)

end DirichletWeylBound.CharSum.PV
