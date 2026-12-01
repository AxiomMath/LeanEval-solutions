module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Basic
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.IrreducibleU
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ArtinVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyExt
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.DenseOpenSmoothDuality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurvePointDuality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparablyClosed
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssemblyLeaves
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.IndependenceCoefficientUniverse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveRelativeDualityInputProof
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyPointClassProof
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityFibrationStepProof

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Step 4 of concentration: Poincaré duality mod `ℓ` for `H_c(U, L)`

For `W` smooth of relative dimension `e` over an algebraically closed field and `L` lisse,
`H^j_c(W, L)` is dual to `Ext^{2e-j}_W(L, Λ)` (`isZero_Hc_of_subsingleton_ext`, from
`isDualityPerfect_of_dense_open_of_smooth` with `Purity.exists_isPurityClass_of_smooth`).
For `U` the complement of a general-position arrangement, `Ext^q_U(L, -) = 0` for `q > t`
(`subsingleton_ext_of_gt`, Artin vanishing on finite étale covers of `U`), so `H^j_c(U, L) = 0` for
`j < t`.  Note that no identification `L^∨ ≅ L` is needed: Artin vanishing applies to any sheaf.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Stacks.EtaleCohomology


namespace AlgebraicGeometry

/-- A finite morphism of affine schemes does not increase the topological Krull dimension of the
source (integral ring maps are strictly monotone on primes). -/
theorem topologicalKrullDim_eq_ringKrullDim_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    topologicalKrullDim X = ringKrullDim Γ(X, ⊤) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsHomeomorph.topologicalKrullDim_eq _ (X.isoSpec.hom.homeomorph.isHomeomorph)

/-- A finite morphism of affine schemes does not increase the topological Krull dimension of the
source (integral ring maps are strictly monotone on primes). -/
theorem topologicalKrullDim_le_of_isFinite {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsFinite f] : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  have hf : f.appTop.hom.Finite := f.finite_app ⊤ (isAffineOpen_top Y)
  letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  haveI : Algebra.IsIntegral Γ(Y, ⊤) Γ(X, ⊤) := ⟨fun x => hf.to_isIntegral x⟩
  rw [topologicalKrullDim_eq_ringKrullDim_of_isAffine, topologicalKrullDim_eq_ringKrullDim_of_isAffine]
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap Γ(Y, ⊤) Γ(X, ⊤)))
    fun _ _ h ↦ Ideal.IsIntegral.comap_lt_comap h

end AlgebraicGeometry

namespace Stacks.EtaleCohomology

open ExtensionTorsor

attribute [local instance] moduleCat_hasLimitsOfSize
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

/-- In a space with finitely many connected components, every union of components is open. -/
private theorem isOpen_preimage_connectedComponentsMk_of_finite' {α : Type*} [TopologicalSpace α]
    [Finite (_root_.ConnectedComponents α)] (S : Set (_root_.ConnectedComponents α)) :
    IsOpen (ConnectedComponents.mk ⁻¹' S) := by
  rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
  refine isOpen_biUnion fun c _ ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite x

variable {p : ℕ} [Fact p.Prime]

/-- Variant of `subsingleton_ext_etaleModuleExtensionByZeroOfRestriction_of_connectedSpace`
(private in Stacks), here for a clopen connected `W`. -/
private theorem subsingleton_ext_extensionByZero_of_connectedSpace'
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

/-- **`Ext^q(F, G) = 0` for `F` lisse**, on a scheme with finitely many connected components,
from the vanishing of `Ext^q(ℤ/p_T, -)` on the finite étale covers `T` of its connected
components.  Variant of `subsingleton_ext_of_isFiniteTypeLocallyConstant` where the hypothesis is
only required for the connected components (which are clopen): for an arbitrary connected open
`W` the hypothesis is false in general (e.g. a punctured plane). -/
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
    fun S ↦ ⟨_, isOpen_preimage_connectedComponentsMk_of_finite' S⟩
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
    have hcl : IsClopen ((WS {ConnectedComponents.mk x} : X.Opens) : Set X) := by
      rw [hW]
      exact ⟨isClosed_connectedComponent, Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite x⟩
    exact subsingleton_ext_extensionByZero_of_connectedSpace' q
      (WS {ConnectedComponents.mk x}) (hvan _ hcl) F hF G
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

end Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard

/-- **Poincaré duality, vanishing form, `Ext` version, for a compactification of small dimension.**
`W` smooth irreducible of relative dimension `e` over an algebraically closed field `k`, `L` lisse,
`jc` a compactification with `dim ≤ e`.  If `Ext^{2e-i}_W(L, Λ_W) = 0` then
`Ext^i_{W̄}(Λ, j_! L) = 0`.  This is `LisseDualityOfUnitInput` (proved as `lisseDualityOfUnitInput`)
with the unconditional `PoincareDualityCore` (`poincareDualityCore_of_leaves`) and an injective
trace from `topCohomologyPointClass`. -/
theorem subsingleton_ext_extensionByZero_of_subsingleton_ext_aux {k : Type u} [Field k]
    [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) (e : ℕ) [SmoothOfRelativeDimension e f]
    [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W]
    (jc : CompactificationOf (Over.mk f)) (hdim : topologicalKrullDim jc.space ≤ e)
    (L : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hL : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      W.smallEtaleTopology (ZMod ℓ) L)
    (i : ℕ) (hi : i ≤ 2 * e)
    (hExt : Subsingleton (Ext L (ExtensionTorsor.unitSheaf (X := W) ℓ) (2 * e - i))) :
    Subsingleton (Ext (ExtensionTorsor.unitSheaf (X := jc.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj L) i) := by
  have hcore : PoincareDualityCore ℓ k :=
    poincareDualityCore_of_leaves ℓ k hℓ (properCurveRelativeDualityInput ℓ k)
  have hUPD : UnitPoincareDualityUpTo ℓ k e :=
    unitPoincareDualityUpTo_of_poincareDualityCoreAt ℓ hℓ e (fun e' _ => hcore e')
  obtain ⟨⟨φ⟩, -⟩ := topCohomologyPointClass ℓ k hℓ e W f jc
  have hdual := lisseDualityOfUnitInput ℓ k hℓ e hUPD W f jc hdim φ.toAddMonoidHom
    φ.injective L hL i (2 * e - i) (by omega)
  have : Subsingleton (Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj L)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
        (ExtensionTorsor.unitSheaf (X := W) ℓ)) (2 * e - i)) :=
    (bijective_mapExactFunctor_extensionByZero f jc ℓ _ L (2 * e - i)).surjective.subsingleton
  have : Subsingleton (Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj L)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc.immersion).obj
        (ExtensionTorsor.unitSheaf (X := W) ℓ)) (2 * e - i) →+ ZMod ℓ) := inferInstance
  exact hdual.injective.subsingleton

/-- `H^j_c(W, L) = 0` for `W` smooth and **irreducible**, from the vanishing of
`Ext^{2e-j}_W(L, Λ_W)`: independence of the compactification (to get one of dimension `≤ e`),
`H^i_c(W, L) ≅ Ext^i(Λ, j_! L)` and `subsingleton_ext_extensionByZero_of_subsingleton_ext_aux`. -/
theorem isZero_Hc_of_subsingleton_ext_of_irreducible {k : Type u} [Field k] [IsAlgClosed k]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) {W : Scheme.{u}} (f : W ⟶ Spec (.of k))
    (e : ℕ) [SmoothOfRelativeDimension e f] [TopologicalSpace.NoetherianSpace W]
    [IrreducibleSpace W] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (jc : CompactificationOf (Over.mk f)) (L : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hL : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      W.smallEtaleTopology (ZMod ℓ) L)
    (j : ℤ) (hj : j ≤ 2 * e)
    (hExt : ∀ q : ℕ, (q : ℤ) + j = 2 * e →
      Subsingleton (Ext L (ExtensionTorsor.unitSheaf (X := W) ℓ) q)) :
    IsZero ((compactlySupportedCohomologyGroup.{u, 0} k f jc (ZMod ℓ) j).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  by_cases hneg : j < 0
  · exact isZero_compactlySupportedCohomologyGroup_single_of_neg k f jc (ZMod ℓ) L j hneg
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = (i : ℤ) := ⟨j.toNat, by omega⟩
  have : CompactSpace W := inferInstance
  obtain ⟨jc', hdim⟩ := exists_compactification_topologicalKrullDim_le (k := k) e f
  have hK : isTorsionPlus.{u, 0} (ZMod ℓ) W ((DerivedCategory.Plus.singleFunctor _ 0).obj L) :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ
      (Nat.pos_of_ne_zero (NeZero.ne ℓ)) (ZMod.natCast_self ℓ) _
  let iso := (Functor.isoWhiskerRight (derivedLowerShriekCompactificationIsoUniv f jc jc' (ZMod ℓ))
    (etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k)) ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) (i : ℤ))).app
    ⟨_, hK⟩
  refine IsZero.of_iso ?_ iso
  have hsub := subsingleton_ext_extensionByZero_of_subsingleton_ext_aux ℓ hℓ f e jc' hdim L hL i
    (by omega) (hExt (2 * e - i) (by omega))
  refine ModuleCat.isZero_iff_subsingleton.2 ?_
  have e1 := compactlySupportedCohomologyGroupSingleIsoExt (ZMod ℓ) k f jc' L i
  haveI : Subsingleton ((extFunctorObj (Stacks.Cohomology.GlobalSections.constantModuleSheaf
      (ZMod ℓ) jc'.space.smallEtaleTopology) i).obj
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jc'.immersion).obj L)) := hsub
  exact e1.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- **Poincaré duality, vanishing form.**  `W` smooth of relative dimension `e` over an
algebraically closed field `k`, `ℓ` invertible in `k`, `L` lisse on `W`, `jc` a compactification.
If `Ext^{2e-j}_W(L, Λ_W) = 0` then `H^j_c(W, L) = 0`.  Proof: `H^j_c(W, L) ≅ Ext^j(Λ, j_! L)`
(`compactlySupportedCohomologyGroupSingleIsoExt`), and duality
(`isDualityPerfect_of_dense_open_of_smooth`; hypotheses from
`Purity.exists_isPurityClass_of_smooth` and induction on dimension) makes this dual to
`Ext^{2e-j}(j_! L, j_! Λ_W) = Ext^{2e-j}_W(L, Λ_W)` (exactness of `j_! ⊣ j^*`). -/
theorem isZero_Hc_of_subsingleton_ext {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) (e : ℕ)
    [SmoothOfRelativeDimension e f] [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (jc : CompactificationOf (Over.mk f)) (L : EtaleModules.{u, 0} (ZMod ℓ) W)
    (hL : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} W.smallEtaleTopology (ZMod ℓ) L)
    (j : ℤ) (hj : j ≤ 2 * e)
    (hExt : ∀ q : ℕ, (q : ℤ) + j = 2 * e →
      Subsingleton (Ext L (ExtensionTorsor.unitSheaf (X := W) ℓ) q)) :
    IsZero ((compactlySupportedCohomologyGroup.{u, 0} k f jc (ZMod ℓ) j).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L)) :=
  isZero_Hc_of_subsingleton_ext_of_irreducible ℓ hℓ f e jc L hL j hj hExt

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r)

/-- `U` is smooth of relative dimension `t` over `K` (open in `ℙ^t`). -/
instance smoothOfRelativeDimension_toSpec : SmoothOfRelativeDimension t A.toSpec := by
  have h : SmoothOfRelativeDimension t (Arrangement.ProjSpace.toSpec K t) := by
    have := Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff K t
    convert this using 1
    unfold Arrangement.ProjSpace.toSpec Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext ?_)
    show MvPolynomial.C x = GradedRing.projZeroRingHom
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K t) (MvPolynomial.C x)
    rw [GradedRing.projZeroRingHom_apply]
    exact (DirectSum.decompose_of_mem_same _
      (show MvPolynomial.C x ∈ Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K t 0 from
        (MvPolynomial.isHomogeneous_C _ x))).symm
  have : SmoothOfRelativeDimension (0 + t) (A.ι ≫ Arrangement.ProjSpace.toSpec K t) := by
    haveI : IsOpenImmersion A.ι := inferInstance
    haveI : SmoothOfRelativeDimension 0 A.ι := inferInstance
    infer_instance
  simpa using this

/-- The complement `U` of the arrangement is a noetherian topological space (it is of finite type
over a field). -/
instance noetherianSpace_U : TopologicalSpace.NoetherianSpace A.U := by
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian A.toSpec
  infer_instance

variable {A} (ℓ : ℕ) [Fact ℓ.Prime]

/-- `Ext^q_U(L, M) = 0` for `q > t`, `L` lisse, `K` algebraically closed: by
`subsingleton_ext_of_isFiniteTypeLocallyConstant`, reduce to `H^q(T, -) = 0` for `T` finite étale
over a connected component `W` of the affine `U`, which is Artin vanishing
(`etaleCohomologicalDimension_le_add_of_topologicalKrullDim_le`, `T` affine of dimension `≤ t`,
`cd(K) = 0`). -/
theorem subsingleton_ext_of_gt [IsAlgClosed K]
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} A.U.smallEtaleTopology (ZMod ℓ) L)
    (M : EtaleModules.{u, 0} (ZMod ℓ) A.U) (q : ℕ) (hq : t < q) : Subsingleton (Ext L M q) := by
  have hfinCC : Finite (_root_.ConnectedComponents A.U) := inferInstance
  refine Stacks.EtaleCohomology.subsingleton_ext_of_isFiniteTypeLocallyConstant_of_isClopen q
    ?_ L hL M
  intro W _ hW T π _ _ N
  have hWι : IsClosedImmersion W.ι := by
    refine IsClosedImmersion.iff_isPreimmersion.2 ⟨inferInstance, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hW.isClosed
  have : IsFinite (π ≫ W.ι) := inferInstance
  have hT : IsAffine T := isAffine_of_isAffineHom (π ≫ W.ι)
  have hdim : topologicalKrullDim T ≤ t :=
    (topologicalKrullDim_le_of_isFinite (π ≫ W.ι)).trans A.topologicalKrullDim_U_le
  have : LocallyOfFiniteType ((π ≫ W.ι) ≫ A.toSpec) := inferInstance
  have hcd : Scheme.etaleCohomologicalDimension T ≤ t := by
    have h := Scheme.etaleCohomologicalDimension_le_add_of_topologicalKrullDim_le K T
      ((π ≫ W.ι) ≫ A.toSpec) t hdim
    have h0 : Scheme.etaleCohomologicalDimension (Spec (.of K)) ≤ 0 :=
      Scheme.etaleCohomologicalDimension_spec_le_zero_of_isSepClosed K
    simpa using h.trans (add_le_add_right h0 _)
  have h : Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian T (ZMod ℓ)).obj N) q) := by
    refine (Scheme.etaleCohomologicalDimension_le_iff T t).1 hcd _ ?_ q
      (by exact_mod_cast hq)
    intro V x
    exact ⟨⊤, T.smallEtaleTopology.top_mem V, fun W g _ => ⟨ℓ, (Fact.out : ℓ.Prime).pos, by
      show ℓ • ((N.obj.map g.op).hom x : N.obj.obj (Opposite.op W)) = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]⟩⟩
  exact (extForgetSheafHAddEquiv (ZMod ℓ) T N q).toEquiv.subsingleton

end GenPosArrangement

end ChowlaDraft
