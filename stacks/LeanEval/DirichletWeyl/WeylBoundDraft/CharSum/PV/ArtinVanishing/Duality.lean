module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssemblyLeaves
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseDualityOfUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.GoodTraceExistence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyPointClassProof
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveRelativeDualityInputProof

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Poincaré duality `Ext^i(Λ, j_! F) ≅ Hom(Ext^{2d-i}(j_! F, j_! Λ), Λ)`

Leaf 3 of the Artin vanishing route (see `ArtinVanishing.lean`).  Over an algebraically closed field
`k` with `ℓ` invertible, for `S` smooth irreducible of relative dimension `d`, `j : S → S̄` a
compactification of dimension `≤ d` and `F` a locally constant sheaf of finite type of `ℤ/ℓ`-modules
on `S`, the Yoneda pairing `Ext^i(Λ, j_! F) × Ext^{2d-i}(j_! F, j_! Λ) → H^{2d}_c(S) ≅ Λ` is perfect
for some (injective) trace.  In particular `Ext^i(Λ, j_! F) = 0` as soon as
`Ext^{2d-i}(j_! F, j_! Λ) = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum.PV

attribute [local instance] HasDerivedCategory.standard

/-- **Poincaré duality in all dimensions at `Λ`** over an algebraically closed field with `ℓ`
invertible. -/
theorem unitPoincareDualityUpTo_all (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    (hℓ : IsUnit (ℓ : k)) (d : ℕ) : UnitPoincareDualityUpTo ℓ k d :=
  unitPoincareDualityUpTo_of_poincareDualityCoreAt ℓ hℓ d fun e _ =>
    (poincareDualityCore_iff ℓ k).1
      (poincareDualityCore_of_leaves ℓ k hℓ (properCurveRelativeDualityInput ℓ k)) e

/-- **Poincaré duality with lisse coefficients** (existence of a trace): there is an injective trace
`τ` on `H^{2d}_c(S)` for which the pairing `Ext^i(Λ, j_! F) → Hom(Ext^j(j_! F, j_! Λ), Λ)`,
`i + j = 2d`, is bijective for every locally constant sheaf `F` of finite type. -/
theorem exists_isDualityPerfect_extensionByZero_of_isFiniteTypeLocallyConstant (ℓ : ℕ)
    [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k)) (d : ℕ)
    {S : Scheme.{u}} (q : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension d q]
    [TopologicalSpace.NoetherianSpace S] [IrreducibleSpace S]
    (jS : CompactificationOf (Over.mk q)) (hdim : topologicalKrullDim jS.space ≤ d) :
    ∃ τ : Ext (unitSheaf (X := jS.space) ℓ)
        ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj (unitSheaf (X := S) ℓ))
          (2 * d) →+ ZMod ℓ, Function.Injective τ ∧
      ∀ F : EtaleModules.{u, 0} (ZMod ℓ) S,
        Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F →
        Ext.IsDualityPerfect (unitSheaf (X := jS.space) ℓ)
          ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj (unitSheaf (X := S) ℓ))
          (2 * d) τ ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) := by
  obtain ⟨⟨φ⟩, -⟩ := topCohomologyPointClass ℓ k hℓ d S q jS
  refine ⟨φ.toAddMonoidHom, φ.injective, fun F hF => ?_⟩
  exact lisseDualityOfUnitInput ℓ k hℓ d (unitPoincareDualityUpTo_all ℓ k hℓ d) S q jS hdim
    φ.toAddMonoidHom φ.injective F hF

/-- **Vanishing from duality**: `Ext^i(Λ, j_! F) = 0` as soon as `Ext^{2d-i}(j_! F, j_! Λ) = 0`,
for `F` locally constant of finite type on `S` smooth irreducible of dimension `d`. -/
theorem subsingleton_ext_unitSheaf_extensionByZero_of_subsingleton_ext (ℓ : ℕ) [Fact ℓ.Prime]
    (k : Type u) [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k)) (d : ℕ)
    {S : Scheme.{u}} (q : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension d q]
    [TopologicalSpace.NoetherianSpace S] [IrreducibleSpace S]
    (jS : CompactificationOf (Over.mk q)) (hdim : topologicalKrullDim jS.space ≤ d)
    (F : EtaleModules.{u, 0} (ZMod ℓ) S)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) S.smallEtaleTopology F)
    (i j : ℕ) (hij : i + j = 2 * d)
    (h : Subsingleton (Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj (unitSheaf (X := S) ℓ)) j)) :
    Subsingleton (Ext (unitSheaf (X := jS.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F) i) := by
  obtain ⟨τ, -, hτ⟩ :=
    exists_isDualityPerfect_extensionByZero_of_isFiniteTypeLocallyConstant ℓ k hℓ d q jS hdim
  have hb := hτ F hF i j hij
  have : Subsingleton (Ext ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj F)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) jS.immersion).obj (unitSheaf (X := S) ℓ)) j
        →+ ZMod ℓ) := inferInstance
  exact hb.1.subsingleton

end DirichletWeylBound.CharSum.PV
