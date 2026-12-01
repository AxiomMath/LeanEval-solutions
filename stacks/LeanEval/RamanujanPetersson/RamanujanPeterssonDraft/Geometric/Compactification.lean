module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineProjectiveCompactification
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Composition

set_option maxSynthPendingDepth 3

/-!
# Node G-CPT: a compactification of `U`

`U = Spec F_p[T]_{T(T-1728)}` is open in `A¹ ⊂ P¹`. Use
`AlgebraicGeometry.affineLineProjectiveCompactification` and
`CompactificationOf.precompOpen` along `Spec F_p[T]_g ⟶ Spec F_p[T]`
(`Scheme.isOpenImmersion_SpecMap_localizationAway`), then transport the structure morphism.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- **Node G-CPT.** -/
theorem nonempty_jLineCompactification :
    Nonempty (CompactificationOf (Over.mk (jLineHom p))) := by
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (jLineRing p)))) :=
    inferInstance
  have e : Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (jLineRing p))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (ZMod p)[X])) = jLineHom p := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  rw [← e]
  exact ⟨(affineLineProjectiveCompactification (ZMod p)).precompOpen _⟩

end RamanujanPetersson
