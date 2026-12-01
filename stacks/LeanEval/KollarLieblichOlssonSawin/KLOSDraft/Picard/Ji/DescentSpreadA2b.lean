module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange

set_option maxSynthPendingDepth 3

/-!
# Helper for (A2): geometric irreducibility descends along a field extension
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace KLOS.Ji

/-- Over a common field extension `Ω` of `K` and `k` over `k₀`, the base change of `X₀` to `K`
becomes irreducible after base change to `Ω`. -/
lemma irreducibleSpace_of_common_extension {k₀ k K Ω : Type u} [Field k₀] [Field k] [Field K]
    [Field Ω] [Algebra k₀ k] [Algebra k₀ K] {X₀ X Y : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of k₀)} {f : X ⟶ Spec (.of k)} (g : X ⟶ X₀)
    (h : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))))
    [GeometricallyIrreducible f] (fst : Y ⟶ X₀) (snd : Y ⟶ Spec (.of K))
    (hY : IsPullback fst snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))))
    (φK : K →+* Ω) (φk : k →+* Ω)
    (comm : φK.comp (algebraMap k₀ K) = φk.comp (algebraMap k₀ k)) :
    IrreducibleSpace Y := by
  let P1 := IsPullback.of_hasPullback snd (Spec.map (CommRingCat.ofHom φK))
  have P2 := P1.paste_horiz hY
  have e : Spec.map (CommRingCat.ofHom φK) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ K)) =
      Spec.map (CommRingCat.ofHom φk) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact DFunLike.congr_fun comm x
  rw [e] at P2
  have P3 := IsPullback.of_right' P2 h
  have hirr : IrreducibleSpace ↥(Limits.pullback snd (Spec.map (CommRingCat.ofHom φK))) := by
    algebraize [φk]
    exact geometrically_iff_of_commRing.mp
      (GeometricallyIrreducible.geometrically_irreducibleSpace (f := f)) _ _ P3
  have : Surjective (Spec.map (CommRingCat.ofHom φK)) := by
    rw [surjective_iff]
    intro x
    exact ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩
  have hs : Surjective (Limits.pullback.fst snd (Spec.map (CommRingCat.ofHom φK))) :=
    MorphismProperty.of_isPullback P1.flip this
  exact Function.Surjective.irreducibleSpace (X := ↥(Limits.pullback snd (Spec.map (CommRingCat.ofHom φK))))
    (Scheme.Hom.continuous (Limits.pullback.fst snd (Spec.map (CommRingCat.ofHom φK))))
    (Scheme.Hom.surjective _)

end KLOS.Ji

end
