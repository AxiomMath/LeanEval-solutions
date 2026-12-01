module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure
public import StacksFrontier.RingTheory.GeometricallyIrreducible.Criteria

set_option maxSynthPendingDepth 3

/-!
# Geometric irreducibility via an algebraic closure (any characteristic)

Stacks 037K / 038G: a scheme `X` over a field `k` is geometrically irreducible iff `X ×_k k̄` is
irreducible for one algebraic closure `k̄`. Adapted from the proof of Stacks 038I
(`geometricallyIrreducible_tfae_of_isSepClosure`, StacksDraft, same pattern with 037K item 4).
-/

@[expose] public noncomputable section

open CategoryTheory Limits CommRingCat AlgebraicGeometry

universe u

namespace KLOS.Bertini.Step

private lemma irreducibleSpace_pullback_comp_open
    {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsOpenImmersion j] [Nonempty Y]
    (g : Spec (.of K) ⟶ Spec (.of k)) [Surjective g]
    [IrreducibleSpace ↥(pullback f g)] :
    IrreducibleSpace ↥(pullback (j ≫ f) g) := by
  let i := pullback.map (j ≫ f) g f g j (𝟙 _) (𝟙 _) (by simp) (by simp)
  let : IsOpenImmersion i := by dsimp [i]; infer_instance
  let : Nonempty ↥(pullback (j ≫ f) g) :=
    ⟨Classical.choose ((pullback.fst (j ≫ f) g).surjective
      (Nonempty.some (inferInstance : Nonempty Y)))⟩
  exact i.isOpenEmbedding.irreducibleSpace

theorem geometricallyIrreducible_of_irreducibleSpace_algClosure
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (h : IrreducibleSpace ↥(pullback f (Spec.map (ofHom (algebraMap k K))))) :
    GeometricallyIrreducible f := by
  classical
  refine ((geometricallyIrreducible_tfae_local k f).out 2 1).mp ?_
  refine ⟨?_, ?_⟩
  · exact ⟨(pullback.fst f (Spec.map (ofHom (algebraMap k K)))).base
      (Nonempty.some inferInstance)⟩
  · intro U ⟨w, hw⟩
    let : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
    refine ((AlgebraicGeometry.geometricallyIrreducible_tfae k Γ(X, U) (SeparableClosure k) K).out 4 5).mp ?_
    have hq : Spec.map (ofHom (algebraMap k Γ(X, U))) =
        U.2.fromSpec ≫ f := by
      calc
        _ = Spec.map (f.appLE ⊤ U (by simp)) ≫
            (isAffineOpen_top (Spec (.of k))).fromSpec := by
          rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
          congr 1
        _ = _ := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) U.2 (by simp)
    let : Nonempty (Spec Γ(X, U)) := ⟨U.2.isoSpec.hom ⟨w, hw⟩⟩
    let : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    have hi : IrreducibleSpace ↥(pullback
        (Spec.map (ofHom (algebraMap k Γ(X, U))))
        (Spec.map (ofHom (algebraMap k K)))) := by
      rw [hq]
      exact irreducibleSpace_pullback_comp_open f U.2.fromSpec _
    exact (pullbackSpecIso k Γ(X, U) K).schemeIsoToHomeo.irreducibleSpace_iff.mp hi

end KLOS.Bertini.Step

end
