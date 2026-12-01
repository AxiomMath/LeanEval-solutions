module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Pow

set_option maxSynthPendingDepth 3

/-!
# S1: dominance of `g` on a component via an injectivity criterion
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial TopologicalSpace

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))

/-- The ring map `k[T] → Γ(C, U)`, `T ↦ f`. -/
def evalF (U : C.Opens) (f : Γ(C, U)) : k[X] →+* Γ(C, U) :=
  letI := algGamma fC U
  Polynomial.eval₂RingHom (algebraMap k Γ(C, U)) f

theorem gAt_eq (U : C.Opens) (f : Γ(C, U)) :
    gAt fC U f = U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evalF fC U f)) := by
  unfold gAt Scheme.Opens.toSpecΓ evalF
  rw [Category.assoc, ← Spec.map_comp]
  rfl

theorem yg_eq {D : Scheme.{u}} (i : D ⟶ C) (U : C.Opens) (f : Γ(C, U)) :
    morphismRestrict i U ≫ gAt fC U f =
      (i ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evalF fC U f) ≫ i.app U) := by
  rw [gAt_eq, ← Category.assoc, ← Scheme.Opens.toSpecΓ_naturality, Category.assoc,
    ← Spec.map_comp]

theorem isDominant_yg {D : Scheme.{u}} [IsIntegral D] [NoetherianSpace D] (i : D ⟶ C)
    (U : C.Opens) (f : Γ(C, U)) (x : D) (hx : x ∈ i ⁻¹ᵁ U)
    (hinj : ∀ q : k[X], q ≠ 0 →
      (D.presheaf.germ (i ⁻¹ᵁ U) x hx).hom ((i.app U).hom (evalF fC U f q)) ≠ 0) :
    IsDominant (morphismRestrict i U ≫ gAt fC U f) := by
  rw [yg_eq]
  have : CompactSpace (i ⁻¹ᵁ U).toScheme :=
    isCompact_iff_compactSpace.1 (NoetherianSpace.isCompact _)
  have h1 : IsDominant (i ⁻¹ᵁ U).toSpecΓ := by
    unfold Scheme.Opens.toSpecΓ
    infer_instance
  have h2 : IsDominant (Spec.map (CommRingCat.ofHom (evalF fC U f) ≫ i.app U)) := by
    have := isDominant_spec_of_injective
      ((i.app U).hom.comp (evalF fC U f)) ?_
    · exact this
    · refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
      by_contra hq0
      exact hinj q hq0 (by
        simp only [RingHom.comp_apply] at hq
        rw [hq, map_zero])
  infer_instance
end KLOS.S893
end
