module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadMorphism

set_option maxSynthPendingDepth 3

/-!
# (S2') Uniqueness for spreading out morphisms

Companion of `spread_morphism`: two morphisms `X_{K₂} ⟶ Y_{K₂}` that agree after base change to `L`
already agree after base change to some finite `K₃ ⊇ K₂` (EGA IV 8.8.2, faithfulness part).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L]

/-- the comparison `X_{K₃} ⟶ X_{K₂}` for `K₂ ≤ K₃`. -/
def baseChangeComparisonLE {K₂ K₃ : IntermediateField K L} (h : K₂ ≤ K₃) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) :
    pullback p (specToBase K₃) ⟶ pullback p (specToBase K₂) :=
  pullback.map p (specToBase K₃) p (specToBase K₂) (𝟙 X)
    (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (show K₂.toSubalgebra ≤ K₃.toSubalgebra from h)).toRingHom))
    (𝟙 _) (by simp) (by
      unfold specToBase
      rw [← Spec.map_comp]
      rfl)

/-- **(S2') Uniqueness in spreading out.** -/
theorem spread_morphism_eq [Algebra.IsAlgebraic K L] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    (K₂ : IntermediateField K L) [FiniteDimensional K K₂]
    (f₂ g₂ : pullback p (specToBase K₂) ⟶ pullback q (specToBase K₂))
    (hf : f₂ ≫ pullback.snd q (specToBase K₂) = pullback.snd p (specToBase K₂))
    (hg : g₂ ≫ pullback.snd q (specToBase K₂) = pullback.snd p (specToBase K₂))
    (h : baseChangeComparison K₂ p ≫ f₂ = baseChangeComparison K₂ p ≫ g₂) :
    ∃ (K₃ : IntermediateField K L) (hle : K₂ ≤ K₃) (_ : FiniteDimensional K K₃),
      baseChangeComparisonLE hle p ≫ f₂ = baseChangeComparisonLE hle p ≫ g₂ := by
  let i : (FinSubFld K L)ᵒᵖ := Opposite.op ⟨K₂, inferInstance⟩
  have key : ∀ (φ : pullback p (specToBase K₂) ⟶ pullback q (specToBase K₂)),
      φ ≫ pullback.snd q (specToBase K₂) = pullback.snd p (specToBase K₂) →
      (φ ≫ pullback.fst q (specToBase K₂)) ≫ q = (baseChangeToBase K L p).app i := by
    intro φ hφ
    show _ = pullback.fst p (specToBase K₂) ≫ p
    rw [Category.assoc, pullback.condition, reassoc_of% hφ, ← pullback.condition]
  have hab : (baseChangeCone K L p).π.app i ≫ f₂ ≫ pullback.fst q (specToBase K₂) =
      (baseChangeCone K L p).π.app i ≫ g₂ ≫ pullback.fst q (specToBase K₂) := by
    rw [baseChangeCone_app]
    have := congrArg (· ≫ pullback.fst q (specToBase K₂)) h
    rw [Category.assoc, Category.assoc] at this
    exact this
  obtain ⟨k, hik, hk⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (baseChangeDiagram K L p) (baseChangeToBase K L p) q (baseChangeCone K L p)
    (baseChangeConeIsLimit K L p) (i := i) (f₂ ≫ pullback.fst q (specToBase K₂))
    (g₂ ≫ pullback.fst q (specToBase K₂)) (key f₂ hf).symm (key g₂ hg).symm hab
  have hle : K₂ ≤ k.unop.1 := leOfHom hik.unop
  refine ⟨k.unop.1, hle, k.unop.2, ?_⟩
  have hcmp : baseChangeComparisonLE hle p = (baseChangeDiagram K L p).map hik := by
    apply pullback.hom_ext
    · refine Eq.trans ?_ (pbDiagram_map_fst p _ (specFieldToBase K L) hik).symm
      unfold baseChangeComparisonLE pullback.map
      exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    · refine Eq.trans ?_ (pbDiagram_map_snd p _ (specFieldToBase K L) hik).symm
      unfold baseChangeComparisonLE pullback.map
      exact pullback.lift_snd _ _ _
  rw [hcmp]
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans (hk.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (congrArg _ (hf.trans hg.symm)|>.trans (Category.assoc _ _ _).symm)

end KLOS.Descent

end
