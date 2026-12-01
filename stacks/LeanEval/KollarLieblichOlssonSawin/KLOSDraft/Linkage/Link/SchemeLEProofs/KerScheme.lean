module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.CondThree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.KerUnits

set_option maxSynthPendingDepth 3

/-!
# Scheme-level input for `kerUnits_dichotomy`: `T₁ ⊄ T₂` ⇒ `Γ(T₁) → Γ(T₁ ∩ T₂)` has nonzero kernel.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- `Limits.pullback (ιT Z W₁) (ιT Z W₂) ⟶ T₁` is a closed immersion with affine source when `T₁`
is affine, so if `Γ(T₁) → Γ(T₁ ∩ T₂)` is injective it is an isomorphism and `T₁` factors through
`T₂`. -/
theorem schemeLE_of_injective_appTop {Z W₁ W₂ : Set X} (hZ : IsClosed Z) (hW₁ : IsClosed W₁)
    (hW₂ : IsClosed W₂) [IsAffine (interSch Z W₁)]
    (hinj : Function.Injective (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)).appTop.hom) :
    SchemeLE (ιT Z W₁) (ιT Z W₂) := by
  haveI : IsClosedImmersion (ιT Z W₂) := inferInstance
  obtain ⟨hA, hS⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine
    (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂))
  haveI : IsIso (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)) := by
    haveI : IsIso (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)).appTop :=
      (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hS⟩
    have h : (MorphismProperty.isomorphisms Scheme) (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)) :=
      (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
        (arrowIsoSpecΓOfIsAffine (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)))).mpr
        (inferInstanceAs (IsIso (Spec.map (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)).appTop)))
    exact h
  refine ⟨inv (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)) ≫ Limits.pullback.snd _ _, ?_⟩
  rw [Category.assoc, ← Limits.pullback.condition, IsIso.inv_hom_id_assoc]

end KLOS.Link.SLE

end
