module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadWire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadDescRing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGlue
public import Mathlib.AlgebraicGeometry.Fiber

set_option maxSynthPendingDepth 3

/-!
# Scheme-level bridging for the descent of generic smoothness

Fibres at (generic) points: smoothness of relative dimension `n` over an open passes to the fibre,
descends along the residue field extension, and spreads out from the generic fibre.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Lsim

theorem smoothRel_of_isPullback_isIso {n : ℕ} {P A B C : Scheme.{u}} {fst : P ⟶ A} {snd : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (h : IsPullback fst snd f g) [IsIso g]
    (hs : SmoothOfRelativeDimension n snd) : SmoothOfRelativeDimension n f := by
  haveI := h.isIso_fst_of_isIso
  have e : f = inv fst ≫ snd ≫ g := by
    rw [IsIso.eq_inv_comp, h.w]
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} n
  haveI := this.respectsIso
  rw [e, MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n) (inv fst),
    MorphismProperty.cancel_right_of_respectsIso (@SmoothOfRelativeDimension n) snd g]
  exact hs

/-- If `f` is smooth of relative dimension `n` over the open `Ω`, then its fibre at any point of
`Ω` is smooth of relative dimension `n` over the residue field. -/
theorem smoothOfRelativeDimension_fiber_of_smoothOver {n : ℕ} {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Ω : Y.Opens) (hf : SmoothOver n f Ω) (y : Y) (hy : y ∈ Ω) :
    SmoothOfRelativeDimension n (f.fiberToSpecResidueField y) := by
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} n
  haveI := this.respectsIso
  have hres : SmoothOfRelativeDimension n (f ∣_ Ω) := by
    refine smoothRel_of_comp_mono (f ∣_ Ω) Ω.ι ?_
    rw [morphismRestrict_ι]
    exact hf
  let y' : Ω.toScheme := ⟨y, hy⟩
  have h1 : SmoothOfRelativeDimension n ((f ∣_ Ω).fiberToSpecResidueField y') :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension n)
      (IsPullback.of_hasPullback (f ∣_ Ω) (Ω.toScheme.fromSpecResidueField y')) hres
  have hpb := isPullback_fiberToSpecResidueField_of_isPullback
    (isPullback_morphismRestrict f Ω).flip y'
  have : IsIso (Ω.ι.residueFieldMap y') := inferInstance
  have : IsIso (Spec.map (Ω.ι.residueFieldMap y')) :=
    ⟨Spec.map (inv (Ω.ι.residueFieldMap y')),
      by rw [← Spec.map_comp, IsIso.inv_hom_id, Spec.map_id],
      by rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩
  exact @smoothRel_of_isPullback_isIso n _ _ _ _ _ _ _ _ hpb (by assumption) h1

theorem fieldMap_faithfullyFlat {K L : Type u} [Field K] [Field L] (φ : K →+* L) :
    φ.FaithfullyFlat := by
  letI := φ.toAlgebra
  show Module.FaithfullyFlat K L
  infer_instance

/-- Descent of smoothness of relative dimension `n` of the fibre along the residue field extension
`κ(g y) ⟶ κ(y)`: the fibre of the base change `pr₂ : X ×_Z Y ⟶ Y` at `y` is the base change of the
fibre of `f` at `g y`. -/
theorem smoothOfRelativeDimension_fiber_descend {n : ℕ} {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) (y : Y) (y₀ : Z) (hy₀ : g.base y = y₀)
    (h : SmoothOfRelativeDimension n ((pullback.snd f g).fiberToSpecResidueField y)) :
    SmoothOfRelativeDimension n (f.fiberToSpecResidueField y₀) := by
  subst hy₀
  have hpb := isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback f g) y
  have hff := (flat_and_surjective_SpecMap_iff _).2 (fieldMap_faithfullyFlat (g.residueFieldMap y).hom)
  have hq : QuasiCompact (Spec.map (g.residueFieldMap y)) := inferInstance
  exact MorphismProperty.DescendsAlong.of_isPullback (P := @SmoothOfRelativeDimension n)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip ⟨⟨hff.2, hff.1⟩, hq⟩ h

end KLOS.Lsim

end
