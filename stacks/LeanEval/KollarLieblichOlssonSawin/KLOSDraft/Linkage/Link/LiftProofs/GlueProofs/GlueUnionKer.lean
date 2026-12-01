module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.Union
public import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Finite
public import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.ClosedImmersionIdealSheaves

set_option maxSynthPendingDepth 3

/-!
# The union `Z ∪ W`: reducedness, kernels, and the cartesian square over it (gluing helper)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift.GU

theorem isPullback_of_mono {C : Type*} [Category C] {X S A B P : C} (ι : S ⟶ X) [Mono ι]
    {j₁ : A ⟶ S} {j₂ : B ⟶ S} {k₁ : P ⟶ A} {k₂ : P ⟶ B}
    (h : IsPullback k₁ k₂ (j₁ ≫ ι) (j₂ ≫ ι)) : IsPullback k₁ k₂ j₁ j₂ := by
  have t : IsPullback (𝟙 B) j₂ (j₂ ≫ ι) ι :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have s : IsPullback (k₂ ≫ 𝟙 B) k₁ (j₂ ≫ ι) (j₁ ≫ ι) := by
    simpa using h.flip
  exact (IsPullback.of_right s (by simp [← cancel_mono ι, h.w]) t).flip

variable {X : Scheme.{u}}

open KLOS.Link.Lift in
instance isReduced_unionSub (Z W : Set X) : IsReduced (unionSub Z W) := by
  have : unionIdeal Z W = Scheme.IdealSheafData.vanishingIdeal
      ((⟨closure Z, isClosed_closure⟩ : TopologicalSpace.Closeds X) ⊔ ⟨closure W, isClosed_closure⟩) := by
    rw [Scheme.IdealSheafData.vanishingIdeal_sup]; rfl
  unfold unionSub; rw [this]
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

open KLOS.Link.Lift in
instance (Z W : Set X) : IsClosedImmersion (unionJZ Z W) :=
  inferInstanceAs (IsClosedImmersion
    (Scheme.IdealSheafData.inclusion (inf_le_left : unionIdeal Z W ≤ redIdeal Z)))

open KLOS.Link.Lift in
instance (Z W : Set X) : IsClosedImmersion (unionJW Z W) :=
  inferInstanceAs (IsClosedImmersion
    (Scheme.IdealSheafData.inclusion (inf_le_right : unionIdeal Z W ≤ redIdeal W)))

open KLOS.Link in
instance isClosedImmersion_ιT (Z W : Set X) : IsClosedImmersion (ιT Z W) :=
  inferInstanceAs (IsClosedImmersion (Limits.pullback.fst (redSubι Z) (redSubι W) ≫ redSubι Z))

open KLOS.Link in
instance isClosedImmersion_ιT' (Z W : Set X) :
    @IsClosedImmersion (Limits.pullback (redSubι Z) (redSubι W)) X (ιT Z W) :=
  inferInstanceAs (IsClosedImmersion (Limits.pullback.fst (redSubι Z) (redSubι W) ≫ redSubι Z))

open KLOS.Link.Lift in
theorem ker_inf_ker_union (Z W : Set X) : (unionJZ Z W).ker ⊓ (unionJW Z W).ker = ⊥ :=
  Stacks.AffineClosedUnion.ker_inf_ker_eq_bot _ _
    (Stacks.AffineClosedUnion.range_inclusion_union (redIdeal Z) (redIdeal W))

end KLOS.Link.Lift.GU

end
