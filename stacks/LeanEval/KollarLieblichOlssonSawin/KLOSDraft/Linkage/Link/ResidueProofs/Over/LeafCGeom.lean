module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic

set_option maxSynthPendingDepth 3

/-!
# Leaf C, geometric criterion (book 10.2.9): `W → X` is a closed immersion if `W` and its
conjugates are disjoint off the diagonal of `X_K ×_X X_K`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.Limits
open CategoryTheory.Limits (pullback)

universe u

namespace KLOS.Link.Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- `X_K → X` is finite when `Spec κ(p) → Spec k` is. -/
instance isFinite_resPr (p : X) [IsFinite (Spec.map (resHom f p))] : IsFinite (resPr f p) :=
  IsFinite.instFstScheme f (Spec.map (resHom f p))

/-- `X_K → X` is formally unramified when `Spec κ(p) → Spec k` is. -/
instance formallyUnramified_resPr (p : X) [FormallyUnramified (Spec.map (resHom f p))] :
    FormallyUnramified (resPr f p) :=
  MorphismProperty.of_isPullback (P := @FormallyUnramified)
    (IsPullback.of_hasPullback f (Spec.map (resHom f p))).flip ‹_›

/-- **Sublemma A** (monomorphism criterion).  If `W ⊂ X_K` is closed and the two projections of
`X_K ×_X X_K` meet `W` only over the diagonal, then `W_red → X` is a closed immersion. -/
theorem isClosedImmersion_redSub_of_offDiag (p : X) [IsFinite (Spec.map (resHom f p))]
    [FormallyUnramified (Spec.map (resHom f p))] (W : Set (Xres f p)) (hW : IsClosed W)
    (h : ∀ y : (Limits.pullback (resPr f p) (resPr f p) : Scheme.{u}),
      pullback.fst (resPr f p) (resPr f p) y ∈ W → pullback.snd (resPr f p) (resPr f p) y ∈ W →
        y ∈ Set.range (pullback.diagonal (resPr f p))) :
    IsClosedImmersion (KLOS.Link.redSubι W ≫ resPr f p) := by
  haveI : LocallyOfFiniteType (resPr f p) := inferInstance
  haveI : IsOpenImmersion (pullback.diagonal (resPr f p)) :=
    FormallyUnramified.isOpenImmersion_diagonal _
  rw [IsClosedImmersion.iff_isFinite_and_mono]
  refine ⟨inferInstance, ⟨fun {T} a b hab => ?_⟩⟩
  have hab' : (a ≫ KLOS.Link.redSubι W) ≫ resPr f p = (b ≫ KLOS.Link.redSubι W) ≫ resPr f p := by
    simpa using hab
  let t := pullback.lift (a ≫ KLOS.Link.redSubι W) (b ≫ KLOS.Link.redSubι W) hab'
  have hrange : ∀ z : redSub W, KLOS.Link.redSubι W z ∈ W := by
    intro z
    have h1 : KLOS.Link.redSubι W z ∈ Set.range (KLOS.Link.redSubι W) := ⟨z, rfl⟩
    have h2 : Set.range (KLOS.Link.redSubι W) = closure W := by
      exact (Scheme.IdealSheafData.range_subschemeι (KLOS.Link.redIdeal W)).trans
        (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
    rw [h2, hW.closure_eq] at h1; exact h1
  have e1 : t ≫ pullback.fst (resPr f p) (resPr f p) = a ≫ KLOS.Link.redSubι W :=
    pullback.lift_fst _ _ _
  have e2 : t ≫ pullback.snd (resPr f p) (resPr f p) = b ≫ KLOS.Link.redSubι W :=
    pullback.lift_snd _ _ _
  have hsub : Set.range t ⊆ Set.range (pullback.diagonal (resPr f p)) := by
    rintro _ ⟨x, rfl⟩
    apply h
    · show (t ≫ pullback.fst (resPr f p) (resPr f p)) x ∈ W
      rw [e1]; exact hrange _
    · show (t ≫ pullback.snd (resPr f p) (resPr f p)) x ∈ W
      rw [e2]; exact hrange _
  obtain ⟨u, hu⟩ : ∃ u, u ≫ pullback.diagonal (resPr f p) = t :=
    ⟨IsOpenImmersion.lift _ t hsub, IsOpenImmersion.lift_fac _ t hsub⟩
  have h1 : a ≫ KLOS.Link.redSubι W = u := by
    have := congrArg (· ≫ pullback.fst (resPr f p) (resPr f p)) hu
    simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, e1] at this
    exact this.symm
  have h2 : b ≫ KLOS.Link.redSubι W = u := by
    have := congrArg (· ≫ pullback.snd (resPr f p) (resPr f p)) hu
    simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, e2] at this
    exact this.symm
  exact (cancel_mono (KLOS.Link.redSubι W)).1 (h1.trans h2.symm)

/-- In characteristic `0`, `Spec κ(p) → Spec k` is finite and formally unramified for a closed
point `p` of a scheme locally of finite type over `k`. -/
theorem specMap_resHom_props [CharZero k] [LocallyOfFiniteType f] (p : X) (hp : IsClosed {p}) :
    IsFinite (Spec.map (resHom f p)) ∧ FormallyUnramified (Spec.map (resHom f p)) := by
  letI := residueAlg f p
  haveI : Module.Finite k (X.residueField p) := finite_residueField_of_closed (f := f) p hp
  have hfin : (resHom f p).hom.Finite := by
    have : (algebraMap k (X.residueField p)).Finite := RingHom.finite_algebraMap.2 inferInstance
    exact this
  haveI : Algebra.IsSeparable k (X.residueField p) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : Algebra.FormallyUnramified k (X.residueField p) :=
    Algebra.FormallyUnramified.of_isSeparable k _
  refine ⟨(IsFinite.SpecMap_iff _).2 hfin, ?_⟩
  rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
  exact hsep

end KLOS.Link.Res

end
