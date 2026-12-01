module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen

set_option maxSynthPendingDepth 3

/-!
# Generic facts about fibres over a rational point (helpers for `Ji/Kernel.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {U T : Scheme.{u}}

/-- The fibre of a smooth morphism over a point `Spec k ⟶ U` is smooth over `k`. -/
theorem fibre_smooth (π : T ⟶ U) [Smooth π] (u : Spec (.of k) ⟶ U) :
    Smooth (pullback.snd π u) :=
  MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback π u) inferInstance

/-- The fibre of a smooth morphism with geometrically connected fibres over a `k`-point is
integral. -/
theorem fibre_isIntegral_of_smooth (π : T ⟶ U) [Smooth π] (hc : KLOS.Neron.GeomConnectedFibres π)
    (u : Spec (.of k) ⟶ U) : IsIntegral (KLOS.Neron.fibre π u) := by
  have h : ConnectedSpace (pullback π u : Scheme.{u}) := hc k u
  exact @Stacks.Chow.isIntegral_of_connectedSpace_of_smooth k _ _ (pullback.snd π u)
    (fibre_smooth π u) h

/-- The fibre of a smooth morphism over a `k`-point is locally noetherian. -/
theorem fibre_isLocallyNoetherian_of_smooth (π : T ⟶ U) [Smooth π] (u : Spec (.of k) ⟶ U) :
    IsLocallyNoetherian (KLOS.Neron.fibre π u) := by
  show IsLocallyNoetherian (pullback π u)
  haveI := fibre_smooth π u
  haveI : LocallyOfFinitePresentation (pullback.snd π u) := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd π u) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π u)

section ClosedImmersion

/-- If `ιT : T ⟶ X'` is an open immersion with `ιT ≫ q = π ≫ jj`, where `jj : U ⟶ P` is an open
immersion, `π` is proper, `q` is proper, `X'` is irreducible and `T` is nonempty, then `T` is the
preimage `q⁻¹(U)`: the square is a pullback. -/
theorem isPullback_of_openImmersion_of_proper {X' P T U : Scheme.{u}} (q : X' ⟶ P)
    (jj : U ⟶ P) [IsOpenImmersion jj] (ιT : T ⟶ X') [IsOpenImmersion ιT] (π : T ⟶ U)
    [IsProper π] [IsProper q] [IrreducibleSpace X'] [Nonempty T] (hcomm : ιT ≫ q = π ≫ jj) :
    IsPullback ιT π q jj := by
  let l : T ⟶ pullback q jj := pullback.lift ιT π hcomm
  have hl1 : l ≫ pullback.fst q jj = ιT := pullback.lift_fst _ _ _
  have hl2 : l ≫ pullback.snd q jj = π := pullback.lift_snd _ _ _
  haveI : IsOpenImmersion (l ≫ pullback.fst q jj) := by rw [hl1]; infer_instance
  haveI : IsOpenImmersion l := IsOpenImmersion.of_comp l (pullback.fst q jj)
  haveI : IsProper (pullback.snd q jj) := inferInstance
  haveI : IsProper (l ≫ pullback.snd q jj) := by rw [hl2]; infer_instance
  haveI : IsProper l := IsProper.of_comp l (pullback.snd q jj)
  haveI : IsOpenImmersion (pullback.fst q jj) := inferInstance
  haveI : PreirreducibleSpace (pullback q jj : Scheme.{u}) := by
    have h := (PreirreducibleSpace.isPreirreducible_univ (X := X')).preimage
      (f := (pullback.fst q jj).base) (pullback.fst q jj).isOpenEmbedding
    exact ⟨by simpa using h⟩
  haveI : PreconnectedSpace (pullback q jj : Scheme.{u}) := inferInstance
  have hclopen : IsClopen (Set.range l) :=
    ⟨l.isClosedMap.isClosed_range, l.isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range l).Nonempty := ⟨l (Classical.arbitrary T), ⟨_, rfl⟩⟩
  have hsurj : Set.range l = Set.univ := by
    rcases isClopen_iff.1 hclopen with h | h
    · exact absurd h hne.ne_empty
    · exact h
  haveI : IsIso l := isIso_of_isOpenImmersion_of_opensRange_eq_top l
    (TopologicalSpace.Opens.ext (by simpa using hsurj))
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso l) hl1 hl2

/-- The fibre composite `T_u ⟶ T ⟶ X'` is the base change of the point `u ≫ jj` along `q`. -/
theorem isClosedImmersion_fibreι_comp {k : Type u} [Field k] {X' P T U : Scheme.{u}}
    (q : X' ⟶ P) (jj : U ⟶ P) [IsOpenImmersion jj] (ιT : T ⟶ X') [IsOpenImmersion ιT]
    (π : T ⟶ U) [IsProper π] [IsProper q] [IrreducibleSpace X'] [Nonempty T]
    (hcomm : ιT ≫ q = π ≫ jj) (u : Spec (.of k) ⟶ U) (hw : IsClosedImmersion (u ≫ jj)) :
    IsClosedImmersion (KLOS.Neron.fibreι π u ≫ ιT) := by
  have h1 : IsPullback (KLOS.Neron.fibreι π u) (pullback.snd π u) π u :=
    IsPullback.of_hasPullback π u
  have h2 := h1.paste_horiz (isPullback_of_openImmersion_of_proper q jj ιT π hcomm)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h2.flip hw

end ClosedImmersion

end KLOS.Ji

end
