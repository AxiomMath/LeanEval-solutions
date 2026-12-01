module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre.S2Equiv
public import StacksFrontier.RingTheory.Serre.FlatAscent
public import StacksFrontier.RingTheory.Smooth.Syntomic
public import StacksFrontier.RingTheory.CompleteIntersection.LocalRing

set_option maxSynthPendingDepth 3

/-!
# `(S₂)` ascends along smooth ring maps (Noetherian base)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI.S2

theorem s2Ring_iff_min (A : Type*) [CommRing A] [IsLocalRing A] :
    S2Ring A ↔ min ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim A) ≤
      (Module.depth A (IsLocalRing.maximalIdeal A) A : WithBot ℕ∞) :=
  SerreAux.s2_aux _ _

theorem isS2_spec_iff (R : Type u) [CommRing R] :
    IsS2 (Spec (CommRingCat.of R)) ↔ ∀ (p : Ideal R) [p.IsPrime],
      min ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
        (Module.depth (Localization.AtPrime p) (IsLocalRing.maximalIdeal (Localization.AtPrime p))
          (Localization.AtPrime p) : WithBot ℕ∞) := by
  rw [isS2_iff]
  constructor
  · intro h p hp
    let y : Spec (CommRingCat.of R) := ⟨p, hp⟩
    have := h y
    exact (s2Ring_iff_min _).mp (s2Ring_of_ringEquiv
      (Spec.stalkIso (CommRingCat.of R) y).commRingCatIsoToRingEquiv this)
  · intro h y
    haveI := y.2
    exact s2Ring_of_ringEquiv
      (Spec.stalkIso (CommRingCat.of R) y).commRingCatIsoToRingEquiv.symm
      ((s2Ring_iff_min _).mpr (h y.asIdeal))

/-- **(S₂) ascends along smooth ring maps with Noetherian source.** -/
theorem ringProp_isS2_of_smooth (A T : Type u) [CommRing A] [CommRing T] [Algebra A T]
    [IsNoetherianRing A] [Algebra.Smooth A T] (h : RingProp IsS2 A) : RingProp IsS2 T := by
  haveI : Algebra.FiniteType A T := inferInstance
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing A T
  haveI : Module.Flat A T := inferInstance
  haveI : Algebra.Syntomic A T := Algebra.Smooth.syntomic A T
  unfold RingProp at *
  rw [isS2_spec_iff] at h ⊢
  intro q hq
  refine min_le_depth_atPrime_of_flat (R := A) (S := T) (k := 2)
    ?_ ?_ q
  · intro p hp Q hQ
    convert min_le_right ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime Q)) using 1
    exact (Algebra.Syntomic.isLocalCompleteIntersection_fiber (R := A) (S := T) p
      ).isMaximalCohenMacaulay_localization Q
  · exact fun p hp => h p

end KLOS.Bertini.SmoothCI.S2

end
