module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Cut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.RingTheory.Depth.RingEquiv

set_option maxSynthPendingDepth 3

/-!
# `(S₂)` is local and isomorphism invariant

`IsS2 Y` is a condition on the stalks of `Y` which is invariant under ring isomorphisms of the
stalks (Krull dimension and `Module.depth` are), hence local and iso invariant.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI.S2

/-- The `(S₂)` condition for a local ring. -/
def S2Ring (A : Type*) [CommRing A] [IsLocalRing A] : Prop :=
  ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A →
      1 ≤ Module.depth A (IsLocalRing.maximalIdeal A) A ∧
    (((2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A → 2 ≤ Module.depth A (IsLocalRing.maximalIdeal A) A)

theorem s2Ring_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) (h : S2Ring A) : S2Ring B := by
  unfold S2Ring at *
  rw [← ringKrullDim_eq_of_ringEquiv e, ← Module.depth_self_eq_of_ringEquiv e]
  exact h

theorem isS2_iff (Y : Scheme.{u}) : IsS2 Y ↔ ∀ y : Y, S2Ring (Y.presheaf.stalk y) := Iff.rfl

theorem s2Ring_stalk_of_isIso {Y Y' : Scheme.{u}} (f : Y ⟶ Y') (y : Y) [IsIso (f.stalkMap y)] :
    S2Ring (Y'.presheaf.stalk (f y)) ↔ S2Ring (Y.presheaf.stalk y) :=
  ⟨s2Ring_of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv,
    s2Ring_of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm⟩

theorem s2Ring_stalk_of_isIso' {Y Y' : Scheme.{u}} (f : Y ⟶ Y') (y : Y) (y' : Y') (hy : f y = y')
    [IsIso (f.stalkMap y)] : S2Ring (Y'.presheaf.stalk y') ↔ S2Ring (Y.presheaf.stalk y) := by
  subst hy; exact s2Ring_stalk_of_isIso f y

theorem localSchemeProp_isS2 : LocalSchemeProp IsS2 where
  iso {Y Y'} e h := fun y' =>
    (s2Ring_stalk_of_isIso e.inv y').mp (h (e.inv y'))
  open_ {Y} h U := fun y =>
    (s2Ring_stalk_of_isIso U.ι y).mp (h _)
  cover {Y} h := fun y => by
    obtain ⟨U, hy, hU⟩ := h y
    let y' : U.toScheme := ⟨y, hy⟩
    have := (s2Ring_stalk_of_isIso U.ι y').mpr (hU y')
    exact this

end KLOS.Bertini.SmoothCI.S2

end
