module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks

set_option maxSynthPendingDepth 3

/-!
# Base change bookkeeping: `snd (snd f a) b` versus `snd f (b ≫ a)`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2c

variable {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
  {X S T W : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ S) (b : W ⟶ T)

/-- `snd (snd f a) b` has the property `P` iff `snd f (b ≫ a)` does. -/
theorem snd_snd_iff : P (pullback.snd (pullback.snd f a) b) ↔ P (pullback.snd f (b ≫ a)) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← pullbackLeftPullbackSndIso_hom_snd f a b]
  exact (MorphismProperty.cancel_left_of_respectsIso P
    (pullbackLeftPullbackSndIso f a b).hom _)

/-- Base change: the property passes from `snd f a` to `snd f (b ≫ a)`. -/
theorem snd_comp_of (h : P (pullback.snd f a)) : P (pullback.snd f (b ≫ a)) :=
  (snd_snd_iff f a b).mp (MorphismProperty.pullback_snd _ _ h)

example (Z : Over S) (b : T ⟶ S) : ((Over.pullback b).obj Z).hom = pullback.snd Z.hom b := rfl

end KLOS.MordellWeil.Weak.Spreading.E2c

end
