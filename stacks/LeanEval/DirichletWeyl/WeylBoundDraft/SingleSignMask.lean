module
import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Defs

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SingleSignMask

/-- Select one Bool-labelled contribution without changing its value. -/
@[expose] def mask {E : Type*} [Zero E] (b : Bool) (F : Bool → E) (c : Bool) : E :=
  if c=b then F c else 0

/-- Summing the two masked slots recovers exactly the selected contribution. -/
theorem pair {E : Type*} [AddZeroClass E] (b : Bool) (F : Bool → E) :
    mask b F false+mask b F true=F b := by
  cases b <;> simp [mask]

/-- A uniform error stays uniform when one Bool-labelled contribution is selected. -/
theorem norm_difference {E : Type*} [SeminormedAddCommGroup E] (F G : Bool → E)
    {R : ℝ} (hR : 0≤R) (h : ∀c,‖F c-G c‖≤R) (b c : Bool) :
    ‖mask b F c-mask b G c‖≤R := by
  unfold mask
  split_ifs
  · exact h c
  · simpa using hR

end DirichletWeylBound.SingleSignMask
