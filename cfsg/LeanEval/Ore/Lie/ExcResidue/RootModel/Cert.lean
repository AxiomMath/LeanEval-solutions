module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Tab

/-!
# The word `c` and the layer tables (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {p : ℕ} (O : FOps τ p)

/-- Letters: `(true, j)` is `x_j(1)`, `(false, j)` is `y_j(1)`. -/
@[expose] def FOps.letter : Bool × ℕ → SV p → SV p
  | (true, j), v => O.X (τ.idx j) 1 v
  | (false, j), v => O.Y (τ.idx j) 1 v

/-- `l_1 ⋯ l_m` applied to a sparse vector (the last letter acts first). -/
@[expose] def FOps.cApply (w : List (Bool × ℕ)) (v : SV p) : SV p := w.foldr O.letter v

variable (τ p) in
/-- The group element `l_1 ⋯ l_m`. -/
@[expose] noncomputable def cUnit (w : List (Bool × ℕ)) :
    (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ :=
  (w.map fun l => match l with
    | (true, j) => xUnit τ (ZMod p) (τ.idx j) 1
    | (false, j) => yUnit τ (ZMod p) (τ.idx j) 1).prod

theorem FOps.cApply_apply (w : List (Bool × ℕ)) (v : SV p) :
    (cUnit τ p w).val (toVec τ v) = toVec τ (O.cApply w v) := by
  induction w generalizing v with
  | nil => simp [cUnit, FOps.cApply]
  | cons l w ih =>
    obtain ⟨b, j⟩ := l
    have : cUnit τ p ((b, j) :: w) = (match (b, j) with
        | (true, j) => xUnit τ (ZMod p) (τ.idx j) 1
        | (false, j) => yUnit τ (ZMod p) (τ.idx j) 1) * cUnit τ p w := by
      simp [cUnit]
    rw [this, Units.val_mul, Module.End.mul_apply, ih]
    cases b
    · simp [FOps.cApply, FOps.letter, yUnit, O.hY]
    · simp [FOps.cApply, FOps.letter, xUnit, O.hX]

end CFSG.LeanEval.Ore.ExcResidue.RM
