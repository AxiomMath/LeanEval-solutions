module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Main
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Inputs

/-!
# `frame_exists` for `m ≥ 1` and `|K| ≥ 3`

`BigCell.frame_exists` has no hypothesis on `m` or `|K|`; it is false for `m = 0` (`Ω⁻₂` has
non-scalar elements but `FrameCond` for `m = 0` forces `g = 1` on the anisotropic plane), so this
version carries `1 ≤ m`.  Its callers (`big_cell`, used for `m ≥ 3`) can supply it.
The case `|K| = 2` is not covered (the pivot lemma needs `3 ≤ |K|`).
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem frame_exists_ge [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (hK : 3 ≤ Nat.card K) (hm : 1 ≤ m)
    (g : GL (Idx m) K) (hg : g ∈ OmegaM m K b c) (hgZ : g ∉ StatedScalars (Idx m) K) :
    ∃ k ∈ Iso m K b c, FrameCond b c g k ∧ FramePGood g k := by
  obtain ⟨k, hk, h⟩ := frame_ind b c hbc hK (fun m hm M hM h => omegaMinus_hS b c hbc m hm M hM h)
    m hm g hg hgZ
  exact ⟨k, iso_of_isoG' b c hk, h⟩

end CFSG.LeanEval.Ore.OmegaMinus
