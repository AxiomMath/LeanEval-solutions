module

public import LeanEval.Ore.Lie.POmegaMinus.Embed
public import LeanEval.Ore.Lie.POmegaPlus.Normalizes

/-!
# POmegaMinus: bridge to the matrix model

Identifies the quadratic form, the orthogonal-type subgroup, and the isometry group used in the Ellers–Gordeev argument with the stated matrix model (`quad_eq`, `omega_bridge`, `iso_bridge`).
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open

theorem quad_eq (n : ℕ) (K : Type) [Field K] (b c : K) :
    StatedQuadMinus n K b c = Q (n - 1) K b c := rfl

theorem omega_bridge (n : ℕ) (K : Type) [Field K] (b c : K) :
    StatedOmega (StatedQuadMinus n K b c) = OmegaM (n - 1) K b c := rfl

theorem iso_bridge (n : ℕ) (K : Type) [Field K] (b c : K) :
    isoGrp (StatedQuadMinus n K b c) = Iso (n - 1) K b c := rfl

end CFSG.LeanEval.Ore.OmegaMinus
