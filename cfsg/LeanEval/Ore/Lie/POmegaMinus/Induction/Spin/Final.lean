module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Even

/-!
# hS: Ω-membership descends along the block embedding (all characteristics)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K] {b c : K}

namespace BlockData

variable (D : BlockData m K b c)

theorem omega_of_embed_two_le [Finite K] (hm : 2 ≤ m) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (M : Matrix.GeneralLinearGroup (Idx m) K) (hM : M ∈ Iso m K b c)
    (h : Units.map D.B M ∈ OmegaM (m + 1) K b c) : M ∈ OmegaM m K b c := by
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact D.omega_of_embed_even hm hbc M hM h
  · haveI : Invertible (2 : K) := invertibleOfNonzero h2
    exact D.omega_of_embed_odd hm hbc M hM h

end BlockData

end CFSG.LeanEval.Ore.OmegaMinus
