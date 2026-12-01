module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin
public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.One7
public import LeanEval.Ore.Lie.POmegaMinus.Embed0

/-!
# Ω⁻ induction: Ω-membership transfers along the block embedding with the new pair at positions `0`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

/-- **(hS)** `Ω`-membership of a block extension (new hyperbolic pair at positions `0`) descends to the
block. `embedGL0 m K` is definitionally Levi's `embGL0 m K`. Required for ALL `m ≥ 1`. -/
theorem omega_of_embedGL0 (m : ℕ) (hm : 1 ≤ m) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (M : Matrix.GeneralLinearGroup (Idx m) K)
    (hM : M ∈ Iso m K b c) (h : embedGL0 m K M ∈ OmegaM (m + 1) K b c) : M ∈ OmegaM m K b c := by
  rcases Nat.eq_or_lt_of_le hm with rfl | h2
  · exact BlockData.omega_of_embed_one hbc M hM (firstData 1 K b c) h
  · exact (firstData m K b c).omega_of_embed_two_le (by omega) hbc M hM h

end CFSG.LeanEval.Ore.OmegaMinus
