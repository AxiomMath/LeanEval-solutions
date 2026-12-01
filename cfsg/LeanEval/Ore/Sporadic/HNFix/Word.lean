module

public import CFSG.Sporadic.HNSchreier.Faithful

public section

namespace Ore.HNFix

open CFSG.Sporadic.HNSchreier

/-- Letters of words over the generators: `0 = a0`, `1 = a0⁻¹`, `2 = a1`, `3 = a1⁻¹`
(anything else is the identity). -/
@[expose] noncomputable def letter : Nat → Equiv.Perm X
  | 0 => a0
  | 1 => a0⁻¹
  | 2 => a1
  | 3 => a1⁻¹
  | _ => 1

/-- `wordPerm [l₁, …, lₙ] = l₁ * ⋯ * lₙ`; the leftmost letter acts last. -/
@[expose] noncomputable def wordPerm (w : List Nat) : Equiv.Perm X := (w.map letter).prod

end Ore.HNFix
