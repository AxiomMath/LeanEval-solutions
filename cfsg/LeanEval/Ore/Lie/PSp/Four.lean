module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Lie.PSp.Four.Field
public import LeanEval.Ore.Lie.PSp.Four.Q3
public import LeanEval.Ore.Lie.PSp.FourTwo
public import LeanEval.Ore.Lie.PSp.Transport
public import LeanEval.Ore.Lie.PSp.Four.Q4
public import LeanEval.Ore.Lie.PSp.Four.Q5

/-!
# `PSp_4(q)`, `q ∈ {2,3,4,5}` (certificates; sub-agent psp4-small-cert, branch `-psp4-small`)

`q = 4`: `Four/Q4.lean` (`g ↦ R (g ⊗ g)` on `𝔽₂^32`, order `979200`, `ore_of_tables`).
`q = 3`: counting certificate in `Four/Q3.lean` (`g ↦ g ⊗ g` on `𝔽₃^16`), transported to any
field of order `3` by `Four/Field.lean`. `q = 5`: the same on `𝔽₅^16`, with row-checked tables
(`Four/Q5.lean`, `Sporadic/MatCert2.lean`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- Ore's conjecture for `PSp_4(3)`, i.e. `PSp_4(K)` with `|K| = 3`. -/
theorem ore_PSp_four_three (K : Type) [Field K] [Finite K] (hK : Nat.card K = 3) :
    commutatorSet (StatedProj (StatedSp 2 K)) = Set.univ :=
  PSp4.ore_of_card_eq (L := ZMod 3) (by rw [hK, Nat.card_zmod]) PSp4.Q3.ore

/-- `q = 4`: counting certificate in `Four/Q4.lean` (`g ↦ R (g ⊗ g)` on `𝔽₂^32`), transported from
the concrete model `GF4`. -/
theorem ore_PSp_four_four (K : Type) [Field K] [Finite K] (hK : Nat.card K = 4) :
    commutatorSet (StatedProj (StatedSp 2 K)) = Set.univ :=
  PSp4.ore_of_card_eq (L := PSp4.GF4) (by rw [hK, PSp4.GF4.card]) PSp4.Q4.ore

/-- Ore's conjecture for `PSp_4(5)`, i.e. `PSp_4(K)` with `|K| = 5`. -/
theorem ore_PSp_four_five (K : Type) [Field K] [Finite K] (hK : Nat.card K = 5) :
    commutatorSet (StatedProj (StatedSp 2 K)) = Set.univ :=
  PSp4.ore_of_card_eq (L := ZMod 5) (by rw [hK, Nat.card_zmod]) PSp4.Q5.ore

/-- Ore for `PSp_4(q)`, `q ∈ {3,4,5}`. -/
theorem ore_PSp_four (K : Type) [Field K] [Finite K] (h3 : 3 ≤ Nat.card K) (h5 : Nat.card K ≤ 5)
    [Finite (StatedProj (StatedSp 2 K))] [IsSimpleGroup (StatedProj (StatedSp 2 K))]
    (hnc : ¬ IsMulCommutative (StatedProj (StatedSp 2 K))) :
    commutatorSet (StatedProj (StatedSp 2 K)) = Set.univ := by
  rcases (by omega : Nat.card K = 3 ∨ Nat.card K = 4 ∨ Nat.card K = 5) with h | h | h
  · exact ore_PSp_four_three K h
  · exact ore_PSp_four_four K h
  · exact ore_PSp_four_five K h

/-- `PSp_4(2) ≅ S₆` is not simple. -/
theorem not_simple_PSp_four_two (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2) :
    ¬ IsSimpleGroup (StatedProj (StatedSp 2 K)) := by
  intro h
  exact PSpFour.not_simple_zmod2
    ((isSimpleGroup_statedProjSp_iff_zmod_two K hK).1 h)

end CFSG.LeanEval.Ore
