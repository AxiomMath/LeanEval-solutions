module

public import LeanEval.Ore.Sporadic.BFive.Wit

/-!
# Fusion of the order-25 elements of `P` — definitions

Boolean checkers (`f25Step`, `f25Row`, `f25Chunk`) for the fusion table that sends each order-25
element of the pc model to a representative: each row stores a parent `p` (14 bits), an action
code `a` (4 bits; `1..6` conjugation by a pc generator, `7..9` a normaliser word) and a depth (4 bits)
that strictly decreases along parents, so the process terminates at `r0`.
-/

public section

namespace CFSG.KC.BM.PcFive

/-- the pc generators `g_i` of `P` as indices of the model -/
@[expose] def gens6 : List ℕ := [3125, 625, 125, 25, 5, 1]

/-- one step of the fusion of the order-25 elements of `P` to the representative `r0`:
`a ∈ 1..6` conjugation by `gens6[a-1]`, `a ∈ 7..9` the normaliser word `n_{a-7}`. -/
@[expose] def f25Step (i a p : ℕ) : Bool :=
  bif Nat.blt a 7 then
    (mulV (dec (nth gens6 (a - 1))) (dec i)).beq (mulV (dec p) (dec (nth gens6 (a - 1))))
  else (alphaV (autAt (a - 7)) (dec i)).beq (dec p)

/-- row check for index `i`, with packed tables `par` (14 bits), `act`, `dep` (4 bits) -/
@[expose] def f25Row (PAR ACT DEP r0 i : ℕ) : Bool :=
  let p := (PAR >>> (14 * i)) % 16384
  let a := (ACT >>> (4 * i)) % 16
  ord5 (dec i) || i.beq r0 ||
    (Nat.blt 0 a && Nat.blt a 10 && Nat.blt p 15625 && !(ord5 (dec p)) &&
      Nat.blt ((DEP >>> (4 * p)) % 16) ((DEP >>> (4 * i)) % 16) && f25Step i a p)

/-- Check `n` consecutive fusion rows starting at `lo`. -/
@[expose] def f25Chunk (PAR ACT DEP r0 lo n : ℕ) : Bool :=
  allBelow (fun t => f25Row PAR ACT DEP r0 (lo + t)) n

/-- A verified fusion chunk verifies each of its rows. -/
theorem f25Chunk_spec (PAR ACT DEP r0 lo : ℕ) : ∀ n, f25Chunk PAR ACT DEP r0 lo n = true →
    ∀ t < n, f25Row PAR ACT DEP r0 (lo + t) = true := fun _ h t ht => allBelow_spec h t ht

end CFSG.KC.BM.PcFive
