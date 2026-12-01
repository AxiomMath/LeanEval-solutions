module

public import LeanEval.Ore.Sporadic.HN5b.OStab
public import LeanEval.Ore.Sporadic.HN5b.OFacts2
public import LeanEval.Ore.Sporadic.HN5b.Reach
public import CFSG.Sporadic.HNOddCore.SixA
import Mathlib.Tactic.IntervalCases

/-!
# Cheap lane evaluation: positive words through chunked α, β tables

`aJ² = 1` and `bJ³ = 1`, so every word is equivalent to a word in the letters `0 = aJ`, `2 = bJ`.  The image of a lane
under such a word is computed by table lookups in `4096`-entry chunks of the packed tables `Om.alpha`, `Om.beta`
(a kernel evaluation of `benesPerm` on the full `2^21`-lane masks is too expensive for long words).
-/

public section

set_option maxRecDepth 400000

namespace Om

open CFSG.KC CFSG.KC.Loop CFSG.KC.YModel CFSG.KC.YModel.Sch CFSG.KC.Benes

@[expose] noncomputable def tabChunk (T c : Nat) : Nat :=
  Nat.mod (Nat.shiftRight T (Nat.mul 131072 c)) (Nat.pow 2 131072)

@[expose] noncomputable def chunksOf (T : Nat) : List Nat := (List.range 376).map (tabChunk T)

@[expose] noncomputable def chunksA : List Nat := chunksOf Om.alpha
@[expose] noncomputable def chunksB : List Nat := chunksOf Om.beta

@[expose] noncomputable def lookC (ch : List Nat) (p : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (ch.getD (Nat.div p 4096) 0) (Nat.mul 32 (Nat.mod p 4096))) 2097152

/-- one lane step for the letters `0` (α) and `2` (β) -/
@[expose] noncomputable def stepP (a l : Nat) : Nat :=
  if l = 0 then lookC chunksA a else lookC chunksB a

/-- strict left fold -/
@[expose] noncomputable def foldS (f : Nat → Nat → Nat) : Nat → List Nat → Nat
  | a, [] => a
  | a, x :: xs => strictN (f a x) (fun b => foldS f b xs)

/-- lane image of lane `i` under the word `w` (rightmost letter acts first) -/
@[expose] noncomputable def lookWord (w : List Nat) (i : Nat) : Nat := foldS stepP i w.reverse

theorem foldS_eq (f : Nat → Nat → Nat) (l : List Nat) : ∀ a, foldS f a l = l.foldl f a := by
  induction l with
  | nil => intro a; rfl
  | cons x xs ih => intro a; show strictN (f a x) (fun b => foldS f b xs) = _; rw [strictN_eq3, ih]; rfl

theorem chunk_look (T c j : ℕ) (hj : j < 4096) :
    (((T >>> (131072 * c)) % 2 ^ 131072) >>> (32 * j)) % 2 ^ 21 = (T >>> (32 * (4096 * c + j))) % 2 ^ 21 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 21
  · have h1 : 32 * j + i < 131072 := by omega
    have h2 : 131072 * c + (32 * j + i) = 32 * (4096 * c + j) + i := by ring
    simp [hi, h1, h2]
  · simp [hi]

theorem look_eq (T : ℕ) {p : ℕ} (hp : p < 1539000) :
    lookC (chunksOf T) p = (T >>> (32 * p)) % 2 ^ 21 := by
  have hc : p / 4096 < 376 := by omega
  have e : (chunksOf T).getD (p / 4096) 0 = tabChunk T (p / 4096) := by
    simp [chunksOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  have c21 : (2097152 : ℕ) = 2 ^ 21 := by norm_num
  have := chunk_look T (p / 4096) (p % 4096) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod p 4096] at this
  show (((chunksOf T).getD (p / 4096) 0) >>> (32 * (p % 4096))) % 2097152 = _
  rw [e, c21]
  exact this

end Om
