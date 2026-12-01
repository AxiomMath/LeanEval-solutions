module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkSurv2

/-!
# Fi24' bulk evaluation, (a)(3): the survivor bitset and its soundness

`survBits W hbs ord i` is the intersection, over `e < ord` and `j < i`, of the two label-row conditions of
`condK` for the identity prefix at level `i` (corpus coordinates):
`rowA e j = {u | labS (g^e u) cb_j = labS (g^e cb_i) cb_j}` and
`rowB e j = {u | labS u (g^e cb_j) = labS (g^e cb_j) cb_i}`, where `g = wordElt W` and `hbs j` is a
letter word with `evW (hbs j) 0 = cb_j`.  The diagonal condition `lab (g^e z) z = lab (g^e i) i` is dropped
(it only makes the survivor set larger, so soundness is unaffected).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Perm CFSG.Perm.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] noncomputable def cA (W : List ℕ) (hbs : List (List ℕ)) (e i j : ℕ) : ℕ :=
  fi24T.labC (piF (evW (pw W e ++ hbs.getD i []) 0)) (piF (evW (hbs.getD j []) 0))

@[expose] noncomputable def cB (W : List ℕ) (hbs : List (List ℕ)) (e i j : ℕ) : ℕ :=
  fi24T.labC (piF (evW (pw W e ++ hbs.getD j []) 0)) (piF (evW (hbs.getD i []) 0))

@[expose] noncomputable def rowA (W : List ℕ) (hbs hY : List (List ℕ)) (e i j : ℕ) : ℕ :=
  gatherW (pw W e) (labRowBits (hY.getD j []) (cA W hbs e i j))

@[expose] noncomputable def rowB (W : List ℕ) (hbs hY : List (List ℕ)) (e i j : ℕ) : ℕ :=
  labRowBits (pw W e ++ hY.getD j []) (cB W hbs e i j)

@[expose] noncomputable def rowsL (W : List ℕ) (hbs hY : List (List ℕ)) (ord i : ℕ) : List ℕ :=
  (List.range ord).flatMap fun e => (List.range i).flatMap fun j =>
    [rowA W hbs hY e i j, rowB W hbs hY e i j]

/-- the survivor bitset of the node with point words `hY` (`evW (hY j) 0` = corpus coordinate of
`ev x j`, `j < i`), restricted to the candidate mask `Mask` -/
@[expose] noncomputable def survBitsN (W : List ℕ) (hbs hY : List (List ℕ)) (ord i Mask : ℕ) : ℕ :=
  (rowsL W hbs hY ord i).foldl (· &&& ·) Mask

/-- the identity-prefix survivor bitset -/
@[expose] noncomputable def survBits (W : List ℕ) (hbs : List (List ℕ)) (ord i : ℕ) : ℕ :=
  survBitsN W hbs hbs ord i (2 ^ 306936 - 1)

theorem testBit_foldl_land (l : List ℕ) (V x : ℕ) :
    (l.foldl (· &&& ·) V).testBit x = (V.testBit x && l.all fun r => r.testBit x) := by
  induction l generalizing V with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, Nat.testBit_and]; simp [Bool.and_assoc]

theorem pw_lt26 {W : List ℕ} (hr : ∀ l ∈ W, l < 26) (e : ℕ) : ∀ l ∈ pw W e, l < 26 := by
  intro l hl
  unfold pw at hl
  simp only [List.mem_flatten, List.mem_replicate] at hl
  obtain ⟨_, ⟨_, rfl⟩, hl⟩ := hl
  exact hr l hl

theorem piF_base : ∀ j < 6, piF j = cb[j]! := by
  intro j hj; interval_cases j <;> decide +kernel

theorem cb_lt : ∀ j < 6, cb[j]! < 306936 := by
  intro j hj; interval_cases j <;> decide

end CFSG.LeanEval.Ore.Fi24S
