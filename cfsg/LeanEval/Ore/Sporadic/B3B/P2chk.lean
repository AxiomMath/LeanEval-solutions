module

public import LeanEval.Ore.Sporadic.B3B.P2Defs
public import Mathlib.GroupTheory.Sylow

/-!
# B3B model: kernel checks for the Sylow-2 table (decoding, ordering, BFS tree, generators)

`P2 := ⟨gl 0, …, gl 3⟩`.  Elements are `mOf (pcode k)`, `k < 8192`.  Kernel checks: the table is closed under right
multiplication by the generators (`closure_all`), the codes are strictly increasing and decode injectively
(`encOK`, `sortedOK`), and the BFS tree reaches every index (`treeOK`).  Hence `Nat.card P2 = 2^13`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

@[expose] def encM (M : Mat8) : ℕ := ∑ i : Fin 8, ∑ j : Fin 8, (M i j).val * 3 ^ (8 * i.val + j.val)

theorem encOK : (List.range 8192).all (fun k => Nat.beq (encM (mOf (pcode k))) (pcode k)) = true := by
  decide +kernel

theorem sortedOK : (List.range 8191).all (fun k => Nat.blt (pcode k) (pcode (k + 1))) = true := by
  decide +kernel

theorem treeOK : (List.range 8192).all (fun k => Nat.beq k PI0 || (Nat.beq (pdep (ppar k) + 1) (pdep k) &&
    Nat.blt (ppar k) 8192 && Nat.blt (plet k) 4 && Nat.beq (pnx (ppar k) (plet k)) k)) = true := by
  decide +kernel

theorem rootOK : pdep PI0 = 0 ∧ PI0 < 8192 ∧ mOf (pcode PI0) = 1 := by decide +kernel

theorem gensOK : ∀ l < 4, PGM.getD l 1 = Wm (PGW.getD l []) := by decide +kernel


end CFSG.LeanEval.Ore.B3B.H3a
