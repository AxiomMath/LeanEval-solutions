module

public import LeanEval.Ore.Sporadic.M3B.Normal3.Lc

/-!
# M-3B P10′: kernel checks of the Sylow/centre certificate (base)
-/

public section

set_option maxRecDepth 1000000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

/-- Inverse word. -/
@[expose] def winv (w : List ℤ) : List ℤ := w.reverse.map (fun l => -l)

/-- Digits of the packed tables. -/
@[expose] def elt (n : ℕ) : ℕ := CFSG.LeanEval.Ore.Sporadic.digit (2 ^ 1008) LX n
@[expose] def par (n : ℕ) : ℕ := CFSG.LeanEval.Ore.Sporadic.digit 4096 PX n
@[expose] def lab (n : ℕ) : ℕ := CFSG.LeanEval.Ore.Sporadic.digit 4096 LBX n
@[expose] def idx (n i : ℕ) : ℕ := CFSG.LeanEval.Ore.Sporadic.digit 4096 IDX (3 * n + i)
@[expose] def perm (i : ℕ) : ℕ := CFSG.LeanEval.Ore.Sporadic.digit 4096 PERM i

theorem pc_ok : ∀ i < 3, Wc (pw i) = pcLit i := by decide +kernel

theorem letters_ok : ∀ i < 3, ∀ l ∈ pw i, l ∈ [1, 2, 3, -1, -2, -3] := by decide +kernel

theorem perm_ok : (∀ i < 2187, perm i < 2187) ∧ ∀ i < 2186, elt (perm i) < elt (perm (i + 1)) := by
  decide +kernel

/-- Code of `z * (g z g⁻¹)`. -/
@[expose] def xcode (c : ℕ) (g : List ℤ) : ℕ := mm c (mm (mm (Wc g) c) (Wc (winv g)))

@[expose] def powC (x : ℕ) : ℕ → ℕ
  | 0 => cId
  | m + 1 => mm (powC x m) x

theorem ids_ok : Zlit.length = 9 ∧ idW.length = 8 ∧ idM.length = 8 ∧ Zlit.getD 0 0 = cId ∧
    ∀ j < 8, (∀ l ∈ idW.getD j [], l ∈ [1, 2, 3, -1, -2, -3]) ∧
      mm (Wc (idW.getD j [])) (Wc (winv (idW.getD j []))) = cId ∧
      mm (Wc (winv (idW.getD j []))) (Wc (idW.getD j [])) = cId ∧
      powC (xcode (Zlit.getD (j + 1) 0) (idW.getD j [])) (idM.getD j 0) = cNeg := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B.N3
