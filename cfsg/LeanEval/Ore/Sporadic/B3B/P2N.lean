module

public import LeanEval.Ore.Sporadic.B3B.P2Defs
public import LeanEval.Ore.Sporadic.B3B.P2NData
public import LeanEval.Ore.Sporadic.B3B.FastMat

/-!
# B3B model: `NM` decoding of the Sylow-2 table, `NM` words, and the `NM` generators agree with the `Mat8` ones
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

@[expose] def nOf (c : ℕ) : NM :=
  (List.range 8).map fun i => (List.range 8).map fun j => c / 3 ^ (8 * i + j) % 3

theorem toM_nOf (c : ℕ) : toM (nOf c) = mOf c := by
  ext i j
  simp only [toM, mOf, Matrix.of_apply]
  unfold nOf
  rw [nget_map (fun i j => c / 3 ^ (8 * i + j) % 3) i.2 j.2]

@[expose] def nword (w : List ℕ) : NM := (w.map fun i => if i = 0 then NG0 else NG1).foldr nmul NI

theorem NG0_eq : toM NG0 = ((gS0 : G8) : Mat8) := by decide +kernel
theorem NG1_eq : toM NG1 = ((gS1 : G8) : Mat8) := by decide +kernel

theorem toM_nword (w : List ℕ) : toM (nword w) = Wm w := by
  induction w with
  | nil => simp only [nword, List.map_nil, List.foldr_nil, toM_NI, Wm, wordGL, List.prod_nil]; rfl
  | cons i w ih =>
    have h : nword (i :: w) = nmul (if i = 0 then NG0 else NG1) (nword w) := by
      simp [nword]
    have h2 : Wm (i :: w) = ((if i = 0 then gS0 else gS1 : G8) : Mat8) * Wm w := by
      simp only [Wm, wordGL, List.map_cons, List.prod_cons, Units.val_mul]
    rw [h, toM_nmul, ih, h2]
    congr 1
    split_ifs
    · exact NG0_eq
    · exact NG1_eq

theorem PGM_eq : ∀ l < 4, PGM.getD l 1 = toM (PGN.getD l []) := by decide +kernel

end CFSG.LeanEval.Ore.B3B.H3a
