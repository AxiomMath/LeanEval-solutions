module

public import LeanEval.Ore.Sporadic.HN5b.OConjData
public import LeanEval.Ore.Sporadic.HN5b.OSel
public import LeanEval.Ore.Sporadic.HN5b.OSound1
public import LeanEval.Ore.Sporadic.HN5b.OChk

/-! Kernel check: the key vectors of the 133 basis lanes form an invertible matrix, `V * W = 1` over `F_5`. -/

public section

namespace Om

/-- basis lane `k` -/
@[expose] def laneS (k : ℕ) : ℕ := Nat.mod (Nat.shiftRight HN5b.laneSPack (Nat.mul 32 k)) 4294967296

/-- entry `(i, l)` of `W` -/
@[expose] def entW (i l : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight HN5b.WPack (Nat.mul 8 (Nat.add (Nat.mul i 133) l))) 256

/-- `∑_{k < m} f k` -/
@[expose] def sumR (f : ℕ → ℕ) (m : ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add acc (f k)) m

/-- row `j` of `V * W`, entry `l`, reduced mod 5 -/
@[expose] def vwEnt (X : ℕ) (l : ℕ) : ℕ :=
  Nat.mod (sumR (fun k => Nat.mul (xv 2097152 X (laneS k)) (entW k l)) 133) 5

theorem vw_ok : allR 0 (fun j => allR 0 (fun l => Nat.beq (vwEnt (KcF j) l) (if j = l then 1 else 0)) 133) 133 = true := by
  decide +kernel

end Om
