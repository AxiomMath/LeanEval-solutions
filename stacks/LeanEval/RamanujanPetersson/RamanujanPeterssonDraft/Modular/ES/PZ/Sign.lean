module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Region

set_option maxSynthPendingDepth 3

/-!
# Sign reflection for the Popa–Zagier coefficient functions

All the functions of `Region.lean` depend on `(a, b, c, d)` only through the signs of the ten
linear forms `a, b, c, d, a-c, a-d, a-d+b, b+c, d-b, a-d-c`.  We make this explicit
(`pzT1S`, …) so that pointwise identities can be proved by finite case analysis on signs.
-/

@[expose] public section

namespace RamanujanPetersson

/-- the signs of the ten linear forms. -/
structure Sg where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  ac : ℤ
  amd : ℤ
  amdb : ℤ
  bc : ℤ
  db : ℤ
  amdc : ℤ

def Sg.neg (s : Sg) : Sg :=
  ⟨-s.a, -s.b, -s.c, -s.d, -s.ac, -s.amd, -s.amdb, -s.bc, -s.db, -s.amdc⟩

def sgOf (a b c d : ℤ) : Sg :=
  ⟨Int.sign a, Int.sign b, Int.sign c, Int.sign d, Int.sign (a - c), Int.sign (a - d),
    Int.sign (a - d + b), Int.sign (b + c), Int.sign (d - b), Int.sign (a - d - c)⟩

def pzT1S (s : Sg) : ℚ :=
  if 0 ≤ s.c ∧ 0 < s.ac ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0
def pzT2S (s : Sg) : ℚ :=
  if 0 < s.db ∧ s.d ≤ 0 ∧ 0 ≤ s.amdb ∧ s.amdc ≤ 0 then wt2 (s.amdb = 0) (s.amdc = 0) (1 / 6)
  else 0
def pzT3S (s : Sg) : ℚ :=
  if s.a ≤ 0 ∧ 0 < s.c ∧ 0 ≤ s.amd ∧ s.amdc ≤ 0 ∧ s.bc ≤ 0 then
    wt3 (s.amd = 0) (s.amdc = 0) (s.bc = 0) else 0
def pzT4S (s : Sg) : ℚ :=
  if s.d ≤ 0 ∧ s.b < 0 ∧ 0 ≤ s.amd ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then
    wt3 (s.amd = 0) (s.amdb = 0) (s.bc = 0) else 0
def pzES (s : Sg) : ℚ :=
  if s.b < 0 ∧ 0 < s.c ∧ 0 ≤ s.amd ∧ s.amdb ≤ 0 ∧ s.amdc ≤ 0 then
    (if s.amdb = 0 ∧ s.amdc = 0 then 1 / 3
      else if s.amd = 0 ∨ s.amdb = 0 ∨ s.amdc = 0 then 1 / 2 else 1)
  else 0
def pzHS (s : Sg) : ℚ :=
  if s.c = 0 ∧ 0 < s.a ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0
def pzXS (s : Sg) : ℚ :=
  if s.b < 0 ∧ 0 < s.d ∧ 0 ≤ s.amd ∧ 0 ≤ s.bc then wt2 (s.amd = 0) (s.bc = 0) (1 / 4) else 0
def pzYS (s : Sg) : ℚ :=
  if 0 < s.c ∧ 0 < s.ac ∧ s.amdb ≤ 0 ∧ 0 ≤ s.bc then wt2 (s.amdb = 0) (s.bc = 0) (1 / 6) else 0
def pzZS (s : Sg) : ℚ :=
  if 0 < s.a ∧ 0 < s.c ∧ s.amdc ≤ 0 ∧ s.bc ≤ 0 then wt2 (s.amdc = 0) (s.bc = 0) (1 / 6) else 0
def pzFunS (s : Sg) : ℚ := pzT1S s - pzT2S s - pzT3S s - pzT4S s

theorem sgn_pos {x : ℤ} (h : 0 < x) : Int.sign x = 1 := Int.sign_eq_one_of_pos h
theorem sgn_neg {x : ℤ} (h : x < 0) : Int.sign x = -1 := Int.sign_eq_neg_one_of_neg h
theorem sgn_zero {x : ℤ} (h : x = 0) : Int.sign x = 0 := by simp [h]

end RamanujanPetersson
