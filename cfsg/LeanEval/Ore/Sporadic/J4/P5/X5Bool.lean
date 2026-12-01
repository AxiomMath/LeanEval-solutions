module

public import LeanEval.Ore.Sporadic.J4.P5.X5Chk
public import LeanEval.Ore.Sporadic.J4.P5.X5Data
import CFSG.Certificates.Kernel.Common.Harness

/-!
# `J4-P`, `p = 5`: the kernel-checked Boolean statements (matrix arithmetic via `quickRfl`)
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open CFSG.Sporadic.J4.QT2A

@[expose] noncomputable def beqW (u v : List Int) : Bool := Nat.beq (Wy u) (Wy v)

@[expose] def gw (L : List (List Int)) (i : Nat) : List Int := L.getD i []

@[expose] def slW : List (List Int) := sgW ++ sgW.map invW

@[expose] def pw (k : Nat) (w : List Int) : List Int := (List.replicate k w).flatten

@[expose] def yW (i : Nat) : List Int := gw csW i ++ x7W ++ invW (gw csW i)

@[expose] def tgtW (i : Nat) : List Int :=
  if i < 7 then [1] ++ gw repsW i else if i = 7 then [1] ++ x7W else [1] ++ invW x7W

@[expose] noncomputable def chkTab : Bool := (List.range 64).all fun l => (List.range 6).all fun k =>
  beqW (gw eW l ++ gw slW k) (gw eW ((Ttab.getD l []).getD k 0))

@[expose] def chkPar : Bool := (List.range 63).all fun i =>
  parT.getD (i + 1) 0 < i + 1 && (Ttab.getD (parT.getD (i + 1) 0) []).getD (genT.getD (i + 1) 1 - 1) 0 == i + 1 &&
    1 ≤ genT.getD (i + 1) 1 && genT.getD (i + 1) 1 ≤ 6

@[expose] noncomputable def chkDistinct : Bool := (List.range 64).all fun i => (List.range i).all fun j =>
  beqW (gw eW i) (gw eW j) == false

@[expose] noncomputable def chkConj : Bool := (List.range 64).all fun l =>
  beqW (gw eW l ++ gw cjW l) (gw cjW l ++ gw repsW (rho.getD l 0))

@[expose] noncomputable def chkCent : Bool := (List.range 8).all fun i => beqW ([1] ++ [(i : Int) + 1]) ([(i : Int) + 1] ++ [1])

@[expose] noncomputable def chkN : Bool := beqW [-9, 1, 9] [1, 1]

@[expose] noncomputable def chk7 : Bool :=
  beqW (pw 7 x7W) [] && (beqW x7W [] == false) && beqW (pw 3 mW) [] &&
    beqW (mW ++ x7W) (x7W ++ x7W ++ mW)

@[expose] noncomputable def chkDist9 : Bool := (List.range 9).all fun i => (List.range 9).all fun j =>
  decide (i < j) = false || (List.range 7).all fun k => beqW (yW i) (pw k (yW j)) == false

@[expose] noncomputable def chkWit : Bool := (List.range 9).all fun i =>
  beqW (tgtW i ++ gw witYW i ++ gw witXW i) (gw witXW i ++ gw witYW i)

@[expose] def okLetter (l : Int) : Bool := decide (1 ≤ l.natAbs) && decide (l.natAbs ≤ 8)

@[expose] def okWord (w : List Int) : Bool := w.all okLetter

@[expose] def chkLetters : Bool :=
  eW.all okWord && cjW.all okWord && sgW.all okWord && repsW.all okWord && okWord x7W &&
    okWord mW && csW.all okWord

theorem chkLetters_true : chkLetters = true := by decide +kernel

theorem chkTab_true : chkTab = true := by quickRfl
theorem chkPar_true : chkPar = true := by decide +kernel
theorem chkDistinct_true : chkDistinct = true := by quickRfl
theorem chkConj_true : chkConj = true := by quickRfl
theorem chkCent_true : chkCent = true := by quickRfl
theorem chkN_true : chkN = true := by quickRfl
theorem chk7_true : chk7 = true := by quickRfl
theorem chkDist9_true : chkDist9 = true := by quickRfl
theorem chkWit_true : chkWit = true := by quickRfl

end CFSG.LeanEval.Ore.J4P5
