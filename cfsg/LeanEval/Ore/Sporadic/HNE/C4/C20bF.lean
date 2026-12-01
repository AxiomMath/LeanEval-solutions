module

public import LeanEval.Ore.Sporadic.HNE.C4.C20bA
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS0
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS1
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS2
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS3
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS4
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS5
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS6
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS7
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS8
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS9
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS10
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS11
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS12
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS13
public import LeanEval.Ore.Sporadic.HNE.C4.C20bS14

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes20b : ∀ i < 3, ∀ k < cntT i, nodeOK 20 cs20b A20b i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 20 cs20b A20b 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch20b_0) (nodeRange_spec srch20b_1)) (nodeRange_spec srch20b_2)) (nodeRange_spec srch20b_3)) (nodeRange_spec srch20b_4)) (nodeRange_spec srch20b_5)) (nodeRange_spec srch20b_6)) (nodeRange_spec srch20b_7)) (nodeRange_spec srch20b_8)) (nodeRange_spec srch20b_9)) (nodeRange_spec srch20b_10)) (nodeRange_spec srch20b_11)) (nodeRange_spec srch20b_12)) (nodeRange_spec srch20b_13)) (nodeRange_spec srch20b_14))
  have h1 := nodeRange_spec srch20b_hi.1
  have h2 := nodeRange_spec srch20b_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent20b :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w20b : JH)} : Set JH)) ≤ 80 :=
  le_trans (cent_class' w20b ok20b 10 pow20b valid20b base20b 20 A20b nodes20b)
    (by decide : Nprod A20b 0 3 ≤ 80)

end CFSG.LeanEval.Ore.HNE
