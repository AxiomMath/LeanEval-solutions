module

public import LeanEval.Ore.Sporadic.HNE.C4.C10hA
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS0
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS1
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS2
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS3
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS4
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS5
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS6
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS7
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS8
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS9
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS10
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS11
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS12
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS13
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS14
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS15
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS16
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS17
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS18
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS19
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS20
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS21
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS22
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS23
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS24
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS25
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS26
public import LeanEval.Ore.Sporadic.HNE.C4.C10hS27

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes10h : ∀ i < 3, ∀ k < cntT i, nodeOK 10 cs10h A10h i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 10 cs10h A10h 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch10h_0) (nodeRange_spec srch10h_1)) (nodeRange_spec srch10h_2)) (nodeRange_spec srch10h_3)) (nodeRange_spec srch10h_4)) (nodeRange_spec srch10h_5)) (nodeRange_spec srch10h_6)) (nodeRange_spec srch10h_7)) (nodeRange_spec srch10h_8)) (nodeRange_spec srch10h_9)) (nodeRange_spec srch10h_10)) (nodeRange_spec srch10h_11)) (nodeRange_spec srch10h_12)) (nodeRange_spec srch10h_13)) (nodeRange_spec srch10h_14)) (nodeRange_spec srch10h_15)) (nodeRange_spec srch10h_16)) (nodeRange_spec srch10h_17)) (nodeRange_spec srch10h_18)) (nodeRange_spec srch10h_19)) (nodeRange_spec srch10h_20)) (nodeRange_spec srch10h_21)) (nodeRange_spec srch10h_22)) (nodeRange_spec srch10h_23)) (nodeRange_spec srch10h_24)) (nodeRange_spec srch10h_25)) (nodeRange_spec srch10h_26)) (nodeRange_spec srch10h_27))
  have h1 := nodeRange_spec srch10h_hi.1
  have h2 := nodeRange_spec srch10h_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent10h :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w10h : JH)} : Set JH)) ≤ 100 :=
  le_trans (cent_class' w10h ok10h 5 pow10h valid10h base10h 10 A10h nodes10h)
    (by decide : Nprod A10h 0 3 ≤ 100)

end CFSG.LeanEval.Ore.HNE
