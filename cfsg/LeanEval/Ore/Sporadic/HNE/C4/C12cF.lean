module

public import LeanEval.Ore.Sporadic.HNE.C4.C12cA
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS0
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS1
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS2
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS3
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS4
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS5
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS6
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS7
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS8
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS9
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS10
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS11
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS12
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS13
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS14
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS15
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS16
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS17
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS18
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS19
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS20
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS21
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS22
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS23
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS24
public import LeanEval.Ore.Sporadic.HNE.C4.C12cS25

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes12c : ∀ i < 3, ∀ k < cntT i, nodeOK 12 cs12c A12c i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 12 cs12c A12c 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch12c_0) (nodeRange_spec srch12c_1)) (nodeRange_spec srch12c_2)) (nodeRange_spec srch12c_3)) (nodeRange_spec srch12c_4)) (nodeRange_spec srch12c_5)) (nodeRange_spec srch12c_6)) (nodeRange_spec srch12c_7)) (nodeRange_spec srch12c_8)) (nodeRange_spec srch12c_9)) (nodeRange_spec srch12c_10)) (nodeRange_spec srch12c_11)) (nodeRange_spec srch12c_12)) (nodeRange_spec srch12c_13)) (nodeRange_spec srch12c_14)) (nodeRange_spec srch12c_15)) (nodeRange_spec srch12c_16)) (nodeRange_spec srch12c_17)) (nodeRange_spec srch12c_18)) (nodeRange_spec srch12c_19)) (nodeRange_spec srch12c_20)) (nodeRange_spec srch12c_21)) (nodeRange_spec srch12c_22)) (nodeRange_spec srch12c_23)) (nodeRange_spec srch12c_24)) (nodeRange_spec srch12c_25))
  have h1 := nodeRange_spec srch12c_hi.1
  have h2 := nodeRange_spec srch12c_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent12c :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w12c : JH)} : Set JH)) ≤ 12 :=
  le_trans (cent_class' w12c ok12c 6 pow12c valid12c base12c 12 A12c nodes12c)
    (by decide : Nprod A12c 0 3 ≤ 12)

end CFSG.LeanEval.Ore.HNE
