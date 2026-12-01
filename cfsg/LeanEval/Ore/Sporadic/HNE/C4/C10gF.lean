module

public import LeanEval.Ore.Sporadic.HNE.C4.C10gA
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS0
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS1
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS2
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS3
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS4
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS5
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS6
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS7
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS8
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS9
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS10
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS11
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS12
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS13
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS14
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS15
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS16
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS17
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS18
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS19
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS20
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS21
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS22
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS23
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS24
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS25
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS26
public import LeanEval.Ore.Sporadic.HNE.C4.C10gS27

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes10g : ∀ i < 3, ∀ k < cntT i, nodeOK 10 cs10g A10g i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 10 cs10g A10g 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch10g_0) (nodeRange_spec srch10g_1)) (nodeRange_spec srch10g_2)) (nodeRange_spec srch10g_3)) (nodeRange_spec srch10g_4)) (nodeRange_spec srch10g_5)) (nodeRange_spec srch10g_6)) (nodeRange_spec srch10g_7)) (nodeRange_spec srch10g_8)) (nodeRange_spec srch10g_9)) (nodeRange_spec srch10g_10)) (nodeRange_spec srch10g_11)) (nodeRange_spec srch10g_12)) (nodeRange_spec srch10g_13)) (nodeRange_spec srch10g_14)) (nodeRange_spec srch10g_15)) (nodeRange_spec srch10g_16)) (nodeRange_spec srch10g_17)) (nodeRange_spec srch10g_18)) (nodeRange_spec srch10g_19)) (nodeRange_spec srch10g_20)) (nodeRange_spec srch10g_21)) (nodeRange_spec srch10g_22)) (nodeRange_spec srch10g_23)) (nodeRange_spec srch10g_24)) (nodeRange_spec srch10g_25)) (nodeRange_spec srch10g_26)) (nodeRange_spec srch10g_27))
  have h1 := nodeRange_spec srch10g_hi.1
  have h2 := nodeRange_spec srch10g_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent10g :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w10g : JH)} : Set JH)) ≤ 100 :=
  le_trans (cent_class' w10g ok10g 5 pow10g valid10g base10g 10 A10g nodes10g)
    (by decide : Nprod A10g 0 3 ≤ 100)

end CFSG.LeanEval.Ore.HNE
