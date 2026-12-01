module

public import LeanEval.Ore.Sporadic.HNE.C4.C10cA
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS0
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS1
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS2
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS3
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS4
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS5
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS6
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS7
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS8
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS9
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS10
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS11
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS12
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS13
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS14
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS15
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS16
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS17
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS18
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS19
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS20
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS21
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS22
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS23
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS24
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS25
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS26
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS27
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS28
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS29
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS30
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS31
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS32
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS33
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS34
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS35
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS36
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS37
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS38
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS39
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS40
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS41
public import LeanEval.Ore.Sporadic.HNE.C4.C10cS42

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes10c : ∀ i < 3, ∀ k < cntT i, nodeOK 10 cs10c A10c i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 10 cs10c A10c 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch10c_0) (nodeRange_spec srch10c_1)) (nodeRange_spec srch10c_2)) (nodeRange_spec srch10c_3)) (nodeRange_spec srch10c_4)) (nodeRange_spec srch10c_5)) (nodeRange_spec srch10c_6)) (nodeRange_spec srch10c_7)) (nodeRange_spec srch10c_8)) (nodeRange_spec srch10c_9)) (nodeRange_spec srch10c_10)) (nodeRange_spec srch10c_11)) (nodeRange_spec srch10c_12)) (nodeRange_spec srch10c_13)) (nodeRange_spec srch10c_14)) (nodeRange_spec srch10c_15)) (nodeRange_spec srch10c_16)) (nodeRange_spec srch10c_17)) (nodeRange_spec srch10c_18)) (nodeRange_spec srch10c_19)) (nodeRange_spec srch10c_20)) (nodeRange_spec srch10c_21)) (nodeRange_spec srch10c_22)) (nodeRange_spec srch10c_23)) (nodeRange_spec srch10c_24)) (nodeRange_spec srch10c_25)) (nodeRange_spec srch10c_26)) (nodeRange_spec srch10c_27)) (nodeRange_spec srch10c_28)) (nodeRange_spec srch10c_29)) (nodeRange_spec srch10c_30)) (nodeRange_spec srch10c_31)) (nodeRange_spec srch10c_32)) (nodeRange_spec srch10c_33)) (nodeRange_spec srch10c_34)) (nodeRange_spec srch10c_35)) (nodeRange_spec srch10c_36)) (nodeRange_spec srch10c_37)) (nodeRange_spec srch10c_38)) (nodeRange_spec srch10c_39)) (nodeRange_spec srch10c_40)) (nodeRange_spec srch10c_41)) (nodeRange_spec srch10c_42))
  have h1 := nodeRange_spec srch10c_hi.1
  have h2 := nodeRange_spec srch10c_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent10c :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w10c : JH)} : Set JH)) ≤ 800 :=
  le_trans (cent_class' w10c ok10c 5 pow10c valid10c base10c 10 A10c nodes10c)
    (by decide : Nprod A10c 0 3 ≤ 800)

end CFSG.LeanEval.Ore.HNE
