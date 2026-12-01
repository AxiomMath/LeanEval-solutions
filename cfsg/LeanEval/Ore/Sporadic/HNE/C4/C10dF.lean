module

public import LeanEval.Ore.Sporadic.HNE.C4.C10dA
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS0
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS1
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS2
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS3
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS4
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS5
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS6
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS7
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS8
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS9
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS10
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS11
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS12
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS13
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS14
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS15
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS16
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS17
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS18
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS19
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS20
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS21
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS22
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS23
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS24
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS25
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS26
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS27
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS28
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS29
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS30
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS31
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS32
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS33
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS34
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS35
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS36
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS37
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS38
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS39
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS40
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS41
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS42
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS43
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS44
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS45
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS46
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS47
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS48
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS49
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS50
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS51
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS52
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS53
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS54
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS55
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS56
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS57
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS58
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS59
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS60
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS61
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS62
public import LeanEval.Ore.Sporadic.HNE.C4.C10dS63

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes10d : ∀ i < 3, ∀ k < cntT i, nodeOK 10 cs10d A10d i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 10 cs10d A10d 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch10d_0) (nodeRange_spec srch10d_1)) (nodeRange_spec srch10d_2)) (nodeRange_spec srch10d_3)) (nodeRange_spec srch10d_4)) (nodeRange_spec srch10d_5)) (nodeRange_spec srch10d_6)) (nodeRange_spec srch10d_7)) (nodeRange_spec srch10d_8)) (nodeRange_spec srch10d_9)) (nodeRange_spec srch10d_10)) (nodeRange_spec srch10d_11)) (nodeRange_spec srch10d_12)) (nodeRange_spec srch10d_13)) (nodeRange_spec srch10d_14)) (nodeRange_spec srch10d_15)) (nodeRange_spec srch10d_16)) (nodeRange_spec srch10d_17)) (nodeRange_spec srch10d_18)) (nodeRange_spec srch10d_19)) (nodeRange_spec srch10d_20)) (nodeRange_spec srch10d_21)) (nodeRange_spec srch10d_22)) (nodeRange_spec srch10d_23)) (nodeRange_spec srch10d_24)) (nodeRange_spec srch10d_25)) (nodeRange_spec srch10d_26)) (nodeRange_spec srch10d_27)) (nodeRange_spec srch10d_28)) (nodeRange_spec srch10d_29)) (nodeRange_spec srch10d_30)) (nodeRange_spec srch10d_31)) (nodeRange_spec srch10d_32)) (nodeRange_spec srch10d_33)) (nodeRange_spec srch10d_34)) (nodeRange_spec srch10d_35)) (nodeRange_spec srch10d_36)) (nodeRange_spec srch10d_37)) (nodeRange_spec srch10d_38)) (nodeRange_spec srch10d_39)) (nodeRange_spec srch10d_40)) (nodeRange_spec srch10d_41)) (nodeRange_spec srch10d_42)) (nodeRange_spec srch10d_43)) (nodeRange_spec srch10d_44)) (nodeRange_spec srch10d_45)) (nodeRange_spec srch10d_46)) (nodeRange_spec srch10d_47)) (nodeRange_spec srch10d_48)) (nodeRange_spec srch10d_49)) (nodeRange_spec srch10d_50)) (nodeRange_spec srch10d_51)) (nodeRange_spec srch10d_52)) (nodeRange_spec srch10d_53)) (nodeRange_spec srch10d_54)) (nodeRange_spec srch10d_55)) (nodeRange_spec srch10d_56)) (nodeRange_spec srch10d_57)) (nodeRange_spec srch10d_58)) (nodeRange_spec srch10d_59)) (nodeRange_spec srch10d_60)) (nodeRange_spec srch10d_61)) (nodeRange_spec srch10d_62)) (nodeRange_spec srch10d_63))
  have h1 := nodeRange_spec srch10d_hi.1
  have h2 := nodeRange_spec srch10d_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent10d :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w10d : JH)} : Set JH)) ≤ 600 :=
  le_trans (cent_class' w10d ok10d 5 pow10d valid10d base10d 10 A10d nodes10d)
    (by decide : Nprod A10d 0 3 ≤ 600)

end CFSG.LeanEval.Ore.HNE
