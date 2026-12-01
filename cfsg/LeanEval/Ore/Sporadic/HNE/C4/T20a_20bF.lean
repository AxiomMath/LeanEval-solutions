module

public import LeanEval.Ore.Sporadic.HNE.C4.C20aA
public import LeanEval.Ore.Sporadic.HNE.C4.C20bA
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS0
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS1
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS2
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS3
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS4
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS5
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS6
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS7
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS8
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS9
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS10
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS11
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS12
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS13
public import LeanEval.Ore.Sporadic.HNE.C4.T20a_20bS14

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes20a_20b : ∀ k < 1920, nodeZero 20 cs20a cs20b k := by
  intro k hk
  exact (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (zeroRange_spec zr20a_20b_0) (zeroRange_spec zr20a_20b_1)) (zeroRange_spec zr20a_20b_2)) (zeroRange_spec zr20a_20b_3)) (zeroRange_spec zr20a_20b_4)) (zeroRange_spec zr20a_20b_5)) (zeroRange_spec zr20a_20b_6)) (zeroRange_spec zr20a_20b_7)) (zeroRange_spec zr20a_20b_8)) (zeroRange_spec zr20a_20b_9)) (zeroRange_spec zr20a_20b_10)) (zeroRange_spec zr20a_20b_11)) (zeroRange_spec zr20a_20b_12)) (zeroRange_spec zr20a_20b_13)) (zeroRange_spec zr20a_20b_14)) k (Nat.zero_le _) hk

theorem twin20a_20b : ¬ IsConj (evalWord hg4 w20a : JH) (evalWord hg4 w20b : JH) :=
  not_isConj_twin w20a w20b ok20a ok20b 10 pow20a pow20b valid20a valid20b base20a base20b 20
    nodes20a_20b

end CFSG.LeanEval.Ore.HNE
