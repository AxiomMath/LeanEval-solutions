module

public import LeanEval.Ore.Sporadic.HNE.C4.C20aA
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS0
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS1
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS2
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS3
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS4
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS5
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS6
public import LeanEval.Ore.Sporadic.HNE.C4.C20aS7

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes20a : ∀ i < 3, ∀ k < cntT i, nodeOK 20 cs20a A20a i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 20 cs20a A20a 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch20a_0) (nodeRange_spec srch20a_1)) (nodeRange_spec srch20a_2)) (nodeRange_spec srch20a_3)) (nodeRange_spec srch20a_4)) (nodeRange_spec srch20a_5)) (nodeRange_spec srch20a_6)) (nodeRange_spec srch20a_7))
  have h1 := nodeRange_spec srch20a_hi.1
  have h2 := nodeRange_spec srch20a_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent20a :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w20a : JH)} : Set JH)) ≤ 80 :=
  le_trans (cent_class' w20a ok20a 10 pow20a valid20a base20a 20 A20a nodes20a)
    (by decide : Nprod A20a 0 3 ≤ 80)

end CFSG.LeanEval.Ore.HNE
