module

public import LeanEval.Ore.Sporadic.HNE.C4.C20eA
public import LeanEval.Ore.Sporadic.HNE.C4.C20eS
public import LeanEval.Ore.Sporadic.HNE.C4.C20eS0
public import LeanEval.Ore.Sporadic.HNE.C4.C20eS1
public import LeanEval.Ore.Sporadic.HNE.C4.C20eS2
public import LeanEval.Ore.Sporadic.HNE.C4.C20eS3
public import LeanEval.Ore.Sporadic.HNE.C4.C20eS4
public import LeanEval.Ore.Sporadic.HNE.C4.C20eS5

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes20e : ∀ i < 3, ∀ k < cntT i, nodeOK 20 cs20e A20e i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 20 cs20e A20e 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch20e_0) (nodeRange_spec srch20e_1)) (nodeRange_spec srch20e_2)) (nodeRange_spec srch20e_3)) (nodeRange_spec srch20e_4)) (nodeRange_spec srch20e_5))
  have h1 := nodeRange_spec srch20e_hi.1
  have h2 := nodeRange_spec srch20e_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent20e :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w20e : JH)} : Set JH)) ≤ 20 :=
  le_trans (cent_class' w20e ok20e 10 pow20e valid20e base20e 20 A20e nodes20e)
    (by decide : Nprod A20e 0 3 ≤ 20)

end CFSG.LeanEval.Ore.HNE
