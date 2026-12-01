module

public import LeanEval.Ore.Sporadic.HNE.C4.C30cA
public import LeanEval.Ore.Sporadic.HNE.C4.C30cS
public import LeanEval.Ore.Sporadic.HNE.C4.C30cS0
public import LeanEval.Ore.Sporadic.HNE.C4.C30cS1
public import LeanEval.Ore.Sporadic.HNE.C4.C30cS2
public import LeanEval.Ore.Sporadic.HNE.C4.C30cS3
public import LeanEval.Ore.Sporadic.HNE.C4.C30cS4
public import LeanEval.Ore.Sporadic.HNE.C4.C30cS5

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes30c : ∀ i < 3, ∀ k < cntT i, nodeOK 30 cs30c A30c i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 30 cs30c A30c 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch30c_0) (nodeRange_spec srch30c_1)) (nodeRange_spec srch30c_2)) (nodeRange_spec srch30c_3)) (nodeRange_spec srch30c_4)) (nodeRange_spec srch30c_5))
  have h1 := nodeRange_spec srch30c_hi.1
  have h2 := nodeRange_spec srch30c_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent30c :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w30c : JH)} : Set JH)) ≤ 30 :=
  le_trans (cent_class' w30c ok30c 15 pow30c valid30c base30c 30 A30c nodes30c)
    (by decide : Nprod A30c 0 3 ≤ 30)

end CFSG.LeanEval.Ore.HNE
