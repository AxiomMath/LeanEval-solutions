module

public import LeanEval.Ore.Sporadic.HNE.C4.C30bA
public import LeanEval.Ore.Sporadic.HNE.C4.C30bS
public import LeanEval.Ore.Sporadic.HNE.C4.C30bS0
public import LeanEval.Ore.Sporadic.HNE.C4.C30bS1
public import LeanEval.Ore.Sporadic.HNE.C4.C30bS2
public import LeanEval.Ore.Sporadic.HNE.C4.C30bS3

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes30b : ∀ i < 3, ∀ k < cntT i, nodeOK 30 cs30b A30b i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 30 cs30b A30b 0 k := (rangeOK_append (rangeOK_append (rangeOK_append (nodeRange_spec srch30b_0) (nodeRange_spec srch30b_1)) (nodeRange_spec srch30b_2)) (nodeRange_spec srch30b_3))
  have h1 := nodeRange_spec srch30b_hi.1
  have h2 := nodeRange_spec srch30b_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent30b :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w30b : JH)} : Set JH)) ≤ 30 :=
  le_trans (cent_class' w30b ok30b 15 pow30b valid30b base30b 30 A30b nodes30b)
    (by decide : Nprod A30b 0 3 ≤ 30)

end CFSG.LeanEval.Ore.HNE
