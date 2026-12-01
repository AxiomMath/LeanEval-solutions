module

public import LeanEval.Ore.Sporadic.HNE.C4.C20dA
public import LeanEval.Ore.Sporadic.HNE.C4.C20dS
public import LeanEval.Ore.Sporadic.HNE.C4.C20dS0
public import LeanEval.Ore.Sporadic.HNE.C4.C20dS1
public import LeanEval.Ore.Sporadic.HNE.C4.C20dS2

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes20d : ∀ i < 3, ∀ k < cntT i, nodeOK 20 cs20d A20d i k := by
  have h0 : ∀ k, 0 ≤ k → k < 1920 → nodeOK 20 cs20d A20d 0 k := (rangeOK_append (rangeOK_append (nodeRange_spec srch20d_0) (nodeRange_spec srch20d_1)) (nodeRange_spec srch20d_2))
  have h1 := nodeRange_spec srch20d_hi.1
  have h2 := nodeRange_spec srch20d_hi.2
  intro i hi k hk
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h1 k (Nat.zero_le _) (by simpa [cntT] using hk)
  · exact h2 k (Nat.zero_le _) (by simpa [cntT] using hk)

theorem cent20d :
    Nat.card (Subgroup.centralizer ({(evalWord hg4 w20d : JH)} : Set JH)) ≤ 20 :=
  le_trans (cent_class' w20d ok20d 10 pow20d valid20d base20d 20 A20d nodes20d)
    (by decide : Nprod A20d 0 3 ≤ 20)

end CFSG.LeanEval.Ore.HNE
