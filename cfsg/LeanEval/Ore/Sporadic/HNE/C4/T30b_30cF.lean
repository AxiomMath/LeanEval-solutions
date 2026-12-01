module

public import LeanEval.Ore.Sporadic.HNE.C4.C30bA
public import LeanEval.Ore.Sporadic.HNE.C4.C30cA
public import LeanEval.Ore.Sporadic.HNE.C4.T30b_30cS0

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes30b_30c : ∀ k < 1920, nodeZero 30 cs30b cs30c k := by
  intro k hk
  exact (zeroRange_spec zr30b_30c_0) k (Nat.zero_le _) hk

theorem twin30b_30c : ¬ IsConj (evalWord hg4 w30b : JH) (evalWord hg4 w30c : JH) :=
  not_isConj_twin w30b w30c ok30b ok30c 15 pow30b pow30c valid30b valid30c base30b base30c 30
    nodes30b_30c

end CFSG.LeanEval.Ore.HNE
