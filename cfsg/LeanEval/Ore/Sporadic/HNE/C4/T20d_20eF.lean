module

public import LeanEval.Ore.Sporadic.HNE.C4.C20dA
public import LeanEval.Ore.Sporadic.HNE.C4.C20eA
public import LeanEval.Ore.Sporadic.HNE.C4.T20d_20eS0

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes20d_20e : ∀ k < 1920, nodeZero 20 cs20d cs20e k := by
  intro k hk
  exact (zeroRange_spec zr20d_20e_0) k (Nat.zero_le _) hk

theorem twin20d_20e : ¬ IsConj (evalWord hg4 w20d : JH) (evalWord hg4 w20e : JH) :=
  not_isConj_twin w20d w20e ok20d ok20e 10 pow20d pow20e valid20d valid20e base20d base20e 20
    nodes20d_20e

end CFSG.LeanEval.Ore.HNE
