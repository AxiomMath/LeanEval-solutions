module

public import LeanEval.Ore.Sporadic.HNE.C4.C10dA
public import LeanEval.Ore.Sporadic.HNE.C4.C10eA
public import LeanEval.Ore.Sporadic.HNE.C4.T10d_10eS0

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes10d_10e : ∀ k < 1920, nodeZero 10 cs10d cs10e k := by
  intro k hk
  exact (zeroRange_spec zr10d_10e_0) k (Nat.zero_le _) hk

theorem twin10d_10e : ¬ IsConj (evalWord hg4 w10d : JH) (evalWord hg4 w10e : JH) :=
  not_isConj_twin w10d w10e ok10d ok10e 5 pow10d pow10e valid10d valid10e base10d base10e 10
    nodes10d_10e

end CFSG.LeanEval.Ore.HNE
