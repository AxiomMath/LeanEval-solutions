module

public import LeanEval.Ore.Sporadic.HNE.C4.C10gA
public import LeanEval.Ore.Sporadic.HNE.C4.C10hA
public import LeanEval.Ore.Sporadic.HNE.C4.T10g_10hS0

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

theorem nodes10g_10h : ∀ k < 1920, nodeZero 10 cs10g cs10h k := by
  intro k hk
  exact (zeroRange_spec zr10g_10h_0) k (Nat.zero_le _) hk

theorem twin10g_10h : ¬ IsConj (evalWord hg4 w10g : JH) (evalWord hg4 w10h : JH) :=
  not_isConj_twin w10g w10h ok10g ok10h 5 pow10g pow10h valid10g valid10h base10g base10h 10
    nodes10g_10h

end CFSG.LeanEval.Ore.HNE
