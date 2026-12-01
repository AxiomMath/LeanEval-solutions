module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import LeanEval.Ore.Sporadic.B.P5ANc.Regs
public import LeanEval.Ore.Sporadic.B.P5ANc.Wf
public import LeanEval.Ore.Sporadic.B.P5ANc.FWf

public section

namespace CFSG.LeanEval.Ore.P5ANc

open CFSG.KC.BM CFSG.KC.BM.P5ANc

set_option maxRecDepth 100000

theorem fact_ne_one : stripMat W ≠ 1 := by
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  exact ne1 wf_W neW

end CFSG.LeanEval.Ore.P5ANc
