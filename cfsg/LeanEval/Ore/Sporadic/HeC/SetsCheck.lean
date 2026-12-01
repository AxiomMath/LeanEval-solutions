module

public import CFSG.Sporadic.He.Action
public import Certificates.Kernel.HeOrb.Final
public import LeanEval.Ore.Sporadic.HeC.SetsData
public import LeanEval.Ore.Sporadic.HeC.SetsChk1
public import LeanEval.Ore.Sporadic.HeC.SetsChkA
public import LeanEval.Ore.Sporadic.HeC.SetsChkB
public import LeanEval.Ore.Sporadic.HeC.SetsChkN

public section

namespace CFSG.LeanEval.Ore.HeC

open CFSG.Sporadic.He CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.KS.PEnum CFSG.KD.HeOrb CFSG.KC.HeOrb

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem idx_a (x : ℕ) (hx : x < 8330) : idx 8330 a x = r32 AL x := by
  rw [← rep_alpha x hx, show orb = OJ from orbitData_eq]
  exact alpha_ap hx

theorem idx_b (x : ℕ) (hx : x < 8330) : idx 8330 b x = r32 BE x := by
  rw [← rep_beta x hx, show orb = OJ from orbitData_eq]
  exact beta_ap hx

end CFSG.LeanEval.Ore.HeC
