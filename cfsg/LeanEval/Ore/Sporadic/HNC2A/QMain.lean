module

public import LeanEval.Ore.Sporadic.HNC2A.CkDec
public import LeanEval.Ore.Sporadic.HNC2A.CkLab
public import LeanEval.Ore.Sporadic.HNC2A.CkCov
public import LeanEval.Ore.Sporadic.HNC2A.CkTs
public import LeanEval.Ore.Sporadic.HNC2A.CkFx
public import LeanEval.Ore.Sporadic.HNC2A.CkRep
public import LeanEval.Ore.Sporadic.HNC2A.CkCls0
public import LeanEval.Ore.Sporadic.HNC2A.CkCls1
public import LeanEval.Ore.Sporadic.HNC2A.CkCls2
public import LeanEval.Ore.Sporadic.HNC2A.CkCls3
public import LeanEval.Ore.Sporadic.HNC2A.CkCls4
public import LeanEval.Ore.Sporadic.HNC2A.CkCls5
public import LeanEval.Ore.Sporadic.HNC2A.CkPerm
public import LeanEval.Ore.Sporadic.HNC2A.CkLt
public import LeanEval.Ore.Sporadic.HNC2A.CkInj
public import LeanEval.Ore.Sporadic.HNC2A.CkActA
public import LeanEval.Ore.Sporadic.HNC2A.CkActB
public import LeanEval.Ore.Sporadic.HNC2A.CkFixZ
public import LeanEval.Ore.Sporadic.HNC2A.EqCk
public import LeanEval.Ore.Sporadic.HNC2A.Link
public import LeanEval.Ore.Sporadic.HNC2A.QW

/-!
# HN, the block `C(2A)`: the certificate for `HS.2` linked to `Kp`
-/

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier
open CFSG.LeanEval.Ore.CertKitFast.HNC2A.Q (data)

theorem hkill_pts : ∀ i < data.n, evalW zW (ptL.getD i 0) = ptL.getD i 0 := by
  intro i hi
  have hl : ptL.length = data.n := by decide +kernel
  have hmem : ptL.getD i 0 ∈ ptL := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have := List.all_eq_true.1 fixZ_true _ hmem
  simpa using this

theorem embD : EmbData data.n (fun i => ptL.getD i 0) (rd 11 data.CA) (rd 11 data.CB) := by
  have hl : ptL.length = data.n := by decide +kernel
  have := embData_of (l := ptL) (wd := 11) (CA := data.CA) (CB := data.CB) ltB_true injB_true
    actA_true actB_true
  rwa [hl] at this

theorem hW_ok : ∀ k < data.K, qW.getD k [] = qU.getD k [] ++ qC.getD k [] ++ invE (qU.getD k []) := by
  decide +kernel

theorem hU_ok : ∀ k < data.K, ∀ l ∈ qU.getD k [], l < 4 := by decide +kernel

theorem classOK_all : ∀ k < data.K, data.classOK k = true := by
  intro k hk
  have : data.K = 6 := by decide +kernel
  rw [this] at hk
  interval_cases k
  exacts [classOK_0, classOK_1, classOK_2, classOK_3, classOK_4, classOK_5]

end CFSG.LeanEval.Ore.HNC2A
