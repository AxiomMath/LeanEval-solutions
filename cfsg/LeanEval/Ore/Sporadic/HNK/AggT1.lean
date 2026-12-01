module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_0
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_1
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_2
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_3
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_4
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_5
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_6
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_7
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_8
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_9
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_10
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_11
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_12
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_13
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_14
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_15
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_16
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_17
public import LeanEval.Ore.Sporadic.HNK.Chk.T1_18

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggT1 : ∀ x, 0 ≤ x → x < 362880 → PT1 x :=
  (rangeApp (P := PT1) (rangeApp (P := PT1) (rangeApp (P := PT1) (rangeApp (P := PT1) (chkT1_spec T1_0) (chkT1_spec T1_1)) (rangeApp (P := PT1) (chkT1_spec T1_2) (chkT1_spec T1_3))) (rangeApp (P := PT1) (rangeApp (P := PT1) (chkT1_spec T1_4) (chkT1_spec T1_5)) (rangeApp (P := PT1) (chkT1_spec T1_6) (rangeApp (P := PT1) (chkT1_spec T1_7) (chkT1_spec T1_8))))) (rangeApp (P := PT1) (rangeApp (P := PT1) (rangeApp (P := PT1) (chkT1_spec T1_9) (chkT1_spec T1_10)) (rangeApp (P := PT1) (chkT1_spec T1_11) (rangeApp (P := PT1) (chkT1_spec T1_12) (chkT1_spec T1_13)))) (rangeApp (P := PT1) (rangeApp (P := PT1) (chkT1_spec T1_14) (chkT1_spec T1_15)) (rangeApp (P := PT1) (chkT1_spec T1_16) (rangeApp (P := PT1) (chkT1_spec T1_17) (chkT1_spec T1_18))))))

end CFSG.LeanEval.Ore.HNK
