module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_0
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_1
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_2
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_3
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_4
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_5
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_6
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_7
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_8
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_9
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_10
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_11
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_12
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_13
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_14
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_15
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_16
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_17
public import LeanEval.Ore.Sporadic.HNK.Chk.D1_18

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggD1 : ∀ x, 0 ≤ x → x < 362880 → PD1 x :=
  (rangeApp (P := PD1) (rangeApp (P := PD1) (rangeApp (P := PD1) (rangeApp (P := PD1) (chkD1_spec D1_0) (chkD1_spec D1_1)) (rangeApp (P := PD1) (chkD1_spec D1_2) (chkD1_spec D1_3))) (rangeApp (P := PD1) (rangeApp (P := PD1) (chkD1_spec D1_4) (chkD1_spec D1_5)) (rangeApp (P := PD1) (chkD1_spec D1_6) (rangeApp (P := PD1) (chkD1_spec D1_7) (chkD1_spec D1_8))))) (rangeApp (P := PD1) (rangeApp (P := PD1) (rangeApp (P := PD1) (chkD1_spec D1_9) (chkD1_spec D1_10)) (rangeApp (P := PD1) (chkD1_spec D1_11) (rangeApp (P := PD1) (chkD1_spec D1_12) (chkD1_spec D1_13)))) (rangeApp (P := PD1) (rangeApp (P := PD1) (chkD1_spec D1_14) (chkD1_spec D1_15)) (rangeApp (P := PD1) (chkD1_spec D1_16) (rangeApp (P := PD1) (chkD1_spec D1_17) (chkD1_spec D1_18))))))

end CFSG.LeanEval.Ore.HNK
