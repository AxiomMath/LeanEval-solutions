module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_0
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_1
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_2
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_3
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_4
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_5
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_6
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_7
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_8
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_9
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_10
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_11
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_12
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_13
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_14
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_15
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_16
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_17
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_18
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_19
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_20
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_21
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_22
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_23
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_24
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_25
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_26
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_27
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_28
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_29
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_30
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_31
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_32
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_33
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_34
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_35
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_36
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_37
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_38
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_39
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_40
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_41
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_42
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_43
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_44
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_45
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_46
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_47
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_48
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_49
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_50
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_51
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_52
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_53
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_54
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_55
public import LeanEval.Ore.Sporadic.HNK.Chk.Inv_56

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggInv : ∀ x, 0 ≤ x → x < 1140000 → PInv x :=
  (rangeApp (P := PInv) (rangeApp (P := PInv) (rangeApp (P := PInv) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_0) (rangeApp (P := PInv) (chkInv_spec Inv_1) (chkInv_spec Inv_2))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_3) (chkInv_spec Inv_4)) (rangeApp (P := PInv) (chkInv_spec Inv_5) (chkInv_spec Inv_6)))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_7) (rangeApp (P := PInv) (chkInv_spec Inv_8) (chkInv_spec Inv_9))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_10) (chkInv_spec Inv_11)) (rangeApp (P := PInv) (chkInv_spec Inv_12) (chkInv_spec Inv_13))))) (rangeApp (P := PInv) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_14) (rangeApp (P := PInv) (chkInv_spec Inv_15) (chkInv_spec Inv_16))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_17) (chkInv_spec Inv_18)) (rangeApp (P := PInv) (chkInv_spec Inv_19) (chkInv_spec Inv_20)))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_21) (rangeApp (P := PInv) (chkInv_spec Inv_22) (chkInv_spec Inv_23))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_24) (chkInv_spec Inv_25)) (rangeApp (P := PInv) (chkInv_spec Inv_26) (chkInv_spec Inv_27)))))) (rangeApp (P := PInv) (rangeApp (P := PInv) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_28) (rangeApp (P := PInv) (chkInv_spec Inv_29) (chkInv_spec Inv_30))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_31) (chkInv_spec Inv_32)) (rangeApp (P := PInv) (chkInv_spec Inv_33) (chkInv_spec Inv_34)))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_35) (rangeApp (P := PInv) (chkInv_spec Inv_36) (chkInv_spec Inv_37))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_38) (chkInv_spec Inv_39)) (rangeApp (P := PInv) (chkInv_spec Inv_40) (chkInv_spec Inv_41))))) (rangeApp (P := PInv) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_42) (rangeApp (P := PInv) (chkInv_spec Inv_43) (chkInv_spec Inv_44))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_45) (chkInv_spec Inv_46)) (rangeApp (P := PInv) (chkInv_spec Inv_47) (chkInv_spec Inv_48)))) (rangeApp (P := PInv) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_49) (chkInv_spec Inv_50)) (rangeApp (P := PInv) (chkInv_spec Inv_51) (chkInv_spec Inv_52))) (rangeApp (P := PInv) (rangeApp (P := PInv) (chkInv_spec Inv_53) (chkInv_spec Inv_54)) (rangeApp (P := PInv) (chkInv_spec Inv_55) (chkInv_spec Inv_56)))))))

end CFSG.LeanEval.Ore.HNK
