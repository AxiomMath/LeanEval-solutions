module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_0
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_1
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_2
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_3
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_4
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_5
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_6
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_7
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_8
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_9
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_10
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_11
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_12
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_13
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_14
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_15
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_16
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_17
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_18
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_19
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_20
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_21
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_22
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_23
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_24
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_25
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_26
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_27
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_28
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_29
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_30
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_31
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_32
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_33
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_34
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_35
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_36
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_37
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_38
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_39
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_40
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_41
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_42
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_43
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_44
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_45
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_46
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_47
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_48
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_49
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_50
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_51
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_52
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_53
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_54
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_55
public import LeanEval.Ore.Sporadic.HNK.Chk.Bnd_56

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggBnd : ∀ x, 0 ≤ x → x < 1140000 → PBnd x :=
  (rangeApp (P := PBnd) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_0) (rangeApp (P := PBnd) (chkBnd_spec Bnd_1) (chkBnd_spec Bnd_2))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_3) (chkBnd_spec Bnd_4)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_5) (chkBnd_spec Bnd_6)))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_7) (rangeApp (P := PBnd) (chkBnd_spec Bnd_8) (chkBnd_spec Bnd_9))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_10) (chkBnd_spec Bnd_11)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_12) (chkBnd_spec Bnd_13))))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_14) (rangeApp (P := PBnd) (chkBnd_spec Bnd_15) (chkBnd_spec Bnd_16))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_17) (chkBnd_spec Bnd_18)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_19) (chkBnd_spec Bnd_20)))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_21) (rangeApp (P := PBnd) (chkBnd_spec Bnd_22) (chkBnd_spec Bnd_23))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_24) (chkBnd_spec Bnd_25)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_26) (chkBnd_spec Bnd_27)))))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_28) (rangeApp (P := PBnd) (chkBnd_spec Bnd_29) (chkBnd_spec Bnd_30))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_31) (chkBnd_spec Bnd_32)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_33) (chkBnd_spec Bnd_34)))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_35) (rangeApp (P := PBnd) (chkBnd_spec Bnd_36) (chkBnd_spec Bnd_37))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_38) (chkBnd_spec Bnd_39)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_40) (chkBnd_spec Bnd_41))))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_42) (rangeApp (P := PBnd) (chkBnd_spec Bnd_43) (chkBnd_spec Bnd_44))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_45) (chkBnd_spec Bnd_46)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_47) (chkBnd_spec Bnd_48)))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_49) (chkBnd_spec Bnd_50)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_51) (chkBnd_spec Bnd_52))) (rangeApp (P := PBnd) (rangeApp (P := PBnd) (chkBnd_spec Bnd_53) (chkBnd_spec Bnd_54)) (rangeApp (P := PBnd) (chkBnd_spec Bnd_55) (chkBnd_spec Bnd_56)))))))

end CFSG.LeanEval.Ore.HNK
