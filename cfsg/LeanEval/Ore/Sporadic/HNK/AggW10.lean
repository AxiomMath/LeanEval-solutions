module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_0
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_1
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_2
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_3
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_4
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_5
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_6
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_7
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_8
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_9
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_10
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_11
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_12
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_13
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_14
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_15
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_16
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_17
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_18
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_19
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_20
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_21
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_22
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_23
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_24
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_25
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_26
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_27
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_28
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_29
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_30
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_31
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_32
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_33
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_34
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_35
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_36
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_37
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_38
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_39
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_40
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_41
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_42
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_43
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_44
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_45
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_46
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_47
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_48
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_49
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_50
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_51
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_52
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_53
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_54
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_55
public import LeanEval.Ore.Sporadic.HNK.Chk.W10_56

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggW10 : ∀ x, 0 ≤ x → x < 1140000 → PW10 x :=
  (rangeApp (P := PW10) (rangeApp (P := PW10) (rangeApp (P := PW10) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_0) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_1) (chkWord_spec (l := 10) W10_2))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_3) (chkWord_spec (l := 10) W10_4)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_5) (chkWord_spec (l := 10) W10_6)))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_7) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_8) (chkWord_spec (l := 10) W10_9))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_10) (chkWord_spec (l := 10) W10_11)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_12) (chkWord_spec (l := 10) W10_13))))) (rangeApp (P := PW10) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_14) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_15) (chkWord_spec (l := 10) W10_16))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_17) (chkWord_spec (l := 10) W10_18)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_19) (chkWord_spec (l := 10) W10_20)))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_21) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_22) (chkWord_spec (l := 10) W10_23))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_24) (chkWord_spec (l := 10) W10_25)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_26) (chkWord_spec (l := 10) W10_27)))))) (rangeApp (P := PW10) (rangeApp (P := PW10) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_28) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_29) (chkWord_spec (l := 10) W10_30))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_31) (chkWord_spec (l := 10) W10_32)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_33) (chkWord_spec (l := 10) W10_34)))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_35) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_36) (chkWord_spec (l := 10) W10_37))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_38) (chkWord_spec (l := 10) W10_39)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_40) (chkWord_spec (l := 10) W10_41))))) (rangeApp (P := PW10) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_42) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_43) (chkWord_spec (l := 10) W10_44))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_45) (chkWord_spec (l := 10) W10_46)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_47) (chkWord_spec (l := 10) W10_48)))) (rangeApp (P := PW10) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_49) (chkWord_spec (l := 10) W10_50)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_51) (chkWord_spec (l := 10) W10_52))) (rangeApp (P := PW10) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_53) (chkWord_spec (l := 10) W10_54)) (rangeApp (P := PW10) (chkWord_spec (l := 10) W10_55) (chkWord_spec (l := 10) W10_56)))))))

end CFSG.LeanEval.Ore.HNK
