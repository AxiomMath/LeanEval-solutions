module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_0
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_1
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_2
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_3
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_4
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_5
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_6
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_7
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_8
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_9
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_10
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_11
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_12
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_13
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_14
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_15
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_16
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_17
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_18
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_19
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_20
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_21
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_22
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_23
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_24
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_25
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_26
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_27
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_28
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_29
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_30
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_31
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_32
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_33
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_34
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_35
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_36
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_37
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_38
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_39
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_40
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_41
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_42
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_43
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_44
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_45
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_46
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_47
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_48
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_49
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_50
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_51
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_52
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_53
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_54
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_55
public import LeanEval.Ore.Sporadic.HNK.Chk.W6_56

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggW6 : ∀ x, 0 ≤ x → x < 1140000 → PW6 x :=
  (rangeApp (P := PW6) (rangeApp (P := PW6) (rangeApp (P := PW6) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_0) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_1) (chkWord_spec (l := 6) W6_2))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_3) (chkWord_spec (l := 6) W6_4)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_5) (chkWord_spec (l := 6) W6_6)))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_7) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_8) (chkWord_spec (l := 6) W6_9))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_10) (chkWord_spec (l := 6) W6_11)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_12) (chkWord_spec (l := 6) W6_13))))) (rangeApp (P := PW6) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_14) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_15) (chkWord_spec (l := 6) W6_16))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_17) (chkWord_spec (l := 6) W6_18)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_19) (chkWord_spec (l := 6) W6_20)))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_21) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_22) (chkWord_spec (l := 6) W6_23))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_24) (chkWord_spec (l := 6) W6_25)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_26) (chkWord_spec (l := 6) W6_27)))))) (rangeApp (P := PW6) (rangeApp (P := PW6) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_28) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_29) (chkWord_spec (l := 6) W6_30))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_31) (chkWord_spec (l := 6) W6_32)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_33) (chkWord_spec (l := 6) W6_34)))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_35) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_36) (chkWord_spec (l := 6) W6_37))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_38) (chkWord_spec (l := 6) W6_39)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_40) (chkWord_spec (l := 6) W6_41))))) (rangeApp (P := PW6) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_42) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_43) (chkWord_spec (l := 6) W6_44))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_45) (chkWord_spec (l := 6) W6_46)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_47) (chkWord_spec (l := 6) W6_48)))) (rangeApp (P := PW6) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_49) (chkWord_spec (l := 6) W6_50)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_51) (chkWord_spec (l := 6) W6_52))) (rangeApp (P := PW6) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_53) (chkWord_spec (l := 6) W6_54)) (rangeApp (P := PW6) (chkWord_spec (l := 6) W6_55) (chkWord_spec (l := 6) W6_56)))))))

end CFSG.LeanEval.Ore.HNK
