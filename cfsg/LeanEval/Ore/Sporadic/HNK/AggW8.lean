module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_0
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_1
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_2
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_3
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_4
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_5
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_6
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_7
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_8
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_9
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_10
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_11
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_12
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_13
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_14
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_15
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_16
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_17
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_18
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_19
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_20
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_21
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_22
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_23
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_24
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_25
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_26
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_27
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_28
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_29
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_30
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_31
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_32
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_33
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_34
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_35
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_36
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_37
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_38
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_39
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_40
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_41
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_42
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_43
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_44
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_45
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_46
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_47
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_48
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_49
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_50
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_51
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_52
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_53
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_54
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_55
public import LeanEval.Ore.Sporadic.HNK.Chk.W8_56

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggW8 : ∀ x, 0 ≤ x → x < 1140000 → PW8 x :=
  (rangeApp (P := PW8) (rangeApp (P := PW8) (rangeApp (P := PW8) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_0) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_1) (chkWord_spec (l := 8) W8_2))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_3) (chkWord_spec (l := 8) W8_4)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_5) (chkWord_spec (l := 8) W8_6)))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_7) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_8) (chkWord_spec (l := 8) W8_9))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_10) (chkWord_spec (l := 8) W8_11)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_12) (chkWord_spec (l := 8) W8_13))))) (rangeApp (P := PW8) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_14) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_15) (chkWord_spec (l := 8) W8_16))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_17) (chkWord_spec (l := 8) W8_18)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_19) (chkWord_spec (l := 8) W8_20)))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_21) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_22) (chkWord_spec (l := 8) W8_23))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_24) (chkWord_spec (l := 8) W8_25)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_26) (chkWord_spec (l := 8) W8_27)))))) (rangeApp (P := PW8) (rangeApp (P := PW8) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_28) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_29) (chkWord_spec (l := 8) W8_30))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_31) (chkWord_spec (l := 8) W8_32)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_33) (chkWord_spec (l := 8) W8_34)))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_35) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_36) (chkWord_spec (l := 8) W8_37))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_38) (chkWord_spec (l := 8) W8_39)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_40) (chkWord_spec (l := 8) W8_41))))) (rangeApp (P := PW8) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_42) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_43) (chkWord_spec (l := 8) W8_44))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_45) (chkWord_spec (l := 8) W8_46)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_47) (chkWord_spec (l := 8) W8_48)))) (rangeApp (P := PW8) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_49) (chkWord_spec (l := 8) W8_50)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_51) (chkWord_spec (l := 8) W8_52))) (rangeApp (P := PW8) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_53) (chkWord_spec (l := 8) W8_54)) (rangeApp (P := PW8) (chkWord_spec (l := 8) W8_55) (chkWord_spec (l := 8) W8_56)))))))

end CFSG.LeanEval.Ore.HNK
