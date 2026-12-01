module

public import LeanEval.Ore.Sporadic.HNK.AggP
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_0
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_1
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_2
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_3
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_4
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_5
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_6
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_7
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_8
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_9
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_10
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_11
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_12
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_13
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_14
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_15
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_16
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_17
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_18
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_19
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_20
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_21
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_22
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_23
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_24
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_25
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_26
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_27
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_28
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_29
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_30
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_31
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_32
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_33
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_34
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_35
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_36
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_37
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_38
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_39
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_40
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_41
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_42
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_43
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_44
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_45
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_46
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_47
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_48
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_49
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_50
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_51
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_52
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_53
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_54
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_55
public import LeanEval.Ore.Sporadic.HNK.Chk.W4_56

public section
namespace CFSG.LeanEval.Ore.HNK

theorem aggW4 : ∀ x, 0 ≤ x → x < 1140000 → PW4 x :=
  (rangeApp (P := PW4) (rangeApp (P := PW4) (rangeApp (P := PW4) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_0) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_1) (chkWord_spec (l := 4) W4_2))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_3) (chkWord_spec (l := 4) W4_4)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_5) (chkWord_spec (l := 4) W4_6)))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_7) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_8) (chkWord_spec (l := 4) W4_9))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_10) (chkWord_spec (l := 4) W4_11)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_12) (chkWord_spec (l := 4) W4_13))))) (rangeApp (P := PW4) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_14) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_15) (chkWord_spec (l := 4) W4_16))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_17) (chkWord_spec (l := 4) W4_18)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_19) (chkWord_spec (l := 4) W4_20)))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_21) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_22) (chkWord_spec (l := 4) W4_23))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_24) (chkWord_spec (l := 4) W4_25)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_26) (chkWord_spec (l := 4) W4_27)))))) (rangeApp (P := PW4) (rangeApp (P := PW4) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_28) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_29) (chkWord_spec (l := 4) W4_30))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_31) (chkWord_spec (l := 4) W4_32)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_33) (chkWord_spec (l := 4) W4_34)))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_35) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_36) (chkWord_spec (l := 4) W4_37))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_38) (chkWord_spec (l := 4) W4_39)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_40) (chkWord_spec (l := 4) W4_41))))) (rangeApp (P := PW4) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_42) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_43) (chkWord_spec (l := 4) W4_44))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_45) (chkWord_spec (l := 4) W4_46)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_47) (chkWord_spec (l := 4) W4_48)))) (rangeApp (P := PW4) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_49) (chkWord_spec (l := 4) W4_50)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_51) (chkWord_spec (l := 4) W4_52))) (rangeApp (P := PW4) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_53) (chkWord_spec (l := 4) W4_54)) (rangeApp (P := PW4) (chkWord_spec (l := 4) W4_55) (chkWord_spec (l := 4) W4_56)))))))

end CFSG.LeanEval.Ore.HNK
