module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.MLoc.NonReal.W104
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm

@[expose] def l0 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0
@[expose] def r0 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p2
@[expose] def l1 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p2 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p2
@[expose] def r1 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p4
@[expose] def l2 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p4 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p4
@[expose] def r2 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p8
@[expose] def l3 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p8 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p8
@[expose] def r3 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p16
@[expose] def l4 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p16
@[expose] def r4 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p17
@[expose] def l5 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p17 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p17
@[expose] def r5 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p34
@[expose] def l6 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p34
@[expose] def r6 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p35
@[expose] def l7 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p4
@[expose] def r7 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p5
@[expose] def l8 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p5 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p5
@[expose] def r8 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p10
@[expose] def l9 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p10 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p10
@[expose] def r9 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p20
@[expose] def l10 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p20 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p20
@[expose] def r10 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p40
@[expose] def l11 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p2
@[expose] def r11 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p3
@[expose] def l12 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p3 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p3
@[expose] def r12 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p6
@[expose] def l13 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p6 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p6
@[expose] def r13 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p12
@[expose] def l14 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p12
@[expose] def r14 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p13
@[expose] def l15 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p13 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p13
@[expose] def r15 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p26
@[expose] def l16 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p26 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p26
@[expose] def r16 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p52
@[expose] def l17 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p6
@[expose] def r17 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p7
@[expose] def l18 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p7 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p7
@[expose] def r18 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p14
@[expose] def l19 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p14
@[expose] def r19 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p15
@[expose] def l20 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p15 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p15
@[expose] def r20 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p30
@[expose] def l21 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p30
@[expose] def r21 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p31
@[expose] def l22 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p31 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p31
@[expose] def r22 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p62
@[expose] def l23 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p62
@[expose] def r23 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p63
@[expose] def l24 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p16 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p16
@[expose] def r24 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p32
@[expose] def l25 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p32 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p32
@[expose] def r25 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p64
@[expose] def l26 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p64
@[expose] def r26 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p65
@[expose] def l27 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p8
@[expose] def r27 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p9
@[expose] def l28 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p9 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p9
@[expose] def r28 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p18
@[expose] def l29 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p18 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p18
@[expose] def r29 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p36
@[expose] def l30 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p36
@[expose] def r30 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p37
@[expose] def l31 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p37 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p37
@[expose] def r31 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p74
@[expose] def l32 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p74
@[expose] def r32 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p75
@[expose] def l33 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p10
@[expose] def r33 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p11
@[expose] def l34 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p11 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p11
@[expose] def r34 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p22
@[expose] def l35 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p22 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p22
@[expose] def r35 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p44
@[expose] def l36 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p44
@[expose] def r36 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p45
@[expose] def l37 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p45 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p45
@[expose] def r37 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p90
@[expose] def l38 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p90
@[expose] def r38 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p91
@[expose] def l39 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p52 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p52
@[expose] def r39 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p104
@[expose] def l40 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p52 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_Cs
@[expose] def r40 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_Cs ++ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l41 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p8
@[expose] def r41 : List Native.Gen := []
@[expose] def l42 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_N35
@[expose] def r42 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_N35 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p35
@[expose] def l43 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_N75
@[expose] def r43 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_N75 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p75
@[expose] def l44 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_N63
@[expose] def r44 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_N63 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p63
@[expose] def l45 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_W ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_W
@[expose] def r45 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_W_p2
@[expose] def l46 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p65 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_W
@[expose] def r46 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_W ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p91
@[expose] def l47 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p40 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_W
@[expose] def r47 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_W ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p40
@[expose] def l48 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3
@[expose] def r48 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3_p2
@[expose] def l49 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3_p2
@[expose] def r49 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3_p3
@[expose] def l50 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3
@[expose] def r50 : List Native.Gen := []
@[expose] def l51 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p52 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3
@[expose] def r51 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p52
@[expose] def l52 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p40 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3
@[expose] def r52 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_E3 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G0_p40
@[expose] def l53 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_X ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_Xi
@[expose] def r53 : List Native.Gen := []
@[expose] def l54 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_Yc ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_Yci
@[expose] def r54 : List Native.Gen := []
@[expose] def l55 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_Yci ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_Xi ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_Yc ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_X
@[expose] def r55 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G
@[expose] def l56 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G
@[expose] def r56 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p2
@[expose] def l57 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p2 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p2
@[expose] def r57 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p4
@[expose] def l58 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p4 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p4
@[expose] def r58 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p8
@[expose] def l59 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p2
@[expose] def r59 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p3
@[expose] def l60 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p3 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p3
@[expose] def r60 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p6
@[expose] def l61 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p6 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p6
@[expose] def r61 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p12
@[expose] def l62 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p12
@[expose] def r62 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p13
@[expose] def l63 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p13 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p13
@[expose] def r63 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p26
@[expose] def l64 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p26 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p26
@[expose] def r64 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p52
@[expose] def l65 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p52 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p52
@[expose] def r65 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p104
@[expose] def l66 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p52 ++ CFSG.LeanEval.Ore.M.NonReal.I104.w104_Cgc
@[expose] def r66 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_Cgc ++ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.tStarW
@[expose] def l67 : List Native.Gen := CFSG.LeanEval.Ore.M.NonReal.I104.w104_G_p8
@[expose] def r67 : List Native.Gen := []

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), (l29, r29), (l30, r30), (l31, r31), (l32, r32), (l33, r33), (l34, r34), (l35, r35), (l36, r36), (l37, r37), (l38, r38), (l39, r39), (l40, r40), (l41, r41), (l42, r42), (l43, r43), (l44, r44), (l45, r45), (l46, r46), (l47, r47), (l48, r48), (l49, r49), (l50, r50), (l51, r51), (l52, r52), (l53, r53), (l54, r54), (l55, r55), (l56, r56), (l57, r57), (l58, r58), (l59, r59), (l60, r60), (l61, r61), (l62, r62), (l63, r63), (l64, r64), (l65, r65), (l66, r66), (l67, r67)] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), (l29, r29), (l30, r30), (l31, r31), (l32, r32), (l33, r33), (l34, r34), (l35, r35), (l36, r36), (l37, r37), (l38, r38), (l39, r39), (l40, r40), ([], []), (l42, r42), (l43, r43), (l44, r44), (l45, r45), (l46, r46), (l47, r47), (l48, r48), (l49, r49), ([], []), (l51, r51), (l52, r52), (l53, r53), (l54, r54), (l55, r55), (l56, r56), (l57, r57), (l58, r58), (l59, r59), (l60, r60), (l61, r61), (l62, r62), (l63, r63), (l64, r64), (l65, r65), (l66, r66), ([], [])] ++ [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23), (l24, r24), (l25, r25), (l26, r26), (l27, r27), (l28, r28), (l29, r29), (l30, r30), (l31, r31), (l32, r32), (l33, r33), (l34, r34), (l35, r35), (l36, r36), (l37, r37), (l38, r38), (l39, r39), (l40, r40), ([], []), (l42, r42), (l43, r43), (l44, r44), (l45, r45), (l46, r46), (l47, r47), (l48, r48), (l49, r49), ([], []), (l51, r51), (l52, r52), (l53, r53), (l54, r54), (l55, r55), (l56, r56), (l57, r57), (l58, r58), (l59, r59), (l60, r60), (l61, r61), (l62, r62), (l63, r63), (l64, r64), (l65, r65), (l66, r66), ([], [])]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.NonReal.Kd104
