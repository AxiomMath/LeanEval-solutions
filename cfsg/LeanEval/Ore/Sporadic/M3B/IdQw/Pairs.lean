module

public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
public import LeanEval.Ore.Sporadic.M3B.PLetters


public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQw

open CFSG.Monster.AxisCount CFSG.YGroups.Y443.EdgeNoncomm CFSG.LeanEval.Ore.M3B CFSG.YGroups.Y443

@[expose] def l0 : List Native.Gen := (actPair MwTab epsW tpwN 0).1
@[expose] def r0 : List Native.Gen := (actPair MwTab epsW tpwN 0).2
@[expose] def l1 : List Native.Gen := (actPair MwTab epsW tpwN 1).1
@[expose] def r1 : List Native.Gen := (actPair MwTab epsW tpwN 1).2
@[expose] def l2 : List Native.Gen := (actPair MwTab epsW tpwN 2).1
@[expose] def r2 : List Native.Gen := (actPair MwTab epsW tpwN 2).2
@[expose] def l3 : List Native.Gen := (actPair MwTab epsW tpwN 3).1
@[expose] def r3 : List Native.Gen := (actPair MwTab epsW tpwN 3).2
@[expose] def l4 : List Native.Gen := (actPair MwTab epsW tpwN 4).1
@[expose] def r4 : List Native.Gen := (actPair MwTab epsW tpwN 4).2
@[expose] def l5 : List Native.Gen := (actPair MwTab epsW tpwN 5).1
@[expose] def r5 : List Native.Gen := (actPair MwTab epsW tpwN 5).2
@[expose] def l6 : List Native.Gen := (actPair MwTab epsW tpwN 6).1
@[expose] def r6 : List Native.Gen := (actPair MwTab epsW tpwN 6).2
@[expose] def l7 : List Native.Gen := (actPair MwTab epsW tpwN 7).1
@[expose] def r7 : List Native.Gen := (actPair MwTab epsW tpwN 7).2
@[expose] def l8 : List Native.Gen := (actPair MwTab epsW tpwN 8).1
@[expose] def r8 : List Native.Gen := (actPair MwTab epsW tpwN 8).2
@[expose] def l9 : List Native.Gen := (actPair MwTab epsW tpwN 9).1
@[expose] def r9 : List Native.Gen := (actPair MwTab epsW tpwN 9).2
@[expose] def l10 : List Native.Gen := (actPair MwTab epsW tpwN 10).1
@[expose] def r10 : List Native.Gen := (actPair MwTab epsW tpwN 10).2
@[expose] def l11 : List Native.Gen := (actPair MwTab epsW tpwN 11).1
@[expose] def r11 : List Native.Gen := (actPair MwTab epsW tpwN 11).2
@[expose] def l12 : List Native.Gen := (actPair MwTab epsW tpwN 12).1
@[expose] def r12 : List Native.Gen := (actPair MwTab epsW tpwN 12).2
@[expose] def l13 : List Native.Gen := (actPair MwTab epsW tpwN 13).1
@[expose] def r13 : List Native.Gen := (actPair MwTab epsW tpwN 13).2
@[expose] def l14 : List Native.Gen := (actPair MwTab epsW tpwN 14).1
@[expose] def r14 : List Native.Gen := (actPair MwTab epsW tpwN 14).2
@[expose] def l15 : List Native.Gen := (actPair MwTab epsW tpwN 15).1
@[expose] def r15 : List Native.Gen := (actPair MwTab epsW tpwN 15).2
@[expose] def l16 : List Native.Gen := (actPair MwTab epsW tpwN 16).1
@[expose] def r16 : List Native.Gen := (actPair MwTab epsW tpwN 16).2
@[expose] def l17 : List Native.Gen := (actPair MwTab epsW tpwN 17).1
@[expose] def r17 : List Native.Gen := (actPair MwTab epsW tpwN 17).2
@[expose] def l18 : List Native.Gen := (actPair MwTab epsW tpwN 18).1
@[expose] def r18 : List Native.Gen := (actPair MwTab epsW tpwN 18).2
@[expose] def l19 : List Native.Gen := (actPair MwTab epsW tpwN 19).1
@[expose] def r19 : List Native.Gen := (actPair MwTab epsW tpwN 19).2
@[expose] def l20 : List Native.Gen := (actPair MwTab epsW tpwN 20).1
@[expose] def r20 : List Native.Gen := (actPair MwTab epsW tpwN 20).2
@[expose] def l21 : List Native.Gen := (actPair MwTab epsW tpwN 21).1
@[expose] def r21 : List Native.Gen := (actPair MwTab epsW tpwN 21).2
@[expose] def l22 : List Native.Gen := (actPair MwTab epsW tpwN 22).1
@[expose] def r22 : List Native.Gen := (actPair MwTab epsW tpwN 22).2
@[expose] def l23 : List Native.Gen := (actPair MwTab epsW tpwN 23).1
@[expose] def r23 : List Native.Gen := (actPair MwTab epsW tpwN 23).2

@[expose] noncomputable def pp : List (List Native.Gen × List Native.Gen) :=
  let l := [(l0, r0), (l1, r1), (l2, r2), (l3, r3), (l4, r4), (l5, r5), (l6, r6), (l7, r7), (l8, r8), (l9, r9), (l10, r10), (l11, r11), (l12, r12), (l13, r13), (l14, r14), (l15, r15), (l16, r16), (l17, r17), (l18, r18), (l19, r19), (l20, r20), (l21, r21), (l22, r22), (l23, r23)]
  l ++ l ++ l

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.IdQw
