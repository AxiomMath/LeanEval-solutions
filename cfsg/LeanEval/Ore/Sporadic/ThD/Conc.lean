module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.ThD.Bridge3
public import LeanEval.Ore.Sporadic.ThD.Bridge3A
public import LeanEval.Ore.Sporadic.ThD.Bridge19
public import LeanEval.Ore.Sporadic.ThD.C5Reps
public import LeanEval.Ore.Sporadic.ThD.Bridge6
public import LeanEval.Ore.Sporadic.ThD.Rep1020
public import LeanEval.Ore.Sporadic.ThD.Bridge21
public import LeanEval.Ore.Sporadic.ThM.Inst6b
public import LeanEval.Ore.Sporadic.ThM.Inst4b
public import LeanEval.Ore.Sporadic.ThM.Inst4a
public import LeanEval.Ore.Sporadic.ThM.Inst8b
public import LeanEval.Ore.Sporadic.ThM.Inst8a
public import LeanEval.Ore.Sporadic.ThM.Inst12a
public import LeanEval.Ore.Sporadic.ThM.Inst12b
public import LeanEval.Ore.Sporadic.ThM.Inst12c
public import LeanEval.Ore.Sporadic.ThM.Inst12d
public import LeanEval.Ore.Sporadic.ThD.Bridge1428
public import LeanEval.Ore.Sporadic.ThD.Rep9abc
public import LeanEval.Ore.Sporadic.ThD.Th36
public import LeanEval.Ore.Sporadic.ThM.Final24
public import LeanEval.Ore.Sporadic.ThD.Rep27

/-!
# Th, Ore: the table of CONCRETE representatives

`concEl i = some r` for the classes whose owner delivered an explicit element of `J` (an SLP word in the
generators `a`, `b`, transported by `thEquivJ`); the remaining classes are `none` and use `HasRep`.
Add a class here (with its `RepSpec` proof) as soon as its word is delivered.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CertificateChecks.KernelThCent
  CFSG.KC.Th CFSG.KC.ThCent CFSG.KC.Th.Spec CFSG.KC.Th.Spec.DceStr CFSG.KD CFSG.KD.ThCent TauCeti
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp

/-- explicit representatives (`1a 2a 3a 3b 3c 4b 6a 6b 6c 10a 19a 20a 21a 24abcd`) -/
@[expose] noncomputable def concEl : Fin 48 → Option ThG
  | 0 => some 1
  | 1 => some (thEquivJ.symm a)
  | 2 => some (thEquivJ.symm (slpJ a b CFSG.HardMathSupport.Dickson.Sec6.Up34Th.ThThreeNative.prog3 11))
  | 3 => some (thEquivJ.symm ThCent.zJ)
  | 4 => some (thEquivJ.symm (slpJ a b CFSG.HardMathSupport.Dickson.I271.TabThNative.progU 22))
  | 5 => some CFSG.LeanEval.Ore.ThM.r_4a
  | 6 => some CFSG.LeanEval.Ore.ThM.r_c4b
  | 8 => some CFSG.LeanEval.Ore.ThM.r_c6aK
  | 9 => some CFSG.LeanEval.Ore.ThM.r_c6b
  | 10 => some CFSG.LeanEval.Ore.ThM.r_c6c
  | 12 => some CFSG.LeanEval.Ore.ThM.r_c8a
  | 13 => some CFSG.LeanEval.Ore.ThM.r_c8b
  | 14 => some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9a)
  | 15 => some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9b)
  | 16 => some (thEquivJ.symm CFSG.LeanEval.Ore.Th3B.rep9c)
  | 18 => some CFSG.LeanEval.Ore.ThM.r_c12a
  | 19 => some CFSG.LeanEval.Ore.ThM.r_c12b
  | 20 => some CFSG.LeanEval.Ore.ThM.r_c12c
  | 21 => some CFSG.LeanEval.Ore.ThM.r_c12d
  | 17 => some (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.c5 *
      CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el5 268))
  | 28 => some (thEquivJ.symm (slpJ a b CFSG.LeanEval.Ore.Cyclic.Th19.prog19 30))
  | 29 => some (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.c5 *
      CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el5 227))
  | 30 => some (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 1))
  | 31 => some CFSG.LeanEval.Ore.ThM.r_r24a
  | 32 => some CFSG.LeanEval.Ore.ThM.r_r24b
  | 33 => some CFSG.LeanEval.Ore.ThM.r_r24c
  | 34 => some CFSG.LeanEval.Ore.ThM.r_r24d
  | 38 => some (thEquivJ.symm (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList.el7 645))
  | 24 => some (thEquivJ.symm r15J)
  | 25 => some (thEquivJ.symm s15J)
  | 39 => some (thEquivJ.symm r30J)
  | 40 => some (thEquivJ.symm s30J)
  | 26 => some ThM.r_c18a
  | 27 => some ThM.r_c18b
  | 43 => some ThM.r_c36a
  | 44 => some ThM.r_c36b
  | 45 => some ThM.r_c36b⁻¹
  | 35 => some (thEquivJ.symm Th3B.rep27a)
  | 36 => some (thEquivJ.symm Th3B.rep27b)
  | 37 => some (thEquivJ.symm Th3B.rep27b)⁻¹
  | _ => none

theorem concEl_spec (i : Fin 48) (r : ThG) (h : concEl i = some r) : RepSpec i r := by
  fin_cases i <;> first | (cases h; done) | skip
  · obtain rfl : (1 : ThG) = r := Option.some.inj h
    exact rep_1a_spec
  · obtain rfl := Option.some.inj h
    exact rep_2a_spec
  · obtain rfl := Option.some.inj h
    exact rep_3a_spec
  · obtain rfl := Option.some.inj h
    exact rep_3b_spec
  · obtain rfl := Option.some.inj h
    exact rep_3c_spec
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_4a
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c4b
  · obtain rfl := Option.some.inj h
    exact rep_6a_spec
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c6b
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c6c
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c8a
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c8b
  · obtain rfl := Option.some.inj h
    exact rep_9a_spec
  · obtain rfl := Option.some.inj h
    exact rep_9b_spec
  · obtain rfl := Option.some.inj h
    exact rep_9c_spec
  · obtain rfl := Option.some.inj h
    exact rep_10a_spec
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c12a
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c12b
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c12c
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_c12d
  · obtain rfl := Option.some.inj h
    exact repSpec_r15
  · obtain rfl := Option.some.inj h
    exact repSpec_s15
  · obtain rfl := Option.some.inj h
    exact rep_c18a_spec
  · obtain rfl := Option.some.inj h
    exact rep_c18b_spec
  · obtain rfl := Option.some.inj h
    exact rep_19a_spec
  · obtain rfl := Option.some.inj h
    exact rep_20a_spec
  · obtain rfl := Option.some.inj h
    exact rep_21a_spec
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_24a
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_24b
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_24c
  · obtain rfl := Option.some.inj h
    exact CFSG.LeanEval.Ore.ThM.repSpec_24d
  · obtain rfl := Option.some.inj h
    exact rep_27a_spec
  · obtain rfl := Option.some.inj h
    exact rep_27b_spec
  · obtain rfl := Option.some.inj h
    exact rep_27c_spec
  · obtain rfl := Option.some.inj h
    exact rep_28a_spec
  · obtain rfl := Option.some.inj h
    exact repSpec_r30
  · obtain rfl := Option.some.inj h
    exact repSpec_s30
  · obtain rfl := Option.some.inj h
    exact rep_c36a_spec
  · obtain rfl := Option.some.inj h
    exact rep_c36b_spec
  · obtain rfl := Option.some.inj h
    exact rep_c36c_spec

theorem rep_24a : HasRep 31 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_24a⟩

theorem rep_24b : HasRep 32 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_24b⟩

theorem rep_24c : HasRep 33 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_24c⟩

theorem rep_24d : HasRep 34 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_24d⟩

theorem rep_12a : HasRep 18 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c12a⟩

theorem rep_12b : HasRep 19 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c12b⟩

theorem rep_12c : HasRep 20 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c12c⟩

theorem rep_12d : HasRep 21 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c12d⟩

theorem rep_15a : HasRep 24 := ⟨_, repSpec_r15⟩

theorem rep_15b : HasRep 25 := ⟨_, repSpec_s15⟩

theorem rep_30a : HasRep 39 := ⟨_, repSpec_r30⟩

theorem rep_30b : HasRep 40 := ⟨_, repSpec_s30⟩

theorem rep_4a : HasRep 5 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_4a⟩

theorem rep_8a : HasRep 12 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c8a⟩

theorem rep_8b : HasRep 13 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c8b⟩

theorem rep_4b : HasRep 6 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c4b⟩

theorem rep_6b : HasRep 9 := ⟨_, CFSG.LeanEval.Ore.ThM.repSpec_c6b⟩

end CFSG.LeanEval.Ore.ThD
