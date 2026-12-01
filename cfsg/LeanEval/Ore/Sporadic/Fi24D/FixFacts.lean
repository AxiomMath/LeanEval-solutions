module

public import LeanEval.Ore.Sporadic.Fi24D.Words
public import LeanEval.Ore.Sporadic.Fi24.FixReps0
public import LeanEval.Ore.Sporadic.Fi24.FixReps1
public import LeanEval.Ore.Sporadic.Fi24.FixReps2
public import LeanEval.Ore.Sporadic.Fi24.FixReps3
public import LeanEval.Ore.Sporadic.Fi24.FixReps4
public import LeanEval.Ore.Sporadic.Fi24.FixReps5
public import LeanEval.Ore.Sporadic.Fi24.FixReps6
public import LeanEval.Ore.Sporadic.Fi24.FixReps7
public import LeanEval.Ore.Sporadic.Fi24.FixRepsK0
public import LeanEval.Ore.Sporadic.Fi24.FixRepsK1
public import LeanEval.Ore.Sporadic.Fi24.FixRepsK2
public import LeanEval.Ore.Sporadic.Fi24.FixRepsK3
public import LeanEval.Ore.Sporadic.Fi24.FixRepsK4
public import LeanEval.Ore.Sporadic.Fi24D.FixTwins
public import LeanEval.Ore.Sporadic.Fi24.FixCount
/-!
# Fixed-point counts of the Fi24' representatives (from the kernel-checked `Fi24Fix.fix_*`)
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

/-- The class representative word number 0 fixes exactly 306936 of the 306936 points. -/
theorem fixc_0 : Nat.card {x : Fin 306936 // wordElt [] • x = x} = 306936 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_1a

/-- The class representative word number 1 fixes exactly 3512 of the 306936 points. -/
theorem fixc_1 : Nat.card {x : Fin 306936 // wordElt [16, 17, 15, 19, 15, 12, 16, 17, 15, 19, 15, 12, 16, 17, 15, 19, 15, 12] • x = x} = 3512 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_2a

/-- The class representative word number 2 fixes exactly 504 of the 306936 points. -/
theorem fixc_2 : Nat.card {x : Fin 306936 // wordElt [12, 20, 21, 21, 23, 20] • x = x} = 504 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_2b

/-- The class representative word number 3 fixes exactly 3240 of the 306936 points. -/
theorem fixc_3 : Nat.card {x : Fin 306936 // wordElt [25, 24, 22, 25, 23] • x = x} = 3240 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_3a

/-- The class representative word number 4 fixes exactly 1485 of the 306936 points. -/
theorem fixc_4 : Nat.card {x : Fin 306936 // wordElt [25, 21, 22, 22, 15] • x = x} = 1485 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_3b

/-- The class representative word number 5 fixes exactly 378 of the 306936 points. -/
theorem fixc_5 : Nat.card {x : Fin 306936 // wordElt [11, 22, 4, 4, 23, 10] • x = x} = 378 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_3c

/-- The class representative word number 6 fixes exactly 162 of the 306936 points. -/
theorem fixc_6 : Nat.card {x : Fin 306936 // wordElt [24, 17, 22, 4, 5] • x = x} = 162 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_3d

/-- The class representative word number 7 fixes exactly 0 of the 306936 points. -/
theorem fixc_7 : Nat.card {x : Fin 306936 // wordElt [22, 2, 19, 18, 23, 1, 8, 9, 0] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_3e

/-- The class representative word number 8 fixes exactly 120 of the 306936 points. -/
theorem fixc_8 : Nat.card {x : Fin 306936 // wordElt [18, 8, 11, 5, 13, 18, 8, 11, 5, 13] • x = x} = 120 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_4a

/-- The class representative word number 9 fixes exactly 64 of the 306936 points. -/
theorem fixc_9 : Nat.card {x : Fin 306936 // wordElt [20, 14, 11, 24, 23, 20, 14, 11, 24, 23, 20, 14, 11, 24, 23] • x = x} = 64 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_4b

/-- The class representative word number 10 fixes exactly 8 of the 306936 points. -/
theorem fixc_10 : Nat.card {x : Fin 306936 // wordElt [9, 24, 8, 18, 7, 9, 23, 9, 24, 8, 18, 7, 9, 23] • x = x} = 8 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_4c

/-- The class representative word number 11 fixes exactly 36 of the 306936 points. -/
theorem fixc_11 : Nat.card {x : Fin 306936 // wordElt [21, 17, 14, 9, 17, 8, 14] • x = x} = 36 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_5a

/-- The class representative word number 12 fixes exactly 128 of the 306936 points. -/
theorem fixc_12 : Nat.card {x : Fin 306936 // wordElt [20, 14, 11, 24, 23, 20, 14, 11, 24, 23] • x = x} = 128 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6a

/-- The class representative word number 13 fixes exactly 126 of the 306936 points. -/
theorem fixc_13 : Nat.card {x : Fin 306936 // wordElt [13, 6, 7, 12, 17, 14] • x = x} = 126 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6b

/-- The class representative word number 14 fixes exactly 29 of the 306936 points. -/
theorem fixc_14 : Nat.card {x : Fin 306936 // wordElt [10, 17, 22, 6, 12, 8, 9, 10, 17, 22, 6, 12, 8, 9] • x = x} = 29 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6c

/-- The class representative word number 15 fixes exactly 72 of the 306936 points. -/
theorem fixc_15 : Nat.card {x : Fin 306936 // wordElt [19, 24, 8, 12, 25] • x = x} = 72 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6d

/-- The class representative word number 16 fixes exactly 45 of the 306936 points. -/
theorem fixc_16 : Nat.card {x : Fin 306936 // wordElt [10, 23, 22, 11, 12, 23] • x = x} = 45 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6e

/-- The class representative word number 17 fixes exactly 38 of the 306936 points. -/
theorem fixc_17 : Nat.card {x : Fin 306936 // wordElt [16, 17, 15, 19, 15, 12] • x = x} = 38 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6f

/-- The class representative word number 18 fixes exactly 2 of the 306936 points. -/
theorem fixc_18 : Nat.card {x : Fin 306936 // wordElt [20, 9, 19, 14, 4, 21, 17, 4, 16, 6, 15] • x = x} = 2 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6g

/-- The class representative word number 19 fixes exactly 18 of the 306936 points. -/
theorem fixc_19 : Nat.card {x : Fin 306936 // wordElt [17, 8, 9, 23, 15, 19] • x = x} = 18 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6h

/-- The class representative word number 20 fixes exactly 18 of the 306936 points. -/
theorem fixc_20 : Nat.card {x : Fin 306936 // wordElt [6, 14, 7, 25, 24, 6] • x = x} = 18 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6i

/-- The class representative word number 21 fixes exactly 18 of the 306936 points. -/
theorem fixc_21 : Nat.card {x : Fin 306936 // wordElt [14, 23, 18, 7, 12] • x = x} = 18 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_6j

/-- The class representative word number 22 fixes exactly 0 of the 306936 points. -/
theorem fixc_22 : Nat.card {x : Fin 306936 // wordElt [20, 25, 5, 24, 13, 23, 6, 11, 0] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_6k

/-- The class representative word number 23 fixes exactly 21 of the 306936 points. -/
theorem fixc_23 : Nat.card {x : Fin 306936 // wordElt [15, 10, 14, 9, 11] • x = x} = 21 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_7a

/-- The class representative word number 24 fixes exactly 0 of the 306936 points. -/
theorem fixc_24 : Nat.card {x : Fin 306936 // wordElt [16, 3, 24, 5, 16, 12, 11, 15] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_7b

/-- The class representative word number 25 fixes exactly 12 of the 306936 points. -/
theorem fixc_25 : Nat.card {x : Fin 306936 // wordElt [18, 8, 11, 5, 13] • x = x} = 12 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_8a

/-- The class representative word number 26 fixes exactly 4 of the 306936 points. -/
theorem fixc_26 : Nat.card {x : Fin 306936 // wordElt [9, 24, 8, 18, 7, 9, 23] • x = x} = 4 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_8b

/-- The class representative word number 27 fixes exactly 0 of the 306936 points. -/
theorem fixc_27 : Nat.card {x : Fin 306936 // wordElt [12, 15, 20, 19, 0, 15, 20, 18, 6] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_8c

/-- The class representative word number 28 fixes exactly 27 of the 306936 points. -/
theorem fixc_28 : Nat.card {x : Fin 306936 // wordElt [16, 25, 20, 23, 14] • x = x} = 27 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_9a

/-- The class representative word number 29 fixes exactly 45 of the 306936 points. -/
theorem fixc_29 : Nat.card {x : Fin 306936 // wordElt [20, 19, 19, 15, 21] • x = x} = 45 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_9b

/-- The class representative word number 30 fixes exactly 36 of the 306936 points. -/
theorem fixc_30 : Nat.card {x : Fin 306936 // wordElt [8, 10, 12, 10, 24] • x = x} = 36 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_9c

/-- The class representative word number 31 fixes exactly 0 of the 306936 points. -/
theorem fixc_31 : Nat.card {x : Fin 306936 // wordElt [4, 14, 8, 15, 5, 14, 16, 1, 4, 14, 8, 15, 5, 14, 16, 1, 4, 14, 8, 15, 5, 14, 16, 1] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_9d

/-- The class representative word number 32 fixes exactly 9 of the 306936 points. -/
theorem fixc_32 : Nat.card {x : Fin 306936 // wordElt [16, 20, 9, 9, 11, 18] • x = x} = 9 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_9e

/-- The class representative word number 33 fixes exactly 6 of the 306936 points. -/
theorem fixc_33 : Nat.card {x : Fin 306936 // wordElt [17, 4, 20, 11, 18, 19] • x = x} = 6 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_9f

/-- The class representative word number 34 fixes exactly 12 of the 306936 points. -/
theorem fixc_34 : Nat.card {x : Fin 306936 // wordElt [19, 11, 16, 17, 25] • x = x} = 12 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_10a

/-- The class representative word number 35 fixes exactly 4 of the 306936 points. -/
theorem fixc_35 : Nat.card {x : Fin 306936 // wordElt [6, 17, 7, 5, 10] • x = x} = 4 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_10b

/-- The class representative word number 36 fixes exactly 3 of the 306936 points. -/
theorem fixc_36 : Nat.card {x : Fin 306936 // wordElt [5, 4, 12, 5, 12] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_11a

/-- The class representative word number 37 fixes exactly 36 of the 306936 points. -/
theorem fixc_37 : Nat.card {x : Fin 306936 // wordElt [23, 15, 17, 16, 20] • x = x} = 36 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12a

/-- The class representative word number 38 fixes exactly 21 of the 306936 points. -/
theorem fixc_38 : Nat.card {x : Fin 306936 // wordElt [13, 22, 19, 14, 23, 23] • x = x} = 21 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12b

/-- The class representative word number 39 fixes exactly 12 of the 306936 points. -/
theorem fixc_39 : Nat.card {x : Fin 306936 // wordElt [7, 5, 5, 6, 24] • x = x} = 12 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12c

/-- The class representative word number 40 fixes exactly 16 of the 306936 points. -/
theorem fixc_40 : Nat.card {x : Fin 306936 // wordElt [20, 14, 11, 24, 23] • x = x} = 16 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12d

/-- The class representative word number 41 fixes exactly 6 of the 306936 points. -/
theorem fixc_41 : Nat.card {x : Fin 306936 // wordElt [12, 10, 16, 5, 25, 17, 17] • x = x} = 6 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12e

/-- The class representative word number 42 fixes exactly 18 of the 306936 points. -/
theorem fixc_42 : Nat.card {x : Fin 306936 // wordElt [16, 21, 15, 25, 21] • x = x} = 18 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12f

/-- The class representative word number 43 fixes exactly 1 of the 306936 points. -/
theorem fixc_43 : Nat.card {x : Fin 306936 // wordElt [10, 17, 22, 6, 12, 8, 9] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12g

/-- The class representative word number 44 fixes exactly 5 of the 306936 points. -/
theorem fixc_44 : Nat.card {x : Fin 306936 // wordElt [22, 7, 13, 23, 20] • x = x} = 5 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12h

/-- The class representative word number 45 fixes exactly 0 of the 306936 points. -/
theorem fixc_45 : Nat.card {x : Fin 306936 // wordElt [21, 3, 12, 17, 11, 21, 17, 15] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_12i

/-- The class representative word number 46 fixes exactly 0 of the 306936 points. -/
theorem fixc_46 : Nat.card {x : Fin 306936 // wordElt [18, 21, 25, 11, 16, 17, 6, 13, 2, 18, 8, 18] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24D.fixD_12j

/-- The class representative word number 47 fixes exactly 2 of the 306936 points. -/
theorem fixc_47 : Nat.card {x : Fin 306936 // wordElt [22, 7, 13, 9, 15] • x = x} = 2 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12k

/-- The class representative word number 48 fixes exactly 4 of the 306936 points. -/
theorem fixc_48 : Nat.card {x : Fin 306936 // wordElt [18, 19, 9, 11, 22] • x = x} = 4 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12l

/-- The class representative word number 49 fixes exactly 2 of the 306936 points. -/
theorem fixc_49 : Nat.card {x : Fin 306936 // wordElt [20, 19, 20, 15, 7] • x = x} = 2 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_12m

/-- The class representative word number 50 fixes exactly 6 of the 306936 points. -/
theorem fixc_50 : Nat.card {x : Fin 306936 // wordElt [22, 8, 25, 10, 19] • x = x} = 6 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_13a

/-- The class representative word number 51 fixes exactly 5 of the 306936 points. -/
theorem fixc_51 : Nat.card {x : Fin 306936 // wordElt [17, 22, 19, 20, 6] • x = x} = 5 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_14a

/-- The class representative word number 52 fixes exactly 0 of the 306936 points. -/
theorem fixc_52 : Nat.card {x : Fin 306936 // wordElt [0, 17, 17, 19, 25, 19, 10, 14] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_14b

/-- The class representative word number 53 fixes exactly 15 of the 306936 points. -/
theorem fixc_53 : Nat.card {x : Fin 306936 // wordElt [12, 5, 20, 19, 24] • x = x} = 15 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_15a

/-- The class representative word number 54 fixes exactly 0 of the 306936 points. -/
theorem fixc_54 : Nat.card {x : Fin 306936 // wordElt [8, 13, 3, 22, 3, 6, 22, 12, 6] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_15b

/-- The class representative word number 55 fixes exactly 3 of the 306936 points. -/
theorem fixc_55 : Nat.card {x : Fin 306936 // wordElt [8, 24, 18, 20, 21] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_15c

/-- The class representative word number 56 fixes exactly 2 of the 306936 points. -/
theorem fixc_56 : Nat.card {x : Fin 306936 // wordElt [9, 14, 4, 18, 21] • x = x} = 2 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_16a

/-- The class representative word number 57 fixes exactly 1 of the 306936 points. -/
theorem fixc_57 : Nat.card {x : Fin 306936 // wordElt [24, 21, 4, 16, 25] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_17a

/-- The class representative word number 58 fixes exactly 12 of the 306936 points. -/
theorem fixc_58 : Nat.card {x : Fin 306936 // wordElt [21, 23, 20, 8, 17] • x = x} = 12 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_18a

/-- The class representative word number 59 fixes exactly 8 of the 306936 points. -/
theorem fixc_59 : Nat.card {x : Fin 306936 // wordElt [24, 8, 10, 15, 19] • x = x} = 8 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_18b

/-- The class representative word number 60 fixes exactly 3 of the 306936 points. -/
theorem fixc_60 : Nat.card {x : Fin 306936 // wordElt [14, 25, 7, 20, 9] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_18c

/-- The class representative word number 61 fixes exactly 5 of the 306936 points. -/
theorem fixc_61 : Nat.card {x : Fin 306936 // wordElt [22, 8, 22, 20, 7] • x = x} = 5 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_18d

/-- The class representative word number 62 fixes exactly 3 of the 306936 points. -/
theorem fixc_62 : Nat.card {x : Fin 306936 // wordElt [15, 9, 11, 11, 19] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_18e

/-- The class representative word number 63 fixes exactly 2 of the 306936 points. -/
theorem fixc_63 : Nat.card {x : Fin 306936 // wordElt [12, 16, 5, 6, 21] • x = x} = 2 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_18f

/-- The class representative word number 64 fixes exactly 0 of the 306936 points. -/
theorem fixc_64 : Nat.card {x : Fin 306936 // wordElt [24, 14, 15, 20, 12, 25, 6, 3] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_18g

/-- The class representative word number 65 fixes exactly 0 of the 306936 points. -/
theorem fixc_65 : Nat.card {x : Fin 306936 // wordElt [24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_18h

/-- The class representative word number 66 fixes exactly 4 of the 306936 points. -/
theorem fixc_66 : Nat.card {x : Fin 306936 // wordElt [6, 19, 5, 20, 16] • x = x} = 4 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_20a

/-- The class representative word number 67 fixes exactly 0 of the 306936 points. -/
theorem fixc_67 : Nat.card {x : Fin 306936 // wordElt [2, 23, 2, 0, 20, 0, 9, 24] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_20b

/-- The class representative word number 68 fixes exactly 6 of the 306936 points. -/
theorem fixc_68 : Nat.card {x : Fin 306936 // wordElt [9, 14, 11, 14, 12] • x = x} = 6 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_21a

/-- The class representative word number 69 fixes exactly 0 of the 306936 points. -/
theorem fixc_69 : Nat.card {x : Fin 306936 // wordElt [15, 0, 12, 13, 19, 24, 24, 0] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_21b

/-- The class representative word number 70 fixes exactly 0 of the 306936 points. -/
theorem fixc_70 : Nat.card {x : Fin 306936 // wordElt [6, 16, 6, 7, 10, 8, 2, 2] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_21c

/-- The class representative word number 71 fixes exactly 0 of the 306936 points. -/
theorem fixc_71 : Nat.card {x : Fin 306936 // wordElt [6, 16, 6, 7, 10, 8, 2, 2, 6, 16, 6, 7, 10, 8, 2, 2] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_21d

/-- The class representative word number 72 fixes exactly 3 of the 306936 points. -/
theorem fixc_72 : Nat.card {x : Fin 306936 // wordElt [21, 4, 10, 10, 14] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_22a

/-- The class representative word number 73 fixes exactly 1 of the 306936 points. -/
theorem fixc_73 : Nat.card {x : Fin 306936 // wordElt [12, 8, 19, 7, 16] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_23a

/-- The class representative word number 74 fixes exactly 1 of the 306936 points. -/
theorem fixc_74 : Nat.card {x : Fin 306936 // wordElt [22, 7, 0, 5, 7] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24D.fixD_23b

/-- The class representative word number 75 fixes exactly 6 of the 306936 points. -/
theorem fixc_75 : Nat.card {x : Fin 306936 // wordElt [22, 10, 22, 18, 9] • x = x} = 6 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_24a

/-- The class representative word number 76 fixes exactly 6 of the 306936 points. -/
theorem fixc_76 : Nat.card {x : Fin 306936 // wordElt [7, 14, 15, 8, 7] • x = x} = 6 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_24b

/-- The class representative word number 77 fixes exactly 0 of the 306936 points. -/
theorem fixc_77 : Nat.card {x : Fin 306936 // wordElt [19, 0, 25, 7, 20, 5, 17, 18] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_24c

/-- The class representative word number 78 fixes exactly 0 of the 306936 points. -/
theorem fixc_78 : Nat.card {x : Fin 306936 // wordElt [1, 9, 24, 21] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24D.fixD_24d

/-- The class representative word number 79 fixes exactly 1 of the 306936 points. -/
theorem fixc_79 : Nat.card {x : Fin 306936 // wordElt [23, 20, 7, 9, 11] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_24e

/-- The class representative word number 80 fixes exactly 0 of the 306936 points. -/
theorem fixc_80 : Nat.card {x : Fin 306936 // wordElt [7, 8, 3, 25, 19, 5, 11, 9] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_24f

/-- The class representative word number 81 fixes exactly 0 of the 306936 points. -/
theorem fixc_81 : Nat.card {x : Fin 306936 // wordElt [7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_24g

/-- The class representative word number 82 fixes exactly 2 of the 306936 points. -/
theorem fixc_82 : Nat.card {x : Fin 306936 // wordElt [9, 5, 5, 23, 4] • x = x} = 2 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_26a

/-- The class representative word number 83 fixes exactly 3 of the 306936 points. -/
theorem fixc_83 : Nat.card {x : Fin 306936 // wordElt [15, 6, 23, 11, 25] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_27a

/-- The class representative word number 84 fixes exactly 0 of the 306936 points. -/
theorem fixc_84 : Nat.card {x : Fin 306936 // wordElt [4, 14, 8, 15, 5, 14, 16, 1] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_27b

/-- The class representative word number 85 fixes exactly 0 of the 306936 points. -/
theorem fixc_85 : Nat.card {x : Fin 306936 // wordElt [8, 13, 16, 1, 15, 0, 14] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24D.fixD_27c

/-- The class representative word number 86 fixes exactly 1 of the 306936 points. -/
theorem fixc_86 : Nat.card {x : Fin 306936 // wordElt [16, 7, 25, 18, 13] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_28a

/-- The class representative word number 87 fixes exactly 0 of the 306936 points. -/
theorem fixc_87 : Nat.card {x : Fin 306936 // wordElt [19, 22, 7, 21, 0, 19, 12, 10] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_29a

/-- The class representative word number 88 fixes exactly 0 of the 306936 points. -/
theorem fixc_88 : Nat.card {x : Fin 306936 // wordElt [19, 22, 7, 21, 0, 19, 12, 10, 19, 22, 7, 21, 0, 19, 12, 10] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_29b

/-- The class representative word number 89 fixes exactly 3 of the 306936 points. -/
theorem fixc_89 : Nat.card {x : Fin 306936 // wordElt [22, 20, 13, 4, 16] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_30a

/-- The class representative word number 90 fixes exactly 1 of the 306936 points. -/
theorem fixc_90 : Nat.card {x : Fin 306936 // wordElt [16, 14, 7, 18, 22] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_30b

/-- The class representative word number 91 fixes exactly 0 of the 306936 points. -/
theorem fixc_91 : Nat.card {x : Fin 306936 // wordElt [18, 15, 16, 12, 18, 1, 15, 7] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_33a

/-- The class representative word number 92 fixes exactly 0 of the 306936 points. -/
theorem fixc_92 : Nat.card {x : Fin 306936 // wordElt [18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_33b

/-- The class representative word number 93 fixes exactly 1 of the 306936 points. -/
theorem fixc_93 : Nat.card {x : Fin 306936 // wordElt [7, 22, 8, 20, 20] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_35a

/-- The class representative word number 94 fixes exactly 0 of the 306936 points. -/
theorem fixc_94 : Nat.card {x : Fin 306936 // wordElt [17, 3, 15, 8, 9, 16, 24, 15, 8] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_36a

/-- The class representative word number 95 fixes exactly 0 of the 306936 points. -/
theorem fixc_95 : Nat.card {x : Fin 306936 // wordElt [2, 18, 17, 22, 12, 18, 8, 24, 0] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24D.fixD_36b

/-- The class representative word number 96 fixes exactly 3 of the 306936 points. -/
theorem fixc_96 : Nat.card {x : Fin 306936 // wordElt [10, 16, 25, 20, 8] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_36c

/-- The class representative word number 97 fixes exactly 1 of the 306936 points. -/
theorem fixc_97 : Nat.card {x : Fin 306936 // wordElt [12, 19, 5, 20, 13] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_36d

/-- The class representative word number 98 fixes exactly 3 of the 306936 points. -/
theorem fixc_98 : Nat.card {x : Fin 306936 // wordElt [15, 21, 17, 21, 10] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_39a

/-- The class representative word number 99 fixes exactly 3 of the 306936 points. -/
theorem fixc_99 : Nat.card {x : Fin 306936 // wordElt [15, 11, 22, 10, 20] • x = x} = 3 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24D.fixD_39b

/-- The class representative word number 100 fixes exactly 0 of the 306936 points. -/
theorem fixc_100 : Nat.card {x : Fin 306936 // wordElt [0, 12, 25, 23, 16, 25, 4, 16] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_39c

/-- The class representative word number 101 fixes exactly 0 of the 306936 points. -/
theorem fixc_101 : Nat.card {x : Fin 306936 // wordElt [0, 12, 25, 23, 16, 25, 4, 16, 0, 12, 25, 23, 16, 25, 4, 16] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_39d

/-- The class representative word number 102 fixes exactly 2 of the 306936 points. -/
theorem fixc_102 : Nat.card {x : Fin 306936 // wordElt [22, 4, 21, 13, 25] • x = x} = 2 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_42a

/-- The class representative word number 103 fixes exactly 0 of the 306936 points. -/
theorem fixc_103 : Nat.card {x : Fin 306936 // wordElt [5, 2, 25, 17, 25, 8, 1, 21] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_42b

/-- The class representative word number 104 fixes exactly 0 of the 306936 points. -/
theorem fixc_104 : Nat.card {x : Fin 306936 // wordElt [5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_42c

/-- The class representative word number 105 fixes exactly 0 of the 306936 points. -/
theorem fixc_105 : Nat.card {x : Fin 306936 // wordElt [24, 14, 9, 0, 13, 17, 20, 3] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_45a

/-- The class representative word number 106 fixes exactly 0 of the 306936 points. -/
theorem fixc_106 : Nat.card {x : Fin 306936 // wordElt [24, 14, 9, 0, 13, 17, 20, 3, 24, 14, 9, 0, 13, 17, 20, 3] • x = x} = 0 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fix_45b

/-- The class representative word number 107 fixes exactly 1 of the 306936 points. -/
theorem fixc_107 : Nat.card {x : Fin 306936 // wordElt [7, 25, 14, 23, 23] • x = x} = 1 :=
  CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by decide) CFSG.LeanEval.Ore.Fi24Fix.fixK_60a

/-- The class representative `rep i` fixes exactly `fixT i` of the 306936 points. -/
theorem fixc (i : Fin 108) : Nat.card {x : Fin 306936 // rep i • x = x} = fixT i := by
  fin_cases i
  · exact fixc_0
  · exact fixc_1
  · exact fixc_2
  · exact fixc_3
  · exact fixc_4
  · exact fixc_5
  · exact fixc_6
  · exact fixc_7
  · exact fixc_8
  · exact fixc_9
  · exact fixc_10
  · exact fixc_11
  · exact fixc_12
  · exact fixc_13
  · exact fixc_14
  · exact fixc_15
  · exact fixc_16
  · exact fixc_17
  · exact fixc_18
  · exact fixc_19
  · exact fixc_20
  · exact fixc_21
  · exact fixc_22
  · exact fixc_23
  · exact fixc_24
  · exact fixc_25
  · exact fixc_26
  · exact fixc_27
  · exact fixc_28
  · exact fixc_29
  · exact fixc_30
  · exact fixc_31
  · exact fixc_32
  · exact fixc_33
  · exact fixc_34
  · exact fixc_35
  · exact fixc_36
  · exact fixc_37
  · exact fixc_38
  · exact fixc_39
  · exact fixc_40
  · exact fixc_41
  · exact fixc_42
  · exact fixc_43
  · exact fixc_44
  · exact fixc_45
  · exact fixc_46
  · exact fixc_47
  · exact fixc_48
  · exact fixc_49
  · exact fixc_50
  · exact fixc_51
  · exact fixc_52
  · exact fixc_53
  · exact fixc_54
  · exact fixc_55
  · exact fixc_56
  · exact fixc_57
  · exact fixc_58
  · exact fixc_59
  · exact fixc_60
  · exact fixc_61
  · exact fixc_62
  · exact fixc_63
  · exact fixc_64
  · exact fixc_65
  · exact fixc_66
  · exact fixc_67
  · exact fixc_68
  · exact fixc_69
  · exact fixc_70
  · exact fixc_71
  · exact fixc_72
  · exact fixc_73
  · exact fixc_74
  · exact fixc_75
  · exact fixc_76
  · exact fixc_77
  · exact fixc_78
  · exact fixc_79
  · exact fixc_80
  · exact fixc_81
  · exact fixc_82
  · exact fixc_83
  · exact fixc_84
  · exact fixc_85
  · exact fixc_86
  · exact fixc_87
  · exact fixc_88
  · exact fixc_89
  · exact fixc_90
  · exact fixc_91
  · exact fixc_92
  · exact fixc_93
  · exact fixc_94
  · exact fixc_95
  · exact fixc_96
  · exact fixc_97
  · exact fixc_98
  · exact fixc_99
  · exact fixc_100
  · exact fixc_101
  · exact fixc_102
  · exact fixc_103
  · exact fixc_104
  · exact fixc_105
  · exact fixc_106
  · exact fixc_107
end CFSG.LeanEval.Ore.Fi24D
