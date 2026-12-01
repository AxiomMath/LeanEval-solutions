module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_2c
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_2d
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_4d
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_4e
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_4f
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_6c
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_6d
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_6e
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_8c
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_8d
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_10c
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_10d
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_12b
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_14a
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_20b
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_20c
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_20d
public import LeanEval.Ore.Sporadic.B.P5A.HS2CK_30a

/-!
# The table of the 18 outer representatives of `HS:2` (packed permutations of 100 points)
-/

public section

namespace CFSG.LeanEval.Ore.P5A

/-- names (ATLAS): 2c 2d 4d 4e 4f 6c 6d 6e 8c 8d 10c 10d 12b 14a 20b 20c 20d 30a -/
@[expose] def Xtab : List ℕ := [o2c_X, o2d_X, o4d_X, o4e_X, o4f_X, o6c_X, o6d_X, o6e_X, o8c_X, o8d_X, o10c_X, o10d_X, o12b_X, o14a_X, o20b_X, o20c_X, o20d_X, o30a_X]

@[expose] def ordTab : List ℕ := [2, 2, 4, 4, 4, 6, 6, 6, 8, 8, 10, 10, 12, 14, 20, 20, 20, 30]

@[expose] def centTab : List ℕ := [40320, 1920, 320, 96, 40, 360, 36, 24, 32, 32, 30, 5, 12, 7, 10, 10, 10, 15]

@[expose] def primeTab : List (List ℕ) := [[2], [2], [2], [2], [2], [2, 3], [2, 3], [2, 3], [2], [2], [2, 5], [2, 5], [2, 3], [2, 7], [2, 5], [2, 5], [2, 5], [2, 3, 5]]

end CFSG.LeanEval.Ore.P5A
