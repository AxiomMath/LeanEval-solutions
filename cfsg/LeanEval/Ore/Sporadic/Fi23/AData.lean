module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.AData0
public import LeanEval.Ore.Sporadic.Fi23.AData1
public import LeanEval.Ore.Sporadic.Fi23.AData2
public import LeanEval.Ore.Sporadic.Fi23.AData3
public import LeanEval.Ore.Sporadic.Fi23.AData4
public import LeanEval.Ore.Sporadic.Fi23.AData5
public import LeanEval.Ore.Sporadic.Fi23.AData6
public import LeanEval.Ore.Sporadic.Fi23.AData7
public import LeanEval.Ore.Sporadic.Fi23.AData8
public import LeanEval.Ore.Sporadic.Fi23.AData9
public import LeanEval.Ore.Sporadic.Fi23.AData10

/-!
# Fi23 assembly: the data `A` and the matching `σ` of the 97 classes with the ATLAS centraliser list

`A k i`: exact orbit list of the centraliser of class `k` at level `i` (GAP, `data/levels`);
`sigma k`: the ATLAS class index (identity = 0) of class `k`; its `Nprod` equals the ATLAS centraliser order.
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

@[expose] def AL : List (List (List ℕ)) := ALc0 ++ ALc1 ++ ALc2 ++ ALc3 ++ ALc4 ++ ALc5 ++ ALc6 ++ ALc7 ++ ALc8 ++ ALc9 ++ ALc10

@[expose] def A (k : Fin 97) (i : ℕ) : List ℕ := ((AL.getD k []).getD i [])

@[expose] def sigmaT : List ℕ := [93, 69, 44, 33, 16, 8, 5, 2, 55, 27, 11, 7, 3, 58, 28, 1, 96, 75, 13, 4, 94, 56, 97, 88, 73, 60, 41, 38, 15, 12, 79, 40, 92, 68, 45, 32, 20, 9, 64, 86, 91, 62, 31, 77, 90, 61, 39, 19, 6, 59, 66, 14, 87, 84, 70, 34, 81, 43, 29, 21, 89, 37, 76, 54, 23, 10, 72, 36, 22, 74, 82, 46, 18, 50, 67, 51, 53, 52, 24, 48, 49, 65, 26, 42, 25, 17, 57, 63, 78, 80, 85, 95, 30, 35, 71, 83, 47]

@[expose] def sigma (k : Fin 97) : Fin 98 := Fin.ofNat 98 (sigmaT.getD k 0)

end CFSG.LeanEval.Ore.Fi23S.Asm
