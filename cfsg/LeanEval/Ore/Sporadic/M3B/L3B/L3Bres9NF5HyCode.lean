module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyData
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyDataO
public import LeanEval.Ore.Sporadic.M3B.Normal3.Gens
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Words

/-!
# `pair_cover_data`, leaf H: code-level definitions

Words, packed codes and the breadth-first trees used by the kernel certificates of
`L3Bres9NF5Hy` (orbit of `v0`, stabilizer `S`, Sylow `3`-subgroup `P3`).
-/

@[expose] public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wc mm cMat cId)

/-- inverse word -/
def invW (w : List Int) : List Int := (w.map Neg.neg).reverse

/-- unpack `k` letters from base-`8` digits (`1..3` ↦ `l`, `4..6` ↦ `3 - d`) -/
def unpack : ℕ → ℕ → List Int
  | _, 0 => []
  | n, k + 1 => (if n % 8 ≤ 3 then ((n % 8 : ℕ) : Int) else -(((n % 8 - 3 : ℕ)) : Int)) ::
      unpack (n / 8) k

/-- the words of `h0, h1, h2` -/
def hWd (j : ℕ) : List Int := [unpack hP0 hL0, unpack hP1 hL1, unpack hP2 hL2].getD j []

/-- packed code of `Hg w` -/
def Hc (w : List ℕ) : ℕ := w.foldl (fun c l => mm c (cHL.getD l 0)) cId

/-- the codes of the `1296` elements of `S` (breadth-first tree) -/
def sList : List ℕ := (List.range 1296).foldl (fun acc n =>
  if n = 0 then [cId] else
    acc ++ [mm (acc.getD (sPar.getD n 0) 0) (Hc (stW.getD (sLab.getD n 0) []))]) []

/-- the codes of the generators of `P3` -/
def csL : List ℕ := sgW.map Hc

/-- the spanning tree of `P3`: the codes of its `81` elements -/
def tList : List ℕ := (List.range 81).foldl (fun acc n =>
  if n = 0 then [cId] else acc ++ [mm (acc.getD (tPar.getD n 0) 0) (csL.getD (tLab.getD n 0) 0)]) []

end CFSG.LeanEval.Ore.M
