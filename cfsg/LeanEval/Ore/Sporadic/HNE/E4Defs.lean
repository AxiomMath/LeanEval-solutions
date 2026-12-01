module

public import LeanEval.Ore.Sporadic.HNE.Conv
public import LeanEval.Ore.Sporadic.MatCert2

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.KS.SporSch.LyM CFSG.LeanEval.Ore.HNData

/-- the `i`-th packed vector of the table `VT` -/
@[expose] def Vh (VT i : ℕ) : ℕ := dg 1596 VT i

/-- every vector table entry is a packed vector with digits `< 5` -/
@[expose] def vecOK (VT : ℕ) : Bool :=
  (List.range 1920).all fun i => redA 4096 5 133 (Vh VT i) == Vh VT i

/-- all vectors act as the permutation `PT` of the indices -/
@[expose] def actOK (cols : List ℕ) (VT PT : ℕ) : Bool :=
  (List.range 1920).all fun i =>
    mvrC 4096 5 133 (Vh VT i) cols == Vh VT (dg 11 PT i)

/-- the table `KT` is strictly increasing and `VT` is a permutation of it (`RkT` ranks, `SkT`
inverse ranks) -/
@[expose] def distOK (VT KT RkT SkT : ℕ) : Bool :=
  (List.range 1919).all (fun k => dg 1596 KT k < dg 1596 KT (k + 1)) &&
  (List.range 1920).all (fun i => dg 1596 KT (dg 11 RkT i) == Vh VT i) &&
  (List.range 1920).all (fun i => dg 11 SkT (dg 11 RkT i) == i) &&
  (List.range 1920).all (fun i => dg 11 RkT i < 1920)

/-- the permutation table `PT` maps `[0,1920)` into itself -/
@[expose] def permOK (PT : ℕ) : Bool := (List.range 1920).all fun i => dg 11 PT i < 1920

/-- the columns pack the matrix `X` (engine format) -/
@[expose] def colsOK (X : ℕ) (cols : List ℕ) : Bool :=
  convMN 4096 133 1729 13 X == codeL (4096 ^ 133) cols && cols.length == 133 &&
    cols.all (fun y => y < 4096 ^ 133)

/-- the table `WT` holds the images `M' v_q` of the orbit vectors -/
@[expose] def wtOK (ClM : List ℕ) (VT WT : ℕ) : Bool :=
  (List.range 1920).all fun q => mvrC 4096 5 133 (Vh VT q) ClM == dg 1596 WT q

/-- dot product of two packed vectors (digits in base `D`), as a natural number -/
@[expose] def dotP (D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => a % D * (b % D) + dotP D n (a / D) (b / D)

/-- the label of two points, computable from the packed tables -/
@[expose] def labK (VT WT p q : ℕ) : ℕ := dotP 4096 133 (Vh VT p) (dg 1596 WT q) % 5

end CFSG.LeanEval.Ore.HNE
