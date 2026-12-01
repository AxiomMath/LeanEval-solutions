module

public import LeanEval.Ore.Sporadic.B.P7K.Data1
public import LeanEval.Ore.Sporadic.B.P7K.Data2
public import LeanEval.Ore.Sporadic.B.P7K.Data3
public import LeanEval.Ore.Sporadic.CertKitBig.Trees
public import LeanEval.Ore.Sporadic.CertKitBig.NonConj
public import LeanEval.Ore.Sporadic.CertKitBig.SplitW

/-!
# P7 (Baby Monster, 7A-centraliser quotient `K = 2.L3(4).2`): tables and checks

`K` acts regularly on `80640` points; letters `0..4` are the five generator permutations, `5..9`
their inverses (kernel tables, 17 bits per entry, 1024 entries per chunk).  The Schreier tree of
`0` (`PARt`, `LABt`) gives the transversals `τ_k` (`τ_k 0 = PTS k`); `CLSt`, `Ft`, `St`, `DEPt` is
a conjugation forest: `τ_{Ft k} = σ_{St k} τ_k σ_{St k}⁻¹`, whose roots are the class
representatives `REPN`.  All checks are pointwise.
-/

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig

/-- the entry `x` of a table of `w`-bit entries stored in chunks of 1024 -/
@[expose] def tg (w : ℕ) (T : List ℕ) (x : ℕ) : ℕ :=
  ((T.getD (x / 1024) 0) >>> (w * (x % 1024))) &&& (2 ^ w - 1)

@[expose] def LtN (l x : ℕ) : ℕ :=
  if l = 0 then tg 17 LT0 x else if l = 1 then tg 17 LT1 x else if l = 2 then tg 17 LT2 x else
  if l = 3 then tg 17 LT3 x else if l = 4 then tg 17 LT4 x else if l = 5 then tg 17 LT5 x else
  if l = 6 then tg 17 LT6 x else if l = 7 then tg 17 LT7 x else if l = 8 then tg 17 LT8 x else
  tg 17 LT9 x

/-- the tree data (one level, 80640 nodes) -/
@[expose] def D : TreeData 80640 1 where
  nl := 10
  Lt := fun l x => LtN l x
  Li := fun l x => LtN ((l + 5) % 10) x
  cnt := fun _ => 80640
  par := fun _ k => tg 17 PARt k
  lab := fun _ k => tg 4 LABt k

/-- `τ_k(x)` -/
@[expose] def tv (k x : ℕ) : ℕ := D.tev 0 k x

/-- the checks, pointwise in `k` -/
@[expose] def chkLet (x : ℕ) : Bool :=
  (List.range 5).all fun i =>
    decide (LtN i x < 80640) && decide (LtN (i + 5) x < 80640) &&
      (LtN (i + 5) (LtN i x) == x) && (LtN i (LtN (i + 5) x) == x)

@[expose] def chkShape (k : ℕ) : Bool :=
  decide (k = 0) || (decide (tg 17 PARt k < k) && decide (tg 4 LABt k < 10))

@[expose] def chkPos (k : ℕ) : Bool := tg 17 POSt (tv k 0) == k

@[expose] def chkForest (k : ℕ) : Bool :=
  decide (tg 5 CLSt k < 27) &&
    if tg 4 DEPt k = 0 then k == REPN.getD (tg 5 CLSt k) 0 else
      decide (tg 4 St k < 10) && decide (tg 17 Ft k < 80640) &&
        (LtN (tg 4 St k) (tv k (LtN ((tg 4 St k + 5) % 10) 0)) == tv (tg 17 Ft k) 0) &&
        decide (tg 4 DEPt (tg 17 Ft k) < tg 4 DEPt k) &&
        (tg 5 CLSt (tg 17 Ft k) == tg 5 CLSt k)

/-- the `e`-th iterate of `τ_r` at `0` -/
@[expose] def itv (r : ℕ) (e : ℕ) : ℕ := (fun x => tv r x)^[e] 0

@[expose] def chkOrd (c : ℕ) : Bool :=
  decide (REPN.getD c 0 < 80640) && decide (0 < ROR.getD c 0) &&
    (itv (REPN.getD c 0) (ROR.getD c 0) == 0) &&
    (Nat.primeFactorsList (ROR.getD c 0)).all fun p =>
      !(itv (REPN.getD c 0) (ROR.getD c 0 / p) == 0)

@[expose] def chkWord (j : ℕ) : Bool := tv (REPN.getD j 0) 0 == WPTS.getD j 0

end CFSG.LeanEval.Ore.P7K
