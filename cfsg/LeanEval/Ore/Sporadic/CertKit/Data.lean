module

public import LeanEval.Ore.Sporadic.CertKit.SLP

/-!
# CertKit: the certificate data structure and its Boolean checks

A `CertData` bundles the generated data; every `*OK` function below is a Boolean that is
kernel-evaluated (`decide +kernel`) for a concrete literal `CertData`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKit

open Equiv CFSG.LeanEval.Ore.Sporadic

/-- Generated data.  Points `0..n-1`, base `0..m-1`, `K` non-identity class representatives.
Codes are base-`n` digit codes of permutations (`cd`). -/
structure CertData where
  n : ℕ
  E : Enc n
  m : ℕ
  K : ℕ
  pw : ℕ
  order : ℕ
  LB : ℕ
  LT : ℕ
  CA : ℕ
  CAi : ℕ
  CB : ℕ
  CBi : ℕ
  prog : List (ℕ × ℕ × ℕ)
  Tidx : List (List ℕ)
  Olit : List (List ℕ)
  repNode : List ℕ
  xNode : List ℕ
  yNode : List ℕ
  ordL : List ℕ
  Aall : List (List (List ℕ))
  PWlit : List (List ℕ)
  TsLit : List (List ℕ)
  /-- Per class: `(e, Fix(g^e))` for the fixed-point profile pruning. -/
  FXlit : List (List (ℕ × List ℕ))
  /-- Bits per label in the profile sums (`n < 2 ^ FXs`). -/
  FXs : ℕ

/-- `[cur, c·cur, c²·cur, …]` (`j` terms), in codes. -/
@[expose] def powL {n : ℕ} (E : Enc n) (c : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, cur => cur :: powL E c j (E.mc c cur)

namespace CertData

variable (D : CertData)

/-- The label of the point pair `(p, q)` from the packed label table of the certificate. -/
@[expose] def lab (p q : ℕ) : ℕ := labf D.n D.LB D.LT p q

/-- Initial straight-line list: the identity and the generators `A`, `B` (each with the code of its inverse). -/
@[expose] def E0 : List (ℕ × ℕ) :=
  [(D.E.idC, D.E.idC), (D.CA, D.CAi), (D.CB, D.CBi)]

/-- All group elements produced by evaluating the straight-line program `D.prog` from `E0` (pairs of codes of an element and its inverse). -/
@[expose] def Eall : List (ℕ × ℕ) := slpEval D.E D.E0 D.prog

/-- The transversal codes at level `i`, read off from the program nodes indexed by `Tidx i`. -/
@[expose] def TsOf (i : ℕ) : List ℕ :=
  (D.Tidx.getD i []).map fun k => (D.Eall.getD k (D.E.idC, D.E.idC)).1

/-- The labelling is invariant under both generators. -/
@[expose] def labInvOK : Bool :=
  (List.range D.n).all fun p => (List.range D.n).all fun q =>
    D.lab (D.E.dg D.CA p) (D.E.dg D.CA q) == D.lab p q &&
    D.lab (D.E.dg D.CB p) (D.E.dg D.CB q) == D.lab p q

/-- Every point of each orbit list is the image of the base point under a listed transversal. -/
@[expose] def coverOK : Bool :=
  (List.range D.m).all fun i => (D.Olit.getD i []).all fun q => (D.TsOf i).any fun t =>
    D.E.dg t i == q && (List.range i).all fun j => D.E.dg t j == j

/-- The tabulated transversal lists agree with those computed from the program. -/
@[expose] def TsOK : Bool := (List.range D.m).all fun i => D.TsLit.getD i [] == D.TsOf i

/-- The code of the `k`-th class representative (the first power in its power table). -/
@[expose] def repC (k : ℕ) : ℕ := (D.PWlit.getD k []).getD 1 0

/-- The number of tabulated powers needed for the pair of classes `j`, `k`: the larger of their orders. -/
@[expose] def ordK (j k : ℕ) : ℕ := max (D.ordL.getD j 1) (D.ordL.getD k 1)

/-- The search configuration of the certificate for given power pairs, fixed-point data and codes `cg`, `cg2`. -/
@[expose] def mkCfg (GPP : List (ℕ × ℕ)) (FX : List (List ℕ × List ℕ)) (cg cg2 : ℕ) :
    Cfg D.n D.m :=
  ⟨D.E, D.LB, D.LT, fun i => D.TsLit.getD i [], GPP, cg, cg2, FX, D.FXs⟩

/-- Fixed-point set pairs for the classes `j`, `k` (common exponents only). -/
@[expose] def FXpairs (j k : ℕ) : List (List ℕ × List ℕ) :=
  (D.FXlit.getD j []).filterMap fun p =>
    ((D.FXlit.getD k []).find? fun q => q.1 == p.1).map fun q => (p.2, q.2)

/-- The search configuration for testing conjugacy of the representatives of classes `j` and `k`. -/
@[expose] def cfgK (j k : ℕ) : Cfg D.n D.m :=
  D.mkCfg (((D.PWlit.getD j []).take (D.ordK j k)).zip ((D.PWlit.getD k []).take (D.ordK j k)))
    (D.FXpairs j k) (D.repC j) (D.repC k)

/-- The pruned branch list at level `i` for the centraliser search of class `k`. -/
@[expose] def Ai (k i : ℕ) : List ℕ := (D.Aall.getD k []).getD i []

/-- Boolean check that the centraliser search for class `k` is correctly pruned by `Ai`, which gives the centraliser bound. -/
@[expose] def classOK (k : ℕ) : Bool :=
  (List.range D.m).all fun i => ((D.cfgK k k).Ts i).all fun t =>
    (D.Ai k i).contains (D.E.dg t i) || !((D.cfgK k k).condK i (D.E.idC) t) ||
      ((D.cfgK k k).sub (D.m - 1 - i) (i + 1) t == 0)

/-- Boolean check that the search finds no conjugator between the representatives of classes `j` and `k`. -/
@[expose] def pairOK (j k : ℕ) : Bool := (D.cfgK j k).sub D.m 0 (D.E.idC) == 0

/-- The centraliser order bound for class `k`: the product of the branch-list lengths of `Ai k`. -/
@[expose] def Nk (k : ℕ) : ℕ := Nprod (D.Ai k) 0 D.m

/-- Boolean check that the `k`-th representative `c` has the tabulated powers, is non-trivial, has order `≤ pw` and is a commutator `X Y X⁻¹ Y⁻¹` of program nodes. -/
@[expose] def repOK (k : ℕ) : Bool :=
  let c := (D.Eall.getD (D.repNode.getD k 0) (D.E.idC, D.E.idC)).1
  let X := D.Eall.getD (D.xNode.getD k 0) (D.E.idC, D.E.idC)
  let Y := D.Eall.getD (D.yNode.getD k 0) (D.E.idC, D.E.idC)
  (D.PWlit.getD k [] == powL D.E c D.pw (D.E.idC)) && ((D.PWlit.getD k []).getD 1 0 == c) &&
    ((List.range D.n).any fun y => D.E.dg c y != y) &&
    (c == D.E.mc (D.E.mc (D.E.mc X.1 Y.1) X.2) Y.2) && decide (D.ordL.getD k 1 ≤ D.pw) &&
    decide (2 ≤ D.pw)

/-- Boolean class-sum check: `|G| ≤ 1 + Σ_k |G| / N_k`, i.e. the representatives meet every non-identity class. -/
@[expose] def sumOK : Bool :=
  decide (D.order ≤ 1 + ∑ k : Fin D.K, D.order / D.Nk k.val)

/-- The fixed-point lists are the fixed-point sets of the stored powers. -/
@[expose] def fxOK : Bool :=
  (List.range D.K).all fun k => (D.FXlit.getD k []).all fun p =>
    decide (p.1 < D.pw) && decide p.2.Nodup && p.2.all (fun y => decide (y < D.n)) &&
    (List.range D.n).all fun y =>
      decide (y ∈ p.2) == decide (D.E.dg ((D.PWlit.getD k []).getD p.1 0) y = y)

/-- Product of the orbit-list lengths of levels `i, …, i+d-1`. -/
@[expose] def prodA : ℕ → ℕ → ℕ
  | _, 0 => 1
  | i, d + 1 => (D.Olit.getD i []).length * prodA (i + 1) d

/-- Transversal data for `GpFacts.ofDecomp`: `Olit i` is the list of base-point images of the
level-`i` transversals, which are pairwise distinct and fix the base points `< i`, and
`order = ∏ |Olit i|`. -/
@[expose] def decompOK : Bool :=
  (List.range D.m).all (fun i =>
      (D.Olit.getD i [] == (D.TsOf i).map (fun t => D.E.dg t i)) &&
      decide (((D.TsOf i).map fun t => D.E.dg t i).Nodup) &&
      (D.TsOf i).all fun t => (List.range i).all fun j => D.E.dg t j == j) &&
    decide (D.prodA 0 D.m = D.order)

/-- All non-identity-class checks bundled (convenient when one theorem suffices). -/
@[expose] def classesOK : Bool := (List.range D.K).all D.classOK

end CertData

end CFSG.LeanEval.Ore.CertKit
