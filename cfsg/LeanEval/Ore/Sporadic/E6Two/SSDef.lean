module

public import LeanEval.Ore.Sporadic.E6Two.MatCode
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Schreier–Sims data over packed `F₄` matrix codes, and its Boolean checks
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

/-- The identity code. -/
@[expose] def idC : ℕ × ℕ := ((List.range 27).foldl (fun acc a => acc + 2 ^ (28 * a)) 0, 0)

/-- Schreier–Sims data: strong generators `X` (the first 24 are the generators of `G1`, the rest are
products of them given by the straight-line program `prog`), their levels, the level transversals
`T`, a depth function for the transversal trees, and for every level `i`, strong generator `k` of
level `≥ i` and transversal element `e` the sifting data `(e', s)`:
`X k * T i e = T i e' * (T (i+1) s₀ * (T (i+2) s₁ * ⋯))`. -/
structure SSData where
  m : ℕ
  X : List (ℕ × ℕ)
  lev : List ℕ
  T : List (List (ℕ × ℕ))
  dep : List (List ℕ)
  par : List (List (ℕ × ℕ))
  sch : List (List (List (ℕ × List ℕ)))
  prog : List (ℕ × ℕ)
  extraNodes : List ℕ

namespace SSData

variable (D : SSData)

@[expose] def Xg (k : ℕ) : ℕ × ℕ := D.X.getD k idC

@[expose] def Tg (i e : ℕ) : ℕ × ℕ := (D.T.getD i []).getD e idC

@[expose] def lenT (i : ℕ) : ℕ := (D.T.getD i []).length

/-- `T (j) s₀ * (T (j+1) s₁ * ⋯)`. -/
@[expose] def chain : ℕ → List ℕ → ℕ × ℕ
  | _, [] => idC
  | j, s :: ss => mulC (D.Tg j s) (chain (j + 1) ss)

@[expose] def tidOK : Bool :=
  (List.range D.m).all fun i => decide (0 < D.lenT i) && (D.Tg i 0 == idC)

@[expose] def parOK (i : ℕ) : Bool :=
  (List.range (D.lenT i)).all fun e =>
    decide (e = 0) ||
      (decide (((D.par.getD i []).getD e (0, 0)).1 < D.X.length) &&
        decide (i ≤ D.lev.getD ((D.par.getD i []).getD e (0, 0)).1 0) &&
        decide (((D.par.getD i []).getD e (0, 0)).2 < D.lenT i) &&
        decide ((D.dep.getD i []).getD ((D.par.getD i []).getD e (0, 0)).2 0 <
          (D.dep.getD i []).getD e 0) &&
        (D.Tg i e == mulC (D.Xg ((D.par.getD i []).getD e (0, 0)).1)
          (D.Tg i ((D.par.getD i []).getD e (0, 0)).2)))

@[expose] def schOK (i k : ℕ) : Bool :=
  decide (D.lev.getD k 0 < i) ||
    (List.range (D.lenT i)).all fun e =>
      decide (((((D.sch.getD i []).getD k []).getD e (0, [])).1) < D.lenT i) &&
      decide (((((D.sch.getD i []).getD k []).getD e (0, [])).2).length = D.m - (i + 1)) &&
      (List.range (D.m - (i + 1))).all (fun j =>
        decide ((((D.sch.getD i []).getD k []).getD e (0, [])).2.getD j 0 < D.lenT (i + 1 + j))) &&
      (mulC (D.Xg k) (D.Tg i e) ==
        mulC (D.Tg i (((D.sch.getD i []).getD k []).getD e (0, [])).1)
          (D.chain (i + 1) (((D.sch.getD i []).getD k []).getD e (0, [])).2))

@[expose] def levOK : Bool :=
  decide (D.lev.length = D.X.length) && D.lev.all (fun l => decide (l < D.m))

/-- Evaluation of the straight-line program (starting from the identity and the 24 generators). -/
@[expose] def Eall : List (ℕ × ℕ) :=
  D.prog.foldl (fun L s => L ++ [mulC (L.getD s.1 idC) (L.getD s.2 idC)]) (idC :: D.X.take 24)

@[expose] def extraOK : Bool :=
  decide (D.X.length = 24 + D.extraNodes.length) &&
    (List.range D.extraNodes.length).all fun j =>
      D.Xg (24 + j) == D.Eall.getD (D.extraNodes.getD j 0) idC

/-- Column `7` of the code is the unit vector `e₇`. -/
@[expose] def colFix (c : ℕ × ℕ) : Bool :=
  (List.range 27).all fun a => (c.1.testBit (27 * a + 7) == decide (a = 7)) && (c.2.testBit (27 * a + 7) == false)

/-- The bits of column `7`. -/
@[expose] def colBits (c : ℕ × ℕ) : List (Bool × Bool) :=
  (List.range 27).map fun a => (c.1.testBit (27 * a + 7), c.2.testBit (27 * a + 7))

/-- All deeper transversal elements fix column `7`. -/
@[expose] def fixOK : Bool :=
  (List.range D.m).all fun j => decide (j = 0) ||
    (List.range (D.lenT j)).all fun e => colFix (D.Tg j e)

/-- The columns `7` of the level-`0` transversal are pairwise distinct. -/
@[expose] def distOK : Bool :=
  (List.range (D.lenT 0)).all fun e => (List.range e).all fun e' =>
    !(colBits (D.Tg 0 e) == colBits (D.Tg 0 e'))

/-- Product of the transversal sizes. -/
@[expose] def card : ℕ := ∏ i ∈ Finset.range D.m, D.lenT i

end SSData

end CFSG.LeanEval.Ore.E6Two
