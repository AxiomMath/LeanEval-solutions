module

public import LeanEval.Ore.Lie.G2.Three.Setup
public import LeanEval.Ore.Lie.G2.Three.ProfData

public section

namespace CFSG.LeanEval.Ore.G2S

open Equiv CFSG.LeanEval.Ore.Sporadic

@[expose] def repC (k : ℕ) : ℕ := (PWlit.getD k []).getD 1 0

@[expose] def ordK (j k : ℕ) : ℕ := max (ordL.getD j 1) (ordL.getD k 1)

@[expose] def cfgK (j k : ℕ) : Cfg :=
  mkCfg (((PWlit.getD j []).take (ordK j k)).zip ((PWlit.getD k []).take (ordK j k)))
    (repC j) (repC k)

@[expose] def Ai (k i : ℕ) : List ℕ := (Aall.getD k []).getD i []

@[expose] def classOK (k : ℕ) : Bool :=
  (List.range 3).all fun i => ((cfgK k k).Ts i).all fun t =>
    (Ai k i).contains (dg t i) || !((cfgK k k).condK i idC t) ||
      ((cfgK k k).sub (2 - i) (i + 1) t == 0)

/-- Number of points `p` whose pair `(p, c p)` has label `l` (`c` a permutation code). -/
@[expose] def cntL (c l : ℕ) : ℕ :=
  ((Finset.range 702).filter fun p => labf LTabR p (dg c p) = l).card

/-- Conjugation invariant of a class representative: label profile of its first 14 powers. -/
@[expose] def profOf (k : ℕ) : List (List ℕ) :=
  (List.range 14).map fun e => (List.range 5).map fun l => cntL ((PWlit.getD k []).getD e 0) l

@[expose] def profOK : Bool := (List.range 22).all fun k => ProfLit.getD k [] == profOf k

@[expose] def pairOK (j k : ℕ) : Bool :=
  (ProfLit.getD j [] != ProfLit.getD k []) || ((cfgK j k).sub 3 0 idC == 0)

@[expose] def Nk (k : ℕ) : ℕ :=
  (Ai k 0).length * ((Ai k 1).length * (Ai k 2).length)

@[expose] def powL (c : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, cur => cur :: powL c n (mc c cur)

theorem powL_getD {g : P702} : ∀ (n m e : ℕ), e < n →
    (powL (cd g) n (cd (g ^ m))).getD e 0 = cd (g ^ (m + e)) := by
  intro n
  induction n with
  | zero => intro m e h; omega
  | succ n ih =>
    intro m e h
    have hm : mc (cd g) (cd (g ^ m)) = cd (g ^ (m + 1)) := by rw [← cd_mul', ← pow_succ']
    cases e with
    | zero => simp [powL]
    | succ e =>
      have h2 := ih (m + 1) e (by omega)
      have e1 : powL (cd g) (n + 1) (cd (g ^ m)) =
          cd (g ^ m) :: powL (cd g) n (mc (cd g) (cd (g ^ m))) := rfl
      rw [e1, List.getD_cons_succ, hm, h2, show m + 1 + e = m + (e + 1) by omega]

theorem powL_length (c n cur : ℕ) : (powL c n cur).length = n := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih => simp [powL, ih]

@[expose] def TsOK : Bool := (List.range 3).all fun i => TsLit.getD i [] == TsOf i

@[expose] def repOK (k : ℕ) : Bool :=
  let c := (Eall.getD (repNode.getD k 0) (idC, idC)).1
  let X := Eall.getD (xNode.getD k 0) (idC, idC)
  let Y := Eall.getD (yNode.getD k 0) (idC, idC)
  (PWlit.getD k [] == powL c 30 idC) && ((PWlit.getD k []).getD 1 0 == c) && (c != idC) &&
    (c == mc (mc (mc X.1 Y.1) X.2) Y.2) && decide (ordL.getD k 1 ≤ 30)

@[expose] def sumOK : Bool :=
  decide (4245696 ≤ 1 + ∑ k : Fin 22, 4245696 / Nk k.val)

end CFSG.LeanEval.Ore.G2S
