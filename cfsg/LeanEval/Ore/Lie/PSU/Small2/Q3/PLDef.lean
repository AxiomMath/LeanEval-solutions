module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.FieldDef

/-!
Polynomials over the computable ring `F9` as coefficient lists (low degree first), with decidable
identities, for kernel-checked Bezout certificates (soundness in `PL.lean`).
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

/-- Polynomials over `𝔽₉`, as coefficient lists. -/
abbrev PL := List F9

@[expose] def padd : PL → PL → PL
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: padd a b

@[expose] def pscal (c : F9) (l : PL) : PL := l.map (fun x => c * x)

@[expose] def pmul : PL → PL → PL
  | [], _ => []
  | a :: as, b => padd (pscal a b) (0 :: pmul as b)

@[expose] def peq (a b : PL) : Prop := ∀ i < max a.length b.length, a.getD i 0 = b.getD i 0

instance (a b : PL) : Decidable (peq a b) := by unfold peq; infer_instance

/-- coefficientwise Frobenius `x ↦ x³` -/
@[expose] def pfrob (l : PL) : PL := l.map (fun x => x ^ 3)

/-- reversed list scaled by `k` (the monic reciprocal, when `k` is the inverse of the constant term) -/
@[expose] def prev (l : PL) (k : F9) : PL := pscal k l.reverse

/-- `a f + b g = 1` -/
@[expose] def pbez (a f b g : PL) : Prop := peq (padd (pmul a f) (pmul b g)) [1]

instance (a f b g : PL) : Decidable (pbez a f b g) := by unfold pbez; infer_instance

/-- hypotheses for `frev (toPoly l) = toPoly (prev l k)` -/
@[expose] def FrevOK (l : PL) (k : F9) : Prop :=
  l ≠ [] ∧ l.getLast? ≠ some 0 ∧ l.headD 0 * k = 1

instance (l : PL) (k : F9) : Decidable (FrevOK l k) := by unfold FrevOK; infer_instance

end CFSG.LeanEval.Ore.SUn.Small2.Q3
