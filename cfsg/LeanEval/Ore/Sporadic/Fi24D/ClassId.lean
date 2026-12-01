module

public import LeanEval.Ore.Sporadic.Fi24D.InvolClass

/-!
# Fi24-D: class identification by order and fixed-point count

If the pair `(ordT i, fixT i)` determines the class `i` among the 108 classes of `J = Fi24′`, then an
element `w` of order `ordT i` with `fixT i` fixed points on the 306936 points is conjugate to `rep i`.
Generalises `isConj_rep2_of_fix` / `isConj_rep1_of_fix` (`InvolClass.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the class `i` is the only one with its order and permutation character value -/
@[expose] def OrdFixUnique (i : Fin 108) : Prop :=
  ∀ j : Fin 108, ordT j = ordT i → fixT j = fixT i → j = i

instance (i : Fin 108) : Decidable (OrdFixUnique i) := by
  unfold OrdFixUnique; infer_instance

/-- **Class identification.** -/
theorem isConj_rep_of_ord_fix (i : Fin 108) (hi : OrdFixUnique i) (w : J)
    (hw : orderOf w = ordT i) (hfix : Nat.card {x : Fin 306936 // w • x = x} = fixT i) :
    IsConj (rep i) w := by
  obtain ⟨j, hj⟩ := rep_cover_isConj w
  have ho : ordT j = ordT i := by rw [← rep_orderOf, orderOf_eq_of_isConj_aux hj, hw]
  have hf : fixT j = fixT i := (fixc j).symm.trans ((fix_eq_of_isConj hj).trans hfix)
  have := hi j ho hf
  subst this
  exact hj

end CFSG.LeanEval.Ore.Fi24D
