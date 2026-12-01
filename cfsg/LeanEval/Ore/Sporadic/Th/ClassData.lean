module

public import CFSG.Blueprint.NativeSporadic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import LeanEval.Ore.Sporadic.ThD.Final

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic in
/-- Class data for `Th`: pairwise non-conjugate representatives (one per class, 48 of them), each a
commutator, with certified upper bounds on centraliser orders such that `Σ |Th| / c_i ≥ |Th|`.
Assembled in `Sporadic/ThD/` from separately sorried per-class inputs (`RepsSorry`, `Comm`, `NonConj`) and
the corpus-covered classes (`Bridge`). -/
theorem Th_class_data [Finite (Carrier .Th)] [IsSimpleGroup (Carrier .Th)] :
    ∃ (n : ℕ) (r : Fin n → Carrier .Th) (c : Fin n → ℕ),
      (∀ i, r i ∈ commutatorSet (Carrier .Th)) ∧
      (∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i) ∧
      (∀ i j, i ≠ j → ¬ IsConj (r i) (r j)) ∧
      Nat.card (Carrier .Th) ≤ ∑ i, Nat.card (Carrier .Th) / c i :=
  CFSG.LeanEval.Ore.ThD.th_class_data_core

end CFSG.LeanEval.Ore
