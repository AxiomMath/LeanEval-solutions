module
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.AdmissibleShortPositiveLattice

/-- Positive triples embed injectively in the full integer lattice. -/
lemma integerPoint_injective : Function.Injective (fun n : Fin 3→ℕ+ => fun i => ((n i:ℕ):ℤ)) := by
  intro n m h
  funext i
  have hi := congrFun h i
  change ((n i:ℕ):ℤ)=((m i:ℕ):ℤ) at hi
  exact_mod_cast hi

/-- Every strictly positive integer triple has its literal positive-natural preimage. -/
lemma integerPoint_range {m : Fin 3→ℤ}(hm : ∀i,0<m i) : m∈Set.range (fun n : Fin 3→ℕ+ => fun i => ((n i:ℕ):ℤ)) := by
  let n : Fin 3→ℕ+ := fun i => ⟨(m i).toNat,by have := hm i;omega⟩
  refine ⟨n,?_⟩
  funext i
  change ((m i).toNat:ℤ)=m i
  exact Int.toNat_of_nonneg (hm i).le

end DirichletWeylBound.AdmissibleShortPositiveLattice
