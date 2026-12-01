module

public import LeanEval.Ore.Sporadic.B.P7.Generic
public import LeanEval.Ore.Sporadic.B.P7.NoSq
public import LeanEval.Ore.Sporadic.B.P7.D1
public import CFSG.HardMathSupport.Dickson.BMRows.CensusB7
public import CFSG.Monster.Existence.BabyOrder

/-!
# P7 for `B`: `hodd_7` modulo the 7A-centraliser data

Named inputs (all about explicit B-elements, to be supplied by kernel computations):
* `D1` is proved (`no_order_49_B`, from the corpus pair `xSeven`, `fSeven`);
* `D2`: class representatives `reps` of the nontrivial 2-elements of `C(t)` and the cover `hcover`;
* `D4`: commutator witnesses `hwit` for the `t^a · reps j` satisfying the side conditions.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7

open Subgroup CFSG.Blueprint

theorem hodd7_B (t zB : NativeSporadic.B) (ht : orderOf t = 7)
    {ι : Type*} (reps : ι → NativeSporadic.B)
    (hcover : ∀ s ∈ centralizer ({t} : Set NativeSporadic.B), (∃ k : ℕ, orderOf s = 2 ^ k) →
      s ≠ 1 → ∃ (j : ι) (c : NativeSporadic.B), c ∈ centralizer ({t} : Set NativeSporadic.B) ∧
        c * s * c⁻¹ = reps j)
    (hwit : ∀ (j : ι) (a : ℕ), Hyp7 t zB (t ^ a * reps j) → t ^ a * reps j ∈
      commutatorSet NativeSporadic.B) :
    ∀ g ∈ centralizer ({t} : Set NativeSporadic.B), Hyp7 t zB g →
      g ∈ commutatorSet NativeSporadic.B := by
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  exact hodd7_generic t zB ht (CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_seven_B_dvd t ht)
    (fun x _ => no_order_49_B x) reps hcover hwit

end CFSG.LeanEval.Ore.P7
