module

public import CFSG.Sporadic.Th.Max3.AllConj
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Th, Ore: commutator witnesses as words in `a`, `b`

`abProd w` is the product in `J` of the word `w` in the letters `1 = a`, `2 = b` (any letter `≠ 1` is `b`).
`commWord x y = x y x⁻¹ y⁻¹` as a word (`invWord` is the formal inverse), so `abProd (commWord x y)` is
the commutator `⁅abProd x, abProd y⁆`; no matrix computation is needed to see that it is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Max3.AllConj

@[expose] def commWord (x y : List ℕ) : List ℕ := x ++ y ++ invWord x ++ invWord y

theorem abProd_commWord (x y : List ℕ) :
    abProd (commWord x y) = abProd x * abProd y * (abProd x)⁻¹ * (abProd y)⁻¹ := by
  simp only [commWord, abProd_append, abProd_invWord, mul_assoc]

theorem abProd_commWord_mem (x y : List ℕ) : abProd (commWord x y) ∈ commutatorSet J :=
  ⟨abProd x, abProd y, by rw [abProd_commWord, commutatorElement_def]⟩

end CFSG.LeanEval.Ore.ThD
