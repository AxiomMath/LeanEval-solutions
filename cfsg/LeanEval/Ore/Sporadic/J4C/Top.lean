module

public import LeanEval.Ore.Sporadic.J4D.Odd3

/-!
# J4: `hodd_3` from the covering of `C(cE)`

`HOddSet 3 {cE}` unfolds to `HOddT 3 cE`, i.e. every `g ∈ C(cE)` (with the side conditions) is a commutator;
so it follows from `c_cE_cover : ∀ g ∈ C(cE), g ∈ commutatorSet J` (59f92122, `J4C/Final.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.J4D

open CFSG.Sporadic.J4

theorem hoddSet_cE_of_cover
    (h : ∀ g ∈ Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J), g ∈ commutatorSet J) :
    HOddSet 3 ({CFSG.Quasithin.J4M2.cE} : Set J) := by
  intro t ht _ g hg _ _
  have hc : t = CFSG.Quasithin.J4M2.cE := ht
  rw [hc] at hg
  exact h g hg

/-- `hodd_3` from the covering of `C(cE)`; `hT : T3 = {cE}` is `rfl` inside `J4D/Odd3.lean` (or when `T3` is `@[expose]`) -/
theorem hodd_3_of_cover (hT : T3 = {CFSG.Quasithin.J4M2.cE})
    (h : ∀ g ∈ Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J), g ∈ commutatorSet J) :
    HOddSet 3 T3 := by
  rw [hT]
  exact hoddSet_cE_of_cover h

end CFSG.LeanEval.Ore.J4D
