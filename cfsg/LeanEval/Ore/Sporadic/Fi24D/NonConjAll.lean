module

public import LeanEval.Ore.Sporadic.Fi24D.NonConj
public import LeanEval.Ore.Sporadic.Fi24D.NonConjFusion
public import LeanEval.Ore.Sporadic.Fi24D.NonConjPow
public import LeanEval.Ore.Sporadic.Fi24D.NonConj39
public import LeanEval.Ore.Sporadic.Fi24D.NonConj6hj
public import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
public import LeanEval.Ore.Sporadic.Fi24D.NonConj29
public import LeanEval.Ore.Sporadic.Fi24D.NonConjPairs

/-!
# Fi24-D: pairwise non-conjugacy of the class representatives (assembly)

Proved: different fixed-point counts (`fixc`), different element orders (`rep_orderOf`), and the pairs
`(12k,12m)`, `(18c,18e)`, `(23a,23b)` (fusion), `(6h,6i)`, `(6i,6j)`, `(6h,6j)`, `(24a,24b)` (power maps),
`(39a,39b)` (centraliser lower bound + fusion sum), and the Fix = 0 pairs `(21b,21c)`, `(21b,21d)`, `(24c,24f)`,
`(24c,24g)`, `(24d,24f)`, `(24d,24g)`, `(29a,29b)`.  All pairs are now settled (the last eleven in `NonConjPairs.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Pairs settled by the dedicated files. -/
@[expose] def donePairs : List (ℕ × ℕ) := [(47, 49), (60, 62), (73, 74), (19, 20), (19, 21), (20, 21), (75, 76), (98, 99), (69, 70), (69, 71), (77, 80), (77, 81), (78, 80), (78, 81), (87, 88)]

/-- Any two classes of equal order and equal fixed-point count are in the list of settled pairs `donePairs` or of open pairs `openPairs`. -/
theorem pairs_exhaust : ∀ i j : Fin 108, i.val < j.val → fixT i = fixT j → ordT i = ordT j →
    (i.val, j.val) ∈ donePairs ∨ (i.val, j.val) ∈ openPairs := by decide +kernel

/-- The representatives of every pair in `donePairs` are not conjugate. -/
theorem nonconj_done_pair (i j : Fin 108) (h : (i.val, j.val) ∈ donePairs) :
    ¬ IsConj (rep i) (rep j) := by
  simp only [donePairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨h0, h0'⟩ | ⟨h1, h1'⟩ | ⟨h2, h2'⟩ | ⟨h3, h3'⟩ | ⟨h4, h4'⟩ | ⟨h5, h5'⟩ | ⟨h6, h6'⟩ | ⟨h7, h7'⟩ | ⟨h8, h8'⟩ | ⟨h9, h9'⟩ | ⟨h10, h10'⟩ | ⟨h11, h11'⟩ | ⟨h12, h12'⟩ | ⟨h13, h13'⟩ | ⟨h14, h14'⟩
  · obtain rfl : i = 47 := Fin.ext h0
    obtain rfl : j = 49 := Fin.ext h0'
    exact nonconj_47_49
  · obtain rfl : i = 60 := Fin.ext h1
    obtain rfl : j = 62 := Fin.ext h1'
    exact nonconj_60_62
  · obtain rfl : i = 73 := Fin.ext h2
    obtain rfl : j = 74 := Fin.ext h2'
    exact nonconj_73_74
  · obtain rfl : i = 19 := Fin.ext h3
    obtain rfl : j = 20 := Fin.ext h3'
    exact nonconj_19_20
  · obtain rfl : i = 19 := Fin.ext h4
    obtain rfl : j = 21 := Fin.ext h4'
    exact nonconj_19_21
  · obtain rfl : i = 20 := Fin.ext h5
    obtain rfl : j = 21 := Fin.ext h5'
    exact nonconj_20_21
  · obtain rfl : i = 75 := Fin.ext h6
    obtain rfl : j = 76 := Fin.ext h6'
    exact nonconj_75_76
  · obtain rfl : i = 98 := Fin.ext h7
    obtain rfl : j = 99 := Fin.ext h7'
    exact nonconj_98_99
  · obtain rfl : i = 69 := Fin.ext h8
    obtain rfl : j = 70 := Fin.ext h8'
    exact nonconj_69_70
  · obtain rfl : i = 69 := Fin.ext h9
    obtain rfl : j = 71 := Fin.ext h9'
    exact nonconj_69_71
  · obtain rfl : i = 77 := Fin.ext h10
    obtain rfl : j = 80 := Fin.ext h10'
    exact nonconj_77_80
  · obtain rfl : i = 77 := Fin.ext h11
    obtain rfl : j = 81 := Fin.ext h11'
    exact nonconj_77_81
  · obtain rfl : i = 78 := Fin.ext h12
    obtain rfl : j = 80 := Fin.ext h12'
    exact nonconj_78_80
  · obtain rfl : i = 78 := Fin.ext h13
    obtain rfl : j = 81 := Fin.ext h13'
    exact nonconj_78_81
  · obtain rfl : i = 87 := Fin.ext h14
    obtain rfl : j = 88 := Fin.ext h14'
    exact nonconj_87_88

/-- Representatives of distinct classes `i < j` of equal order and equal fixed-point count are not conjugate. -/
theorem nonconj_lt (i j : Fin 108) (hlt : i.val < j.val) (hf : fixT i = fixT j) (ho : ordT i = ordT j) :
    ¬ IsConj (rep i) (rep j) := by
  rcases pairs_exhaust i j hlt hf ho with h | h
  · exact nonconj_done_pair i j h
  · exact nonconj_open_pair i j h

/-- Representatives of distinct classes of equal order and equal fixed-point count are not conjugate. -/
theorem rep_nonconj_resid (i j : Fin 108) (hij : i ≠ j) (hf : fixT i = fixT j) (ho : ordT i = ordT j) :
    ¬ IsConj (rep i) (rep j) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact nonconj_lt i j h hf ho
  · exact fun hc => nonconj_lt j i h hf.symm ho.symm hc.symm

/-- The 108 class representatives of `J` are pairwise non-conjugate. -/
theorem rep_nonconj (i j : Fin 108) (hij : i ≠ j) : ¬ IsConj (rep i) (rep j) := by
  by_cases hf : fixT i = fixT j
  · by_cases ho : ordT i = ordT j
    · exact rep_nonconj_resid i j hij hf ho
    · intro h
      exact ho (by rw [← rep_orderOf, ← rep_orderOf]; exact orderOf_eq_of_isConj_aux h)
  · exact nonconj_of_fix_ne (by rwa [fixc, fixc])

end CFSG.LeanEval.Ore.Fi24D
