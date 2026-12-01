module

public import LeanEval.Ore.Sporadic.B.P5A.OuterBase
public import LeanEval.Ore.Sporadic.B.P5A.OuterW0
public import LeanEval.Ore.Sporadic.B.P5A.OuterW1
public import LeanEval.Ore.Sporadic.B.P5A.OuterW2
public import LeanEval.Ore.Sporadic.B.P5A.OuterW3
public import LeanEval.Ore.Sporadic.B.P5A.OuterW4
public import LeanEval.Ore.Sporadic.B.P5A.OuterW5
public import LeanEval.Ore.Sporadic.B.P5A.OuterW6
public import LeanEval.Ore.Sporadic.B.P5A.OuterW7

/-!
# All P5A outer base witnesses
-/

public section

set_option maxRecDepth 100000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P5A

/-- All base witnesses. -/
theorem outerWit_all : ∀ k n, (k, n) ∈ outerBase → OuterWit k n := by
  intro k n hkn
  obtain ⟨h1, h2⟩ := mem_outerBase.1 hkn
  fin_cases k
  · simp only [Fin.isValue, Fin.reduceFinMk, ordR] at h2 ⊢
    have hn : n < 2 := by simpa using h2
    interval_cases n
    · exact outer_wit_0_1

  · simp only [Fin.isValue, Fin.reduceFinMk, ordR] at h2 ⊢
    have hn : n < 2 := by simpa using h2
    interval_cases n
    · exact outer_wit_1_1

  · simp only [Fin.isValue, Fin.reduceFinMk, ordR] at h2 ⊢
    have hn : n < 4 := by simpa using h2
    interval_cases n
    · exact outer_wit_2_1
    · exact outer_wit_2_2
    · exact outer_wit_2_3

  · simp only [Fin.isValue, Fin.reduceFinMk, ordR] at h2 ⊢
    have hn : n < 4 := by simpa using h2
    interval_cases n
    · exact outer_wit_3_1
    · exact outer_wit_3_2
    · exact outer_wit_3_3

  · simp only [Fin.isValue, Fin.reduceFinMk, ordR] at h2 ⊢
    have hn : n < 4 := by simpa using h2
    interval_cases n
    · exact outer_wit_4_1
    · exact outer_wit_4_2
    · exact outer_wit_4_3

  · simp only [Fin.isValue, Fin.reduceFinMk, ordR] at h2 ⊢
    have hn : n < 8 := by simpa using h2
    interval_cases n
    · exact outer_wit_5_1
    · exact outer_wit_5_2
    · exact outer_wit_5_3
    · exact outer_wit_5_4
    · exact outer_wit_5_5
    · exact outer_wit_5_6
    · exact outer_wit_5_7

  · simp only [Fin.isValue, Fin.reduceFinMk, ordR] at h2 ⊢
    have hn : n < 8 := by simpa using h2
    interval_cases n
    · exact outer_wit_6_1
    · exact outer_wit_6_2
    · exact outer_wit_6_3
    · exact outer_wit_6_4
    · exact outer_wit_6_5
    · exact outer_wit_6_6
    · exact outer_wit_6_7

  · simp only [Fin.isValue, Fin.reduceFinMk, ordR] at h2 ⊢
    have hn : n < 14 := by simpa using h2
    interval_cases n
    · exact outer_wit_7_1
    · exact outer_wit_7_2
    · exact outer_wit_7_3
    · exact outer_wit_7_4
    · exact outer_wit_7_5
    · exact outer_wit_7_6
    · exact outer_wit_7_7
    · exact outer_wit_7_8
    · exact outer_wit_7_9
    · exact outer_wit_7_10
    · exact outer_wit_7_11
    · exact outer_wit_7_12
    · exact outer_wit_7_13


end CFSG.LeanEval.Ore.P5A
