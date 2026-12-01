module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairProf0
public import LeanEval.Ore.Sporadic.Fi23.PairProf1
public import LeanEval.Ore.Sporadic.Fi23.PairProf2
public import LeanEval.Ore.Sporadic.Fi23.PairProf3
public import LeanEval.Ore.Sporadic.Fi23.PairProf4
public import LeanEval.Ore.Sporadic.Fi23.PairProf5
public import LeanEval.Ore.Sporadic.Fi23.PairProf6
public import LeanEval.Ore.Sporadic.Fi23.PairProf7
public import LeanEval.Ore.Sporadic.Fi23.PairProf8
public import LeanEval.Ore.Sporadic.Fi23.PairProf9
public import LeanEval.Ore.Sporadic.Fi23.PairProf10
public import LeanEval.Ore.Sporadic.Fi23.PairProf11
public import LeanEval.Ore.Sporadic.Fi23.PairProf12
public import LeanEval.Ore.Sporadic.Fi23.PairProf13
public import LeanEval.Ore.Sporadic.Fi23.PairProf15
public import LeanEval.Ore.Sporadic.Fi23.PairProf18
public import LeanEval.Ore.Sporadic.Fi23.PairProf19
public import LeanEval.Ore.Sporadic.Fi23.PairProf23
public import LeanEval.Ore.Sporadic.Fi23.PairProf24
public import LeanEval.Ore.Sporadic.Fi23.PairProf25
public import LeanEval.Ore.Sporadic.Fi23.PairProf26
public import LeanEval.Ore.Sporadic.Fi23.PairProf27
public import LeanEval.Ore.Sporadic.Fi23.PairProf28
public import LeanEval.Ore.Sporadic.Fi23.PairProf32
public import LeanEval.Ore.Sporadic.Fi23.PairProf33
public import LeanEval.Ore.Sporadic.Fi23.PairProf34
public import LeanEval.Ore.Sporadic.Fi23.PairProf35
public import LeanEval.Ore.Sporadic.Fi23.PairProf36
public import LeanEval.Ore.Sporadic.Fi23.PairProf37
public import LeanEval.Ore.Sporadic.Fi23.PairProf42
public import LeanEval.Ore.Sporadic.Fi23.PairProf43
public import LeanEval.Ore.Sporadic.Fi23.PairProf44
public import LeanEval.Ore.Sporadic.Fi23.PairProf45
public import LeanEval.Ore.Sporadic.Fi23.PairProf46
public import LeanEval.Ore.Sporadic.Fi23.PairProf47
public import LeanEval.Ore.Sporadic.Fi23.PairProf48
public import LeanEval.Ore.Sporadic.Fi23.PairProf49
public import LeanEval.Ore.Sporadic.Fi23.PairProf50
public import LeanEval.Ore.Sporadic.Fi23.PairProf51
public import LeanEval.Ore.Sporadic.Fi23.PairProf54
public import LeanEval.Ore.Sporadic.Fi23.PairProf55
public import LeanEval.Ore.Sporadic.Fi23.PairProf56
public import LeanEval.Ore.Sporadic.Fi23.PairProf57
public import LeanEval.Ore.Sporadic.Fi23.PairProf58
public import LeanEval.Ore.Sporadic.Fi23.PairProf59
public import LeanEval.Ore.Sporadic.Fi23.PairProf60
public import LeanEval.Ore.Sporadic.Fi23.PairProf61
public import LeanEval.Ore.Sporadic.Fi23.PairProf62
public import LeanEval.Ore.Sporadic.Fi23.PairProf63
public import LeanEval.Ore.Sporadic.Fi23.PairProf64
public import LeanEval.Ore.Sporadic.Fi23.PairProf65
public import LeanEval.Ore.Sporadic.Fi23.PairProf66
public import LeanEval.Ore.Sporadic.Fi23.PairProf67
public import LeanEval.Ore.Sporadic.Fi23.PairProf68
public import LeanEval.Ore.Sporadic.Fi23.PairProf69
public import LeanEval.Ore.Sporadic.Fi23.PairProf70
public import LeanEval.Ore.Sporadic.Fi23.PairProf71
public import LeanEval.Ore.Sporadic.Fi23.PairProf72
public import LeanEval.Ore.Sporadic.Fi23.PairProf73
public import LeanEval.Ore.Sporadic.Fi23.PairProf74
public import LeanEval.Ore.Sporadic.Fi23.PairProf75
public import LeanEval.Ore.Sporadic.Fi23.PairProf76
public import LeanEval.Ore.Sporadic.Fi23.PairProf77
public import LeanEval.Ore.Sporadic.Fi23.PairProf78
public import LeanEval.Ore.Sporadic.Fi23.PairProf79
public import LeanEval.Ore.Sporadic.Fi23.PairProf80
public import LeanEval.Ore.Sporadic.Fi23.PairProf81
public import LeanEval.Ore.Sporadic.Fi23.PairProf82
public import LeanEval.Ore.Sporadic.Fi23.PairProf83
public import LeanEval.Ore.Sporadic.Fi23.PairProf84
public import LeanEval.Ore.Sporadic.Fi23.PairProf85
public import LeanEval.Ore.Sporadic.Fi23.PairProf88
public import LeanEval.Ore.Sporadic.Fi23.PairProf92
public import LeanEval.Ore.Sporadic.Fi23.PairProf93
public import LeanEval.Ore.Sporadic.Fi23.PairProf94
public import LeanEval.Ore.Sporadic.Fi23.PairProf95
public import LeanEval.Ore.Sporadic.Fi23.PairProf96

/-!
# Fi23 pair inputs: label-count separation (generated; `numerics/fi23wit/gen_pairinput.py`)

`profL k`: `(e, n1, n2)` = values of `cntF (cs k) e 1`, `cntF (cs k) e 2` (kernel-checked in `PairProf{k}.lean`).
All equal-order pairs except the 11 algebraic-conjugate pairs `partnerPairs` are separated by a count.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit

/-- For each class `k`, the list of triples (exponent, count of label `1`, count of label `2`) used to separate classes by label profiles. -/
@[expose] def profL : List (List (ℕ × ℕ × ℕ)) := [[(1, 3519, 0)], [(1, 3501, 2)], [(1, 2439, 0)], [(1, 6237, 18)], [(1, 2259, 20)], [(1, 5112, 63)], [(1, 19683, 324)], [(1, 25344, 695)], [(1, 3870, 1)], [(1, 3132, 3)], [(1, 2736, 7)], [(1, 2916, 27)], [(1, 6912, 183)], [(1, 3843, 4)], [], [(1, 0, 3511)], [], [], [(1, 7776, 127)], [(1, 0, 351)], [], [], [], [(1, 3501, 2), (3, 4554, 5)], [(1, 3852, 3)], [(1, 4905, 6)], [(1, 4464, 15)], [(1, 4554, 5)], [(1, 8496, 47)], [], [], [], [(1, 3159, 0)], [(1, 3159, 0)], [(1, 5211, 12), (2, 5211, 12)], [(1, 3159, 0)], [(1, 5211, 12)], [(1, 8208, 39)], [], [], [], [], [(1, 4212, 3)], [(11, 0, 3511)], [(1, 3159, 0)], [(1, 3879, 0)], [(1, 3132, 3)], [(1, 8154, 45)], [(1, 11664, 135)], [(1, 3861, 2)], [(1, 3483, 4)], [(1, 2187, 28)], [], [], [(1, 4554, 5)], [(1, 3078, 9)], [(1, 3150, 1)], [(1, 3132, 3), (2, 3024, 15)], [(1, 4176, 7)], [(1, 3024, 15)], [(1, 3501, 2), (3, 4500, 11)], [(1, 4500, 11)], [(11, 25344, 695)], [(1, 3510, 1)], [(1, 5580, 11)], [(1, 5400, 31)], [(1, 3510, 1)], [(1, 4212, 3)], [(1, 2430, 1)], [(1, 3870, 1)], [(1, 3159, 0)], [(1, 3843, 4), (2, 4995, 36)], [(1, 4995, 36)], [(1, 3492, 3)], [(1, 3132, 3)], [(1, 3843, 4), (2, 5211, 12)], [(1, 3132, 3), (2, 3132, 3)], [(1, 2790, 1)], [(1, 4104, 15)], [(1, 4212, 3)], [(1, 4536, 7)], [(1, 4536, 7)], [(1, 5238, 9)], [(1, 5211, 12), (2, 4995, 36)], [(1, 4158, 9)], [(1, 5346, 37)], [], [], [(11, 0, 3511)], [], [], [], [(1, 4176, 7)], [(1, 3159, 0)], [(1, 3159, 0)], [(1, 3150, 1)], [(1, 3132, 3), (2, 3024, 15)]]

/-- The pairs of classes of equal element order that are not separated by the label profiles and need a direct no-transporter search. -/
@[expose] def partnerPairs : List (ℕ × ℕ) := [(33, 94), (57, 96), (35, 93), (20, 91), (21, 86), (30, 89), (41, 87), (58, 92), (43, 88), (53, 90), (56, 95)]

/-- The tabulated label profile of each class representative is correct. -/
theorem prof_ok (k : Fin 97) : ∀ x ∈ profL.getD k [], Fi23Tab.fast.cntF (cs k) x.1 1 = x.2.1 ∧
    Fi23Tab.fast.cntF (cs k) x.1 2 = x.2.2 := by
  fin_cases k
  · intro x hx
    have h : profL.getD 0 [] = [(1, 3519, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_0_1
  · intro x hx
    have h : profL.getD 1 [] = [(1, 3501, 2)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_1_1
  · intro x hx
    have h : profL.getD 2 [] = [(1, 2439, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_2_1
  · intro x hx
    have h : profL.getD 3 [] = [(1, 6237, 18)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_3_1
  · intro x hx
    have h : profL.getD 4 [] = [(1, 2259, 20)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_4_1
  · intro x hx
    have h : profL.getD 5 [] = [(1, 5112, 63)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_5_1
  · intro x hx
    have h : profL.getD 6 [] = [(1, 19683, 324)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_6_1
  · intro x hx
    have h : profL.getD 7 [] = [(1, 25344, 695)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_7_1
  · intro x hx
    have h : profL.getD 8 [] = [(1, 3870, 1)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_8_1
  · intro x hx
    have h : profL.getD 9 [] = [(1, 3132, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_9_1
  · intro x hx
    have h : profL.getD 10 [] = [(1, 2736, 7)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_10_1
  · intro x hx
    have h : profL.getD 11 [] = [(1, 2916, 27)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_11_1
  · intro x hx
    have h : profL.getD 12 [] = [(1, 6912, 183)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_12_1
  · intro x hx
    have h : profL.getD 13 [] = [(1, 3843, 4)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_13_1
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx
    have h : profL.getD 15 [] = [(1, 0, 3511)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_15_1
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx
    have h : profL.getD 18 [] = [(1, 7776, 127)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_18_1
  · intro x hx
    have h : profL.getD 19 [] = [(1, 0, 351)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_19_1
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx
    have h : profL.getD 23 [] = [(1, 3501, 2), (3, 4554, 5)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_23_1
    · exact prof_23_3
  · intro x hx
    have h : profL.getD 24 [] = [(1, 3852, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_24_1
  · intro x hx
    have h : profL.getD 25 [] = [(1, 4905, 6)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_25_1
  · intro x hx
    have h : profL.getD 26 [] = [(1, 4464, 15)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_26_1
  · intro x hx
    have h : profL.getD 27 [] = [(1, 4554, 5)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_27_1
  · intro x hx
    have h : profL.getD 28 [] = [(1, 8496, 47)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_28_1
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx
    have h : profL.getD 32 [] = [(1, 3159, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_32_1
  · intro x hx
    have h : profL.getD 33 [] = [(1, 3159, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_33_1
  · intro x hx
    have h : profL.getD 34 [] = [(1, 5211, 12), (2, 5211, 12)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_34_1
    · exact prof_34_2
  · intro x hx
    have h : profL.getD 35 [] = [(1, 3159, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_35_1
  · intro x hx
    have h : profL.getD 36 [] = [(1, 5211, 12)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_36_1
  · intro x hx
    have h : profL.getD 37 [] = [(1, 8208, 39)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_37_1
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx
    have h : profL.getD 42 [] = [(1, 4212, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_42_1
  · intro x hx
    have h : profL.getD 43 [] = [(11, 0, 3511)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_43_11
  · intro x hx
    have h : profL.getD 44 [] = [(1, 3159, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_44_1
  · intro x hx
    have h : profL.getD 45 [] = [(1, 3879, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_45_1
  · intro x hx
    have h : profL.getD 46 [] = [(1, 3132, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_46_1
  · intro x hx
    have h : profL.getD 47 [] = [(1, 8154, 45)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_47_1
  · intro x hx
    have h : profL.getD 48 [] = [(1, 11664, 135)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_48_1
  · intro x hx
    have h : profL.getD 49 [] = [(1, 3861, 2)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_49_1
  · intro x hx
    have h : profL.getD 50 [] = [(1, 3483, 4)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_50_1
  · intro x hx
    have h : profL.getD 51 [] = [(1, 2187, 28)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_51_1
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx
    have h : profL.getD 54 [] = [(1, 4554, 5)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_54_1
  · intro x hx
    have h : profL.getD 55 [] = [(1, 3078, 9)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_55_1
  · intro x hx
    have h : profL.getD 56 [] = [(1, 3150, 1)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_56_1
  · intro x hx
    have h : profL.getD 57 [] = [(1, 3132, 3), (2, 3024, 15)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_57_1
    · exact prof_57_2
  · intro x hx
    have h : profL.getD 58 [] = [(1, 4176, 7)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_58_1
  · intro x hx
    have h : profL.getD 59 [] = [(1, 3024, 15)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_59_1
  · intro x hx
    have h : profL.getD 60 [] = [(1, 3501, 2), (3, 4500, 11)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_60_1
    · exact prof_60_3
  · intro x hx
    have h : profL.getD 61 [] = [(1, 4500, 11)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_61_1
  · intro x hx
    have h : profL.getD 62 [] = [(11, 25344, 695)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_62_11
  · intro x hx
    have h : profL.getD 63 [] = [(1, 3510, 1)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_63_1
  · intro x hx
    have h : profL.getD 64 [] = [(1, 5580, 11)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_64_1
  · intro x hx
    have h : profL.getD 65 [] = [(1, 5400, 31)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_65_1
  · intro x hx
    have h : profL.getD 66 [] = [(1, 3510, 1)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_66_1
  · intro x hx
    have h : profL.getD 67 [] = [(1, 4212, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_67_1
  · intro x hx
    have h : profL.getD 68 [] = [(1, 2430, 1)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_68_1
  · intro x hx
    have h : profL.getD 69 [] = [(1, 3870, 1)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_69_1
  · intro x hx
    have h : profL.getD 70 [] = [(1, 3159, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_70_1
  · intro x hx
    have h : profL.getD 71 [] = [(1, 3843, 4), (2, 4995, 36)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_71_1
    · exact prof_71_2
  · intro x hx
    have h : profL.getD 72 [] = [(1, 4995, 36)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_72_1
  · intro x hx
    have h : profL.getD 73 [] = [(1, 3492, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_73_1
  · intro x hx
    have h : profL.getD 74 [] = [(1, 3132, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_74_1
  · intro x hx
    have h : profL.getD 75 [] = [(1, 3843, 4), (2, 5211, 12)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_75_1
    · exact prof_75_2
  · intro x hx
    have h : profL.getD 76 [] = [(1, 3132, 3), (2, 3132, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_76_1
    · exact prof_76_2
  · intro x hx
    have h : profL.getD 77 [] = [(1, 2790, 1)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_77_1
  · intro x hx
    have h : profL.getD 78 [] = [(1, 4104, 15)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_78_1
  · intro x hx
    have h : profL.getD 79 [] = [(1, 4212, 3)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_79_1
  · intro x hx
    have h : profL.getD 80 [] = [(1, 4536, 7)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_80_1
  · intro x hx
    have h : profL.getD 81 [] = [(1, 4536, 7)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_81_1
  · intro x hx
    have h : profL.getD 82 [] = [(1, 5238, 9)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_82_1
  · intro x hx
    have h : profL.getD 83 [] = [(1, 5211, 12), (2, 4995, 36)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_83_1
    · exact prof_83_2
  · intro x hx
    have h : profL.getD 84 [] = [(1, 4158, 9)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_84_1
  · intro x hx
    have h : profL.getD 85 [] = [(1, 5346, 37)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_85_1
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx
    have h : profL.getD 88 [] = [(11, 0, 3511)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_88_11
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx; simp [profL, List.getD] at hx
  · intro x hx
    have h : profL.getD 92 [] = [(1, 4176, 7)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_92_1
  · intro x hx
    have h : profL.getD 93 [] = [(1, 3159, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_93_1
  · intro x hx
    have h : profL.getD 94 [] = [(1, 3159, 0)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_94_1
  · intro x hx
    have h : profL.getD 95 [] = [(1, 3150, 1)] := rfl
    rw [h] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact prof_95_1
  · intro x hx
    have h : profL.getD 96 [] = [(1, 3132, 3), (2, 3024, 15)] := rfl
    rw [h] at hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prof_96_1
    · exact prof_96_2

/-- Any two distinct classes of equal order are either a partner pair or are separated by a tabulated label profile. -/
theorem sep_table : ∀ j k : Fin 97, j < k → ordv j = ordv k → (j.val, k.val) ∈ partnerPairs ∨
    ∃ x ∈ profL.getD j [], ∃ y ∈ profL.getD k [], x.1 = y.1 ∧ (x.2.1 ≠ y.2.1 ∨ x.2.2 ≠ y.2.2) := by
  decide +kernel

/-- the equal-order pairs are separated by label counts, except the `partnerPairs` -/
theorem hpair_of_search (hsearch : ∀ j k : Fin 97, j < k → (j.val, k.val) ∈ partnerPairs → PairAt j k) :
    ∀ j k : Fin 97, j < k → ordv j = ordv k → PairAt j k := by
  intro j k hjk ho
  rcases sep_table j k hjk ho with h | ⟨x, hx, y, hy, hxy, hne⟩
  · exact hsearch j k hjk h
  · obtain ⟨hj1, hj2⟩ := prof_ok j x hx
    obtain ⟨hk1, hk2⟩ := prof_ok k y hy
    refine Or.inr (Or.inl ?_)
    rw [← hxy] at hk1 hk2
    rcases hne with h | h
    · exact ⟨x.1, 1, by rw [hj1, hk1]; exact h⟩
    · exact ⟨x.1, 2, by rw [hj2, hk2]; exact h⟩

end CFSG.LeanEval.Ore.Fi23S.Asm
