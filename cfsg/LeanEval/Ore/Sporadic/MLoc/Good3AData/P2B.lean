module

public import LeanEval.Ore.Sporadic.MLoc.Good3AData.Defs
import LeanEval.Ore.Sporadic.MLoc.Good3AData.P2BFix1
import LeanEval.Ore.Sporadic.MLoc.Good3AData.P2BFix2
import LeanEval.Ore.Sporadic.MLoc.Good3AData.P2BFix3
import LeanEval.Ore.Sporadic.MLoc.Good3AData.P2BFix4

/-!
# Good3A P2B: fixed points of the half-order powers (kernel-checked with `Fi24D.fix_pow`)
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

open CFSG.LeanEval.Ore.Fi24D

/-- **P2B data.** For every class in `p2bL`, `rep i ^ (ordT i / 2)` has 504 fixed points. -/
theorem p2b_all : ∀ i ∈ p2bL, P2BAt i := by
  intro i hi
  simp only [p2bL, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2b_2
  · exact p2b_8
  · exact p2b_10
  · exact p2b_13
  · exact p2b_15
  · exact p2b_16
  · exact p2b_19
  · exact p2b_20
  · exact p2b_21
  · exact p2b_22
  · exact p2b_25
  · exact p2b_26
  · exact p2b_27
  · exact p2b_35
  · exact p2b_37
  · exact p2b_38
  · exact p2b_39
  · exact p2b_41
  · exact p2b_42
  · exact p2b_44
  · exact p2b_45
  · exact p2b_46
  · exact p2b_47
  · exact p2b_49
  · exact p2b_52
  · exact p2b_56
  · exact p2b_58
  · exact p2b_60
  · exact p2b_62
  · exact p2b_64
  · exact p2b_65
  · exact p2b_67
  · exact p2b_75
  · exact p2b_76
  · exact p2b_77
  · exact p2b_78
  · exact p2b_79
  · exact p2b_80
  · exact p2b_81
  · exact p2b_90
  · exact p2b_94
  · exact p2b_95
  · exact p2b_96
  · exact p2b_103
  · exact p2b_104

end CFSG.LeanEval.Ore.M.Good3AData
