module

public import LeanEval.Ore.Sporadic.MLoc.Good3AData.C2B1
public import LeanEval.Ore.Sporadic.MLoc.Good3AData.C2B2
public import LeanEval.Ore.Sporadic.MLoc.Good3AData.C2B3

/-!
# Good3A C2B data: all classes of `c2bL`
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

/-- **C2B data.** Every class in `c2bL` commutes with a conjugate of `rep 2`. -/
theorem c2b_all : ∀ i ∈ c2bL, C2BAt i := by
  simp only [c2bL, List.forall_mem_cons, List.forall_mem_nil, and_true]
  exact
    ⟨c2b_0, c2b_1, c2b_3, c2b_4, c2b_5, c2b_6, c2b_7, c2b_9, c2b_11, c2b_12, c2b_14, c2b_17, c2b_18,
      c2b_24, c2b_28, c2b_30, c2b_32, c2b_33, c2b_34, c2b_40, c2b_43, c2b_48, c2b_55, c2b_59,
      c2b_63, c2b_66, c2b_70, c2b_71, by simp⟩

end CFSG.LeanEval.Ore.M.Good3AData
