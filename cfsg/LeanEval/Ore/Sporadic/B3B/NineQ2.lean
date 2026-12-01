module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineQ2Chk0
public import LeanEval.Ore.Sporadic.B3B.NineQ2Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B3B

theorem gpQ2_rep0 : RepS [[2, 0, 1, 1, 0, 2, 2, 1], [0, 2, 2, 1, 1, 0, 2, 2], [2, 1, 2, 0, 1, 1, 0, 1], [2, 2, 0, 2, 2, 1, 2, 0], [0, 1, 2, 1, 2, 0, 2, 2], [2, 0, 2, 2, 0, 2, 1, 2], [1, 1, 0, 2, 1, 2, 2, 0], [2, 1, 1, 0, 1, 1, 0, 2]] (wordS [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 3, 2, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1]) := by
  rw [← (show evalW idD [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 3, 2, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1] = [[2, 0, 1, 1, 0, 2, 2, 1], [0, 2, 2, 1, 1, 0, 2, 2], [2, 1, 2, 0, 1, 1, 0, 1], [2, 2, 0, 2, 2, 1, 2, 0], [0, 1, 2, 1, 2, 0, 2, 2], [2, 0, 2, 2, 0, 2, 1, 2], [1, 1, 0, 2, 1, 2, 2, 0], [2, 1, 1, 0, 1, 1, 0, 2]] by decide +kernel)]; exact RepS_word _

theorem gpQ2_rep1 : RepS [[1, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 1]] (wordS [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, 3, 0, 3, 2, 3]) := by
  rw [← (show evalW idD [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, 3, 0, 3, 2, 3] = [[1, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 1]] by decide +kernel)]; exact RepS_word _

theorem gpQ2_rep2 : RepS [[2, 2, 2, 0, 0, 2, 1, 1], [1, 2, 0, 2, 1, 0, 2, 1], [1, 0, 2, 1, 2, 1, 0, 1], [0, 1, 2, 2, 2, 2, 2, 0], [0, 2, 1, 2, 2, 1, 1, 0], [1, 0, 1, 1, 2, 2, 0, 1], [2, 2, 0, 1, 2, 0, 2, 2], [1, 2, 2, 0, 0, 2, 1, 2]] (wordS [1, 0, 3, 3, 3, 2, 3, 2, 2, 3, 0, 1, 1, 0, 0, 3, 0, 3, 2, 3, 0]) := by
  rw [← (show evalW idD [1, 0, 3, 3, 3, 2, 3, 2, 2, 3, 0, 1, 1, 0, 0, 3, 0, 3, 2, 3, 0] = [[2, 2, 2, 0, 0, 2, 1, 1], [1, 2, 0, 2, 1, 0, 2, 1], [1, 0, 2, 1, 2, 1, 0, 1], [0, 1, 2, 2, 2, 2, 2, 0], [0, 2, 1, 2, 2, 1, 1, 0], [1, 0, 1, 1, 2, 2, 0, 1], [2, 2, 0, 1, 2, 0, 2, 2], [1, 2, 2, 0, 0, 2, 1, 2]] by decide +kernel)]; exact RepS_word _

theorem gpQ2_all : ∀ p ∈ gpQ2, RepS p.1 p.2 := by
  intro p hp
  simp only [gpQ2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact gpQ2_rep0
  · exact gpQ2_rep1
  · exact gpQ2_rep2

theorem Q2_full : ∀ i < NQ2, chkFull (msCay gpQ2) treeQ2 NQ2 RcQ2 RiQ2 i = true := by
  intro i hi
  exact chkRange_spec Q2_chk0 i (by omega) hi

theorem Q2_card :
    Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpQ2, p.2 = g}) = NQ2 ∧
      ∀ z ∈ Subgroup.closure {g : S | ∃ p ∈ gpQ2, p.2 = g}, ∃ i < NQ2, RepS (certX treeQ2 i) z :=
  card_closure_of_cert gpQ2 gpQ2_all treeQ2 NQ2 RiQ2 (by decide) RcQ2 (by decide +kernel) Q2_full

end CFSG.LeanEval.Ore.B3B
