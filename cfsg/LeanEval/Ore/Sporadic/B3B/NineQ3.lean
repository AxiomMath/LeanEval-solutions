module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineQ3Chk0
public import LeanEval.Ore.Sporadic.B3B.NineQ3Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B3B

theorem gpQ3_rep0 : RepS [[0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0]] (wordS [2, 3, 2, 1, 2, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 1]) := by
  rw [← (show evalW idD [2, 3, 2, 1, 2, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 1] = [[0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0]] by decide +kernel)]; exact RepS_word _

theorem gpQ3_rep1 : RepS [[0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 2, 0, 0, 0, 2, 0], [0, 2, 0, 0, 0, 2, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 2], [0, 0, 2, 0, 0, 0, 1, 0], [0, 2, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 2, 0, 0, 0]] (wordS [2, 1, 0, 3, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 3, 0]) := by
  rw [← (show evalW idD [2, 1, 0, 3, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 3, 0] = [[0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 2, 0, 0, 0, 2, 0], [0, 2, 0, 0, 0, 2, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 2], [0, 0, 2, 0, 0, 0, 1, 0], [0, 2, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 2, 0, 0, 0]] by decide +kernel)]; exact RepS_word _

theorem gpQ3_rep2 : RepS [[2, 2, 2, 0, 0, 1, 2, 2], [1, 2, 0, 2, 2, 0, 1, 2], [1, 0, 2, 1, 1, 2, 0, 2], [0, 1, 2, 2, 1, 1, 1, 0], [0, 1, 2, 1, 2, 1, 1, 0], [2, 0, 2, 2, 2, 2, 0, 1], [1, 1, 0, 2, 2, 0, 2, 2], [2, 1, 1, 0, 0, 2, 1, 2]] (wordS [0, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 3, 2, 2, 3, 3, 2, 2, 1, 0, 1, 1, 0, 1, 0, 0]) := by
  rw [← (show evalW idD [0, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 3, 2, 2, 3, 3, 2, 2, 1, 0, 1, 1, 0, 1, 0, 0] = [[2, 2, 2, 0, 0, 1, 2, 2], [1, 2, 0, 2, 2, 0, 1, 2], [1, 0, 2, 1, 1, 2, 0, 2], [0, 1, 2, 2, 1, 1, 1, 0], [0, 1, 2, 1, 2, 1, 1, 0], [2, 0, 2, 2, 2, 2, 0, 1], [1, 1, 0, 2, 2, 0, 2, 2], [2, 1, 1, 0, 0, 2, 1, 2]] by decide +kernel)]; exact RepS_word _

theorem gpQ3_all : ∀ p ∈ gpQ3, RepS p.1 p.2 := by
  intro p hp
  simp only [gpQ3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact gpQ3_rep0
  · exact gpQ3_rep1
  · exact gpQ3_rep2

theorem Q3_full : ∀ i < NQ3, chkFull (msCay gpQ3) treeQ3 NQ3 RcQ3 RiQ3 i = true := by
  intro i hi
  exact chkRange_spec Q3_chk0 i (by omega) hi

theorem Q3_card :
    Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpQ3, p.2 = g}) = NQ3 ∧
      ∀ z ∈ Subgroup.closure {g : S | ∃ p ∈ gpQ3, p.2 = g}, ∃ i < NQ3, RepS (certX treeQ3 i) z :=
  card_closure_of_cert gpQ3 gpQ3_all treeQ3 NQ3 RiQ3 (by decide) RcQ3 (by decide +kernel) Q3_full

end CFSG.LeanEval.Ore.B3B
