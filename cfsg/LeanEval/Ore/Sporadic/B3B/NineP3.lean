module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineP3Chk0
public import LeanEval.Ore.Sporadic.B3B.NineP3Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B3B

theorem gpP3_rep0 : RepS [[2, 2, 2, 2, 2, 2, 2, 2], [2, 1, 2, 1, 2, 1, 2, 1], [0, 0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 0, 1, 1, 2, 2], [0, 0, 0, 0, 2, 2, 2, 2], [0, 0, 0, 0, 2, 1, 2, 1], [2, 1, 1, 2, 2, 1, 1, 2], [2, 2, 1, 1, 2, 2, 1, 1]] (wordS [1, 0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 2, 2, 1]) := by
  rw [← (show evalW idD [1, 0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 2, 2, 1] = [[2, 2, 2, 2, 2, 2, 2, 2], [2, 1, 2, 1, 2, 1, 2, 1], [0, 0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 0, 1, 1, 2, 2], [0, 0, 0, 0, 2, 2, 2, 2], [0, 0, 0, 0, 2, 1, 2, 1], [2, 1, 1, 2, 2, 1, 1, 2], [2, 2, 1, 1, 2, 2, 1, 1]] by decide +kernel)]; exact RepS_word _

theorem gpP3_rep1 : RepS [[0, 1, 1, 2, 2, 1, 0, 1], [2, 2, 1, 0, 1, 0, 1, 1], [1, 2, 0, 2, 0, 1, 1, 2], [2, 0, 2, 2, 2, 2, 1, 0], [1, 1, 0, 1, 0, 2, 1, 1], [1, 0, 1, 2, 1, 2, 2, 0], [0, 1, 2, 2, 1, 1, 0, 1], [2, 1, 1, 0, 1, 0, 1, 2]] (wordS [1, 2, 3, 3, 2, 2, 2, 1, 2, 3, 3, 0, 0]) := by
  rw [← (show evalW idD [1, 2, 3, 3, 2, 2, 2, 1, 2, 3, 3, 0, 0] = [[0, 1, 1, 2, 2, 1, 0, 1], [2, 2, 1, 0, 1, 0, 1, 1], [1, 2, 0, 2, 0, 1, 1, 2], [2, 0, 2, 2, 2, 2, 1, 0], [1, 1, 0, 1, 0, 2, 1, 1], [1, 0, 1, 2, 1, 2, 2, 0], [0, 1, 2, 2, 1, 1, 0, 1], [2, 1, 1, 0, 1, 0, 1, 2]] by decide +kernel)]; exact RepS_word _

theorem gpP3_rep2 : RepS [[1, 0, 0, 0, 1, 0, 1, 0], [0, 1, 0, 2, 0, 2, 0, 0], [0, 0, 1, 0, 1, 0, 1, 0], [0, 2, 0, 1, 0, 0, 0, 2], [2, 0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 1], [1, 0, 2, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 1, 0, 1]] (wordS [3, 2, 2, 3, 2, 2, 1, 2, 1, 1, 0, 3, 2, 3, 0, 0, 3, 0]) := by
  rw [← (show evalW idD [3, 2, 2, 3, 2, 2, 1, 2, 1, 1, 0, 3, 2, 3, 0, 0, 3, 0] = [[1, 0, 0, 0, 1, 0, 1, 0], [0, 1, 0, 2, 0, 2, 0, 0], [0, 0, 1, 0, 1, 0, 1, 0], [0, 2, 0, 1, 0, 0, 0, 2], [2, 0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 1], [1, 0, 2, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 1, 0, 1]] by decide +kernel)]; exact RepS_word _

theorem gpP3_rep3 : RepS [[1, 0, 0, 2, 1, 0, 0, 0], [0, 1, 0, 0, 0, 2, 1, 0], [0, 0, 1, 0, 0, 1, 2, 0], [2, 0, 0, 1, 0, 0, 0, 1], [2, 0, 0, 0, 1, 0, 0, 1], [0, 1, 1, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0, 1, 0], [0, 0, 0, 2, 1, 0, 0, 1]] (wordS [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 2, 3, 2, 2, 1, 2, 3, 2, 1, 1, 0, 0, 1, 0, 3, 2, 3, 3]) := by
  rw [← (show evalW idD [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 2, 3, 2, 2, 1, 2, 3, 2, 1, 1, 0, 0, 1, 0, 3, 2, 3, 3] = [[1, 0, 0, 2, 1, 0, 0, 0], [0, 1, 0, 0, 0, 2, 1, 0], [0, 0, 1, 0, 0, 1, 2, 0], [2, 0, 0, 1, 0, 0, 0, 1], [2, 0, 0, 0, 1, 0, 0, 1], [0, 1, 1, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0, 1, 0], [0, 0, 0, 2, 1, 0, 0, 1]] by decide +kernel)]; exact RepS_word _

theorem gpP3_all : ∀ p ∈ gpP3, RepS p.1 p.2 := by
  intro p hp
  simp only [gpP3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact gpP3_rep0
  · exact gpP3_rep1
  · exact gpP3_rep2
  · exact gpP3_rep3

theorem P3_full : ∀ i < NP3, chkFull (msCay gpP3) treeP3 NP3 RcP3 RiP3 i = true := by
  intro i hi
  exact chkRange_spec P3_chk0 i (by omega) hi

theorem P3_card :
    Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpP3, p.2 = g}) = NP3 ∧
      ∀ z ∈ Subgroup.closure {g : S | ∃ p ∈ gpP3, p.2 = g}, ∃ i < NP3, RepS (certX treeP3 i) z :=
  card_closure_of_cert gpP3 gpP3_all treeP3 NP3 RiP3 (by decide) RcP3 (by decide +kernel) P3_full

end CFSG.LeanEval.Ore.B3B
