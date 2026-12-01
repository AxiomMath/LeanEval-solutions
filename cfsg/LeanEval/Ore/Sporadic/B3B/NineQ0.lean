module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineQ0Chk0
public import LeanEval.Ore.Sporadic.B3B.NineQ0Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B3B

theorem gpQ0_rep0 : RepS [[2, 2, 0, 1, 2, 0, 1, 2], [2, 2, 2, 0, 0, 2, 1, 2], [1, 2, 1, 0, 0, 2, 2, 2], [1, 2, 0, 1, 1, 0, 2, 2], [1, 2, 2, 0, 0, 2, 1, 1], [2, 1, 0, 1, 2, 0, 2, 2], [1, 1, 0, 1, 1, 0, 1, 2], [2, 2, 1, 0, 0, 2, 2, 1]] (wordS [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 1, 1, 2, 1, 2, 2, 1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2]) := by
  rw [← (show evalW idD [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 1, 1, 2, 1, 2, 2, 1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2] = [[2, 2, 0, 1, 2, 0, 1, 2], [2, 2, 2, 0, 0, 2, 1, 2], [1, 2, 1, 0, 0, 2, 2, 2], [1, 2, 0, 1, 1, 0, 2, 2], [1, 2, 2, 0, 0, 2, 1, 1], [2, 1, 0, 1, 2, 0, 2, 2], [1, 1, 0, 1, 1, 0, 1, 2], [2, 2, 1, 0, 0, 2, 2, 1]] by decide +kernel)]; exact RepS_word _

theorem gpQ0_rep1 : RepS [[2, 0, 1, 2, 1, 2, 0, 2], [0, 2, 1, 2, 2, 1, 1, 0], [1, 0, 1, 1, 2, 2, 0, 1], [0, 2, 1, 1, 1, 1, 1, 0], [2, 1, 2, 0, 0, 1, 1, 2], [1, 2, 0, 1, 1, 0, 1, 2], [1, 1, 2, 0, 0, 1, 1, 1], [2, 2, 0, 2, 2, 0, 1, 1]] (wordS [2, 2, 3, 2, 2, 2, 1, 0, 3, 2, 3, 3, 2, 3, 0, 3, 0, 3]) := by
  rw [← (show evalW idD [2, 2, 3, 2, 2, 2, 1, 0, 3, 2, 3, 3, 2, 3, 0, 3, 0, 3] = [[2, 0, 1, 2, 1, 2, 0, 2], [0, 2, 1, 2, 2, 1, 1, 0], [1, 0, 1, 1, 2, 2, 0, 1], [0, 2, 1, 1, 1, 1, 1, 0], [2, 1, 2, 0, 0, 1, 1, 2], [1, 2, 0, 1, 1, 0, 1, 2], [1, 1, 2, 0, 0, 1, 1, 1], [2, 2, 0, 2, 2, 0, 1, 1]] by decide +kernel)]; exact RepS_word _

theorem gpQ0_rep2 : RepS [[2, 2, 2, 2, 0, 0, 2, 2], [2, 2, 1, 1, 0, 0, 1, 1], [1, 2, 2, 1, 1, 2, 0, 0], [1, 2, 1, 2, 1, 2, 0, 0], [0, 0, 2, 2, 2, 2, 1, 1], [0, 0, 1, 1, 2, 2, 2, 2], [1, 2, 0, 0, 2, 1, 2, 1], [1, 2, 0, 0, 2, 1, 1, 2]] (wordS [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 2, 1, 2, 3, 2, 2, 3, 0, 1, 2, 1, 2, 3, 3, 0, 0, 1, 2]) := by
  rw [← (show evalW idD [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 2, 1, 2, 3, 2, 2, 3, 0, 1, 2, 1, 2, 3, 3, 0, 0, 1, 2] = [[2, 2, 2, 2, 0, 0, 2, 2], [2, 2, 1, 1, 0, 0, 1, 1], [1, 2, 2, 1, 1, 2, 0, 0], [1, 2, 1, 2, 1, 2, 0, 0], [0, 0, 2, 2, 2, 2, 1, 1], [0, 0, 1, 1, 2, 2, 2, 2], [1, 2, 0, 0, 2, 1, 2, 1], [1, 2, 0, 0, 2, 1, 1, 2]] by decide +kernel)]; exact RepS_word _

theorem gpQ0_all : ∀ p ∈ gpQ0, RepS p.1 p.2 := by
  intro p hp
  simp only [gpQ0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact gpQ0_rep0
  · exact gpQ0_rep1
  · exact gpQ0_rep2

theorem Q0_full : ∀ i < NQ0, chkFull (msCay gpQ0) treeQ0 NQ0 RcQ0 RiQ0 i = true := by
  intro i hi
  exact chkRange_spec Q0_chk0 i (by omega) hi

theorem Q0_card :
    Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g}) = NQ0 ∧
      ∀ z ∈ Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g}, ∃ i < NQ0, RepS (certX treeQ0 i) z :=
  card_closure_of_cert gpQ0 gpQ0_all treeQ0 NQ0 RiQ0 (by decide) RcQ0 (by decide +kernel) Q0_full

end CFSG.LeanEval.Ore.B3B
