module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineH3Chk0
public import LeanEval.Ore.Sporadic.B3B.NineH3Chk1
public import LeanEval.Ore.Sporadic.B3B.NineH3Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B3B

theorem gpH3_rep0 : RepS [[2, 1, 0, 2, 1, 0, 1, 2], [0, 2, 2, 2, 2, 2, 1, 0], [2, 0, 2, 1, 2, 1, 0, 2], [1, 1, 2, 0, 0, 2, 2, 2], [2, 2, 2, 0, 0, 1, 2, 2], [1, 0, 2, 1, 1, 2, 0, 2], [0, 2, 1, 1, 2, 2, 2, 0], [2, 1, 0, 1, 1, 0, 2, 1]] (wordS [0, 1, 2, 2, 3, 0, 0, 0, 3, 3, 0, 3, 3, 3, 2, 3, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 0, 3, 2, 3, 0, 3, 0, 3, 0, 1, 1]) := by
  rw [← (show evalW idD [0, 1, 2, 2, 3, 0, 0, 0, 3, 3, 0, 3, 3, 3, 2, 3, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 0, 3, 2, 3, 0, 3, 0, 3, 0, 1, 1] = [[2, 1, 0, 2, 1, 0, 1, 2], [0, 2, 2, 2, 2, 2, 1, 0], [2, 0, 2, 1, 2, 1, 0, 2], [1, 1, 2, 0, 0, 2, 2, 2], [2, 2, 2, 0, 0, 1, 2, 2], [1, 0, 2, 1, 1, 2, 0, 2], [0, 2, 1, 1, 2, 2, 2, 0], [2, 1, 0, 1, 1, 0, 2, 1]] by decide +kernel)]; exact RepS_word _

theorem gpH3_rep1 : RepS [[0, 0, 0, 2, 0, 0, 0, 2], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 2, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [2, 0, 0, 0, 2, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]] (wordS [0, 3, 3, 0, 3, 0, 3, 2, 3, 2, 3, 2, 1, 0, 3, 0, 1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 3, 2, 3, 0, 3, 0, 3, 0, 1, 1]) := by
  rw [← (show evalW idD [0, 3, 3, 0, 3, 0, 3, 2, 3, 2, 3, 2, 1, 0, 3, 0, 1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 3, 2, 3, 0, 3, 0, 3, 0, 1, 1] = [[0, 0, 0, 2, 0, 0, 0, 2], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 2, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [2, 0, 0, 0, 2, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]] by decide +kernel)]; exact RepS_word _

theorem gpH3_rep2 : RepS [[0, 1, 2, 2, 2, 0, 2, 1], [1, 2, 1, 0, 2, 2, 0, 1], [1, 0, 1, 1, 0, 2, 2, 1], [1, 2, 0, 1, 1, 1, 1, 0], [1, 1, 1, 0, 2, 1, 0, 2], [0, 1, 1, 2, 1, 0, 1, 1], [1, 1, 0, 2, 1, 2, 1, 0], [2, 0, 2, 1, 0, 2, 1, 1]] (wordS [1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2, 2, 1, 0, 1, 1, 0, 1, 0, 3, 0, 3, 2, 2, 3, 2, 3, 2]) := by
  rw [← (show evalW idD [1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2, 2, 1, 0, 1, 1, 0, 1, 0, 3, 0, 3, 2, 2, 3, 2, 3, 2] = [[0, 1, 2, 2, 2, 0, 2, 1], [1, 2, 1, 0, 2, 2, 0, 1], [1, 0, 1, 1, 0, 2, 2, 1], [1, 2, 0, 1, 1, 1, 1, 0], [1, 1, 1, 0, 2, 1, 0, 2], [0, 1, 1, 2, 1, 0, 1, 1], [1, 1, 0, 2, 1, 2, 1, 0], [2, 0, 2, 1, 0, 2, 1, 1]] by decide +kernel)]; exact RepS_word _

theorem gpH3_all : ∀ p ∈ gpH3, RepS p.1 p.2 := by
  intro p hp
  simp only [gpH3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact gpH3_rep0
  · exact gpH3_rep1
  · exact gpH3_rep2

theorem H3_full : ∀ i < NH3, chkFull (msCay gpH3) treeH3 NH3 RcH3 RiH3 i = true := by
  intro i hi
  exact chkRange_spec (chkRange_append (by omega) (by omega) H3_chk0 H3_chk1) i (by omega) hi

theorem H3_card :
    Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpH3, p.2 = g}) = NH3 ∧
      ∀ z ∈ Subgroup.closure {g : S | ∃ p ∈ gpH3, p.2 = g}, ∃ i < NH3, RepS (certX treeH3 i) z :=
  card_closure_of_cert gpH3 gpH3_all treeH3 NH3 RiH3 (by decide) RcH3 (by decide +kernel) H3_full

end CFSG.LeanEval.Ore.B3B
