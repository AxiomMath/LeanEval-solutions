module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineH0Chk0
public import LeanEval.Ore.Sporadic.B3B.NineH0Chk1
public import LeanEval.Ore.Sporadic.B3B.NineH0Chk2
public import LeanEval.Ore.Sporadic.B3B.NineH0Chk3
public import LeanEval.Ore.Sporadic.B3B.NineH0Chk4
public import LeanEval.Ore.Sporadic.B3B.NineH0Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B3B

theorem gpH0_rep0 : RepS [[1, 1, 2, 2, 1, 0, 0, 2], [0, 1, 1, 0, 1, 2, 2, 1], [2, 0, 0, 1, 1, 1, 2, 2], [1, 2, 2, 1, 0, 2, 2, 0], [2, 1, 2, 1, 0, 1, 2, 0], [2, 0, 0, 2, 1, 1, 1, 1], [0, 2, 1, 0, 2, 1, 2, 1], [1, 1, 1, 1, 1, 0, 0, 1]] (wordS [1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 2, 1, 2, 1, 0, 1, 2, 2, 1, 0, 0, 0, 3]) := by
  rw [← (show evalW idD [1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2, 3, 2, 1, 2, 1, 0, 1, 2, 2, 1, 0, 0, 0, 3] = [[1, 1, 2, 2, 1, 0, 0, 2], [0, 1, 1, 0, 1, 2, 2, 1], [2, 0, 0, 1, 1, 1, 2, 2], [1, 2, 2, 1, 0, 2, 2, 0], [2, 1, 2, 1, 0, 1, 2, 0], [2, 0, 0, 2, 1, 1, 1, 1], [0, 2, 1, 0, 2, 1, 2, 1], [1, 1, 1, 1, 1, 0, 0, 1]] by decide +kernel)]; exact RepS_word _

theorem gpH0_rep1 : RepS [[0, 0, 2, 1, 0, 0, 2, 1], [1, 1, 0, 0, 2, 2, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1], [2, 1, 0, 0, 1, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 2, 0, 0]] (wordS [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 2, 1, 0, 3, 2, 2, 3, 2, 2, 3]) := by
  rw [← (show evalW idD [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 2, 1, 0, 3, 2, 2, 3, 2, 2, 3] = [[0, 0, 2, 1, 0, 0, 2, 1], [1, 1, 0, 0, 2, 2, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1], [2, 1, 0, 0, 1, 2, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 2, 0, 0]] by decide +kernel)]; exact RepS_word _

theorem gpH0_rep2 : RepS [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 2, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 2, 0, 0, 0, 2, 0]] (wordS [1, 0, 3, 2, 2, 2, 2, 1, 0, 3, 0]) := by
  rw [← (show evalW idD [1, 0, 3, 2, 2, 2, 2, 1, 0, 3, 0] = [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 2, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 2, 0, 0, 0, 2, 0]] by decide +kernel)]; exact RepS_word _

theorem gpH0_all : ∀ p ∈ gpH0, RepS p.1 p.2 := by
  intro p hp
  simp only [gpH0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact gpH0_rep0
  · exact gpH0_rep1
  · exact gpH0_rep2

theorem H0_full : ∀ i < NH0, chkFull (msCay gpH0) treeH0 NH0 RcH0 RiH0 i = true := by
  intro i hi
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) H0_chk0 H0_chk1) H0_chk2) H0_chk3) H0_chk4) i (by omega) hi

theorem H0_card :
    Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpH0, p.2 = g}) = NH0 ∧
      ∀ z ∈ Subgroup.closure {g : S | ∃ p ∈ gpH0, p.2 = g}, ∃ i < NH0, RepS (certX treeH0 i) z :=
  card_closure_of_cert gpH0 gpH0_all treeH0 NH0 RiH0 (by decide) RcH0 (by decide +kernel) H0_full

end CFSG.LeanEval.Ore.B3B
