module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineH2Chk0
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk1
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk2
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk3
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk4
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk5
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk6
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk7
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk8
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk9
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk10
public import LeanEval.Ore.Sporadic.B3B.NineH2Chk11
public import LeanEval.Ore.Sporadic.B3B.NineH2Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B3B

theorem gpH2_rep0 : RepS [[1, 0, 0, 2, 0, 0, 0, 1], [0, 0, 2, 0, 0, 2, 2, 0], [0, 0, 2, 0, 0, 1, 2, 0], [1, 0, 0, 1, 0, 0, 0, 2], [2, 0, 0, 0, 2, 0, 0, 1], [0, 2, 2, 0, 0, 1, 0, 0], [0, 1, 2, 0, 0, 2, 0, 0], [2, 0, 0, 0, 2, 0, 0, 2]] (wordS [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1, 0, 3, 3, 2, 2, 2]) := by
  rw [← (show evalW idD [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 0, 3, 0, 0, 0, 0, 1, 0, 3, 3, 2, 2, 2] = [[1, 0, 0, 2, 0, 0, 0, 1], [0, 0, 2, 0, 0, 2, 2, 0], [0, 0, 2, 0, 0, 1, 2, 0], [1, 0, 0, 1, 0, 0, 0, 2], [2, 0, 0, 0, 2, 0, 0, 1], [0, 2, 2, 0, 0, 1, 0, 0], [0, 1, 2, 0, 0, 2, 0, 0], [2, 0, 0, 0, 2, 0, 0, 2]] by decide +kernel)]; exact RepS_word _

theorem gpH2_rep1 : RepS [[0, 0, 1, 0, 0, 2, 1, 0], [2, 0, 0, 0, 2, 0, 0, 1], [2, 0, 0, 0, 2, 0, 0, 2], [0, 0, 2, 0, 0, 2, 2, 0], [0, 2, 1, 0, 0, 1, 0, 0], [2, 0, 0, 1, 0, 0, 0, 2], [2, 0, 0, 2, 0, 0, 0, 1], [0, 2, 2, 0, 0, 1, 0, 0]] (wordS [3, 3, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 0, 1, 2, 2, 3, 3, 3, 2, 3, 2, 2, 2, 2]) := by
  rw [← (show evalW idD [3, 3, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 0, 1, 2, 2, 3, 3, 3, 2, 3, 2, 2, 2, 2] = [[0, 0, 1, 0, 0, 2, 1, 0], [2, 0, 0, 0, 2, 0, 0, 1], [2, 0, 0, 0, 2, 0, 0, 2], [0, 0, 2, 0, 0, 2, 2, 0], [0, 2, 1, 0, 0, 1, 0, 0], [2, 0, 0, 1, 0, 0, 0, 2], [2, 0, 0, 2, 0, 0, 0, 1], [0, 2, 2, 0, 0, 1, 0, 0]] by decide +kernel)]; exact RepS_word _

theorem gpH2_rep2 : RepS [[2, 1, 2, 0, 1, 0, 2, 2], [1, 0, 2, 2, 1, 2, 1, 0], [0, 1, 2, 2, 2, 1, 0, 1], [2, 1, 0, 1, 0, 2, 1, 1], [0, 1, 1, 1, 2, 1, 0, 2], [2, 1, 0, 2, 0, 2, 2, 2], [1, 2, 2, 0, 2, 0, 2, 2], [2, 0, 2, 2, 2, 1, 1, 0]] (wordS [0, 0, 1, 0, 1, 1, 1, 2, 1, 2, 3, 2, 1, 0, 0, 0, 3, 2, 3, 2, 2]) := by
  rw [← (show evalW idD [0, 0, 1, 0, 1, 1, 1, 2, 1, 2, 3, 2, 1, 0, 0, 0, 3, 2, 3, 2, 2] = [[2, 1, 2, 0, 1, 0, 2, 2], [1, 0, 2, 2, 1, 2, 1, 0], [0, 1, 2, 2, 2, 1, 0, 1], [2, 1, 0, 1, 0, 2, 1, 1], [0, 1, 1, 1, 2, 1, 0, 2], [2, 1, 0, 2, 0, 2, 2, 2], [1, 2, 2, 0, 2, 0, 2, 2], [2, 0, 2, 2, 2, 1, 1, 0]] by decide +kernel)]; exact RepS_word _

theorem gpH2_rep3 : RepS [[2, 1, 2, 0, 0, 2, 2, 1], [2, 0, 2, 1, 2, 1, 0, 2], [0, 2, 1, 2, 1, 2, 2, 0], [1, 2, 0, 2, 2, 0, 1, 2], [1, 1, 0, 2, 2, 0, 2, 2], [0, 2, 1, 1, 2, 2, 2, 0], [2, 0, 1, 1, 2, 2, 0, 2], [1, 1, 2, 0, 0, 2, 2, 2]] (wordS [3, 2, 2, 1, 1, 0, 1, 0, 3, 0, 3, 0, 1, 1, 2, 2, 2, 1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2]) := by
  rw [← (show evalW idD [3, 2, 2, 1, 1, 0, 1, 0, 3, 0, 3, 0, 1, 1, 2, 2, 2, 1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2] = [[2, 1, 2, 0, 0, 2, 2, 1], [2, 0, 2, 1, 2, 1, 0, 2], [0, 2, 1, 2, 1, 2, 2, 0], [1, 2, 0, 2, 2, 0, 1, 2], [1, 1, 0, 2, 2, 0, 2, 2], [0, 2, 1, 1, 2, 2, 2, 0], [2, 0, 1, 1, 2, 2, 0, 2], [1, 1, 2, 0, 0, 2, 2, 2]] by decide +kernel)]; exact RepS_word _

theorem gpH2_rep4 : RepS [[2, 1, 2, 2, 0, 0, 2, 2], [1, 2, 2, 2, 0, 0, 2, 2], [2, 2, 0, 0, 1, 1, 1, 2], [1, 1, 0, 0, 2, 2, 1, 2], [2, 1, 1, 1, 2, 1, 0, 0], [1, 2, 1, 1, 1, 2, 0, 0], [0, 0, 2, 1, 2, 2, 1, 2], [0, 0, 2, 1, 1, 1, 1, 2]] (wordS [0, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 3, 2, 3, 2, 1, 2, 2, 2, 1, 0, 1, 1, 1, 1, 2, 1, 1]) := by
  rw [← (show evalW idD [0, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 3, 2, 3, 2, 1, 2, 2, 2, 1, 0, 1, 1, 1, 1, 2, 1, 1] = [[2, 1, 2, 2, 0, 0, 2, 2], [1, 2, 2, 2, 0, 0, 2, 2], [2, 2, 0, 0, 1, 1, 1, 2], [1, 1, 0, 0, 2, 2, 1, 2], [2, 1, 1, 1, 2, 1, 0, 0], [1, 2, 1, 1, 1, 2, 0, 0], [0, 0, 2, 1, 2, 2, 1, 2], [0, 0, 2, 1, 1, 1, 1, 2]] by decide +kernel)]; exact RepS_word _

theorem gpH2_all : ∀ p ∈ gpH2, RepS p.1 p.2 := by
  intro p hp
  simp only [gpH2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact gpH2_rep0
  · exact gpH2_rep1
  · exact gpH2_rep2
  · exact gpH2_rep3
  · exact gpH2_rep4

theorem H2_full : ∀ i < NH2, chkFull (msCay gpH2) treeH2 NH2 RcH2 RiH2 i = true := by
  intro i hi
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) H2_chk0 H2_chk1) H2_chk2) H2_chk3) H2_chk4) H2_chk5) H2_chk6) H2_chk7) H2_chk8) H2_chk9) H2_chk10) H2_chk11) i (by omega) hi

theorem H2_card :
    Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpH2, p.2 = g}) = NH2 ∧
      ∀ z ∈ Subgroup.closure {g : S | ∃ p ∈ gpH2, p.2 = g}, ∃ i < NH2, RepS (certX treeH2 i) z :=
  card_closure_of_cert gpH2 gpH2_all treeH2 NH2 RiH2 (by decide) RcH2 (by decide +kernel) H2_full

end CFSG.LeanEval.Ore.B3B
