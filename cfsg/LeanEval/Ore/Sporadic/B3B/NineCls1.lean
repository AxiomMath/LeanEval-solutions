module

public import LeanEval.Ore.Sporadic.B3B.NineNfCert

public import LeanEval.Ore.Sporadic.B3B.NineCls1Chk0
public import LeanEval.Ore.Sporadic.B3B.NineCls1Data
public import LeanEval.Ore.Sporadic.B3B.NineReps
public import LeanEval.Ore.Sporadic.B3B.NineQ0

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem cls1_all : ∀ i < NQ0, nfAt repD1 treeQ0 nfL1 i = true := by
  intro i hi
  exact chkRange_spec cls1_chk0 i (by omega) hi

theorem nf_class1 : ∀ B ∈ (Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g} : Set S), B ≠ 1 →
    ∀ u : V, act B u = u → u + act rep1 u + act rep1 (act rep1 u) = 0 →
      ∃ x : V, act B x = x ∧ GoodP Wset ⟨u + x - act rep1 x, rep1⟩ ⟨u + x - act rep1 x, rep1 * B⟩ :=
  nf_of_cert rep1_rep cls1_all (Q0_card).2

end CFSG.LeanEval.Ore.B3B
