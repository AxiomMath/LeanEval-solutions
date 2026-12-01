module

public import LeanEval.Ore.Sporadic.B3B.NineNfCert

public import LeanEval.Ore.Sporadic.B3B.NineCls0Chk0
public import LeanEval.Ore.Sporadic.B3B.NineCls0Data
public import LeanEval.Ore.Sporadic.B3B.NineReps
public import LeanEval.Ore.Sporadic.B3B.NineQ0

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem cls0_all : ∀ i < NQ0, nfAt repD0 treeQ0 nfL0 i = true := by
  intro i hi
  exact chkRange_spec cls0_chk0 i (by omega) hi

theorem nf_class0 : ∀ B ∈ (Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g} : Set S), B ≠ 1 →
    ∀ u : V, act B u = u → u + act rep0 u + act rep0 (act rep0 u) = 0 →
      ∃ x : V, act B x = x ∧ GoodP Wset ⟨u + x - act rep0 x, rep0⟩ ⟨u + x - act rep0 x, rep0 * B⟩ :=
  nf_of_cert rep0_rep cls0_all (Q0_card).2

end CFSG.LeanEval.Ore.B3B
