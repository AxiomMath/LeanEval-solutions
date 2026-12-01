module

public import LeanEval.Ore.Sporadic.B3B.NineNfCert

public import LeanEval.Ore.Sporadic.B3B.NineCls3Chk0
public import LeanEval.Ore.Sporadic.B3B.NineCls3Data
public import LeanEval.Ore.Sporadic.B3B.NineReps
public import LeanEval.Ore.Sporadic.B3B.NineQ3

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem cls3_all : ∀ i < NQ3, nfAt repD3 treeQ3 nfL3 i = true := by
  intro i hi
  exact chkRange_spec cls3_chk0 i (by omega) hi

theorem nf_class3 : ∀ B ∈ (Subgroup.closure {g : S | ∃ p ∈ gpQ3, p.2 = g} : Set S), B ≠ 1 →
    ∀ u : V, act B u = u → u + act rep3 u + act rep3 (act rep3 u) = 0 →
      ∃ x : V, act B x = x ∧ GoodP Wset ⟨u + x - act rep3 x, rep3⟩ ⟨u + x - act rep3 x, rep3 * B⟩ :=
  nf_of_cert rep3_rep cls3_all (Q3_card).2

end CFSG.LeanEval.Ore.B3B
