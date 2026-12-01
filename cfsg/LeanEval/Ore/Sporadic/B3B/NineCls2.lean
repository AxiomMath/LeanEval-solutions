module

public import LeanEval.Ore.Sporadic.B3B.NineNfCert

public import LeanEval.Ore.Sporadic.B3B.NineCls2Chk0
public import LeanEval.Ore.Sporadic.B3B.NineCls2Chk1
public import LeanEval.Ore.Sporadic.B3B.NineCls2Chk2
public import LeanEval.Ore.Sporadic.B3B.NineCls2Chk3
public import LeanEval.Ore.Sporadic.B3B.NineCls2Chk4
public import LeanEval.Ore.Sporadic.B3B.NineCls2Chk5
public import LeanEval.Ore.Sporadic.B3B.NineCls2Chk6
public import LeanEval.Ore.Sporadic.B3B.NineCls2Chk7
public import LeanEval.Ore.Sporadic.B3B.NineCls2Data
public import LeanEval.Ore.Sporadic.B3B.NineReps
public import LeanEval.Ore.Sporadic.B3B.NineQ2

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem cls2_all : ∀ i < NQ2, nfAt repD2 treeQ2 nfL2 i = true := by
  intro i hi
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) cls2_chk0 cls2_chk1) cls2_chk2) cls2_chk3) cls2_chk4) cls2_chk5) cls2_chk6) cls2_chk7) i (by omega) hi

theorem nf_class2 : ∀ B ∈ (Subgroup.closure {g : S | ∃ p ∈ gpQ2, p.2 = g} : Set S), B ≠ 1 →
    ∀ u : V, act B u = u → u + act rep2 u + act rep2 (act rep2 u) = 0 →
      ∃ x : V, act B x = x ∧ GoodP Wset ⟨u + x - act rep2 x, rep2⟩ ⟨u + x - act rep2 x, rep2 * B⟩ :=
  nf_of_cert rep2_rep cls2_all (Q2_card).2

end CFSG.LeanEval.Ore.B3B
