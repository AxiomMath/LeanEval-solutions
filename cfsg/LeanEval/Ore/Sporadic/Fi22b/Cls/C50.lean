module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO50_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_50 : ∀ i < 6, forestOK (cfg (gp50.map fun c => (c, c)) (FXof2 (fx50.map fun t => ((t.1, t.1), t.2, t.2))) cg50 cg50) oA50 i (oR50.getD i []) (oG50.getD i []) (oF50.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_50_0
  · exact hfor_50_1
  · exact hfor_50_2
  · exact hfor_50_3
  · exact hfor_50_4
  · exact hfor_50_5

theorem cov_50 : ∀ i < 6, covOK (oR50.getD i []).length 0 (osl50 i) = true := by
  decide +kernel

theorem hs_50 : ∀ i < 6, ∀ s ∈ osl50 i, repsPart (cfg (gp50.map fun c => (c, c)) (FXof2 (fx50.map fun t => ((t.1, t.1), t.2, t.2))) cg50 cg50) oA50 oR50 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl50, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_50_0
  · simp only [osl50, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_50_1
  · simp only [osl50, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_50_2
  · simp only [osl50, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_50_3
  · simp only [osl50, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_50_4
  · simp only [osl50, List.not_mem_nil] at hs

theorem cent_le_50 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 50 []) (clsWB.getD 50 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 50 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_50 hpw_50 hfx_50 hb_50 hgm_50 hgr_50 hfor_50 osl50 cov_50 hs_50

theorem repC_50 : repC (clsWA.getD 50 []) (clsWB.getD 50 []) = cg50 := beq_iff_eq.1 hrc_50

end CFSG.LeanEval.Ore.Fi22S
