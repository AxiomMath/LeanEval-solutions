module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO40_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_40 : ∀ i < 6, forestOK (cfg (gp40.map fun c => (c, c)) (FXof2 (fx40.map fun t => ((t.1, t.1), t.2, t.2))) cg40 cg40) oA40 i (oR40.getD i []) (oG40.getD i []) (oF40.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_40_0
  · exact hfor_40_1
  · exact hfor_40_2
  · exact hfor_40_3
  · exact hfor_40_4
  · exact hfor_40_5

theorem cov_40 : ∀ i < 6, covOK (oR40.getD i []).length 0 (osl40 i) = true := by
  decide +kernel

theorem hs_40 : ∀ i < 6, ∀ s ∈ osl40 i, repsPart (cfg (gp40.map fun c => (c, c)) (FXof2 (fx40.map fun t => ((t.1, t.1), t.2, t.2))) cg40 cg40) oA40 oR40 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_40_0
  · simp only [osl40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_40_1
  · simp only [osl40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_40_2
  · simp only [osl40, List.not_mem_nil] at hs
  · simp only [osl40, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_40_3
  · simp only [osl40, List.not_mem_nil] at hs

theorem cent_le_40 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 40 []) (clsWB.getD 40 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 40 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_40 hpw_40 hfx_40 hb_40 hgm_40 hgr_40 hfor_40 osl40 cov_40 hs_40

theorem repC_40 : repC (clsWA.getD 40 []) (clsWB.getD 40 []) = cg40 := beq_iff_eq.1 hrc_40

end CFSG.LeanEval.Ore.Fi22S
