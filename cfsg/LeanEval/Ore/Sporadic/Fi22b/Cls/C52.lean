module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_R5
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO52_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_52 : ∀ i < 6, forestOK (cfg (gp52.map fun c => (c, c)) (FXof2 (fx52.map fun t => ((t.1, t.1), t.2, t.2))) cg52 cg52) oA52 i (oR52.getD i []) (oG52.getD i []) (oF52.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_52_0
  · exact hfor_52_1
  · exact hfor_52_2
  · exact hfor_52_3
  · exact hfor_52_4
  · exact hfor_52_5

theorem cov_52 : ∀ i < 6, covOK (oR52.getD i []).length 0 (osl52 i) = true := by
  decide +kernel

theorem hs_52 : ∀ i < 6, ∀ s ∈ osl52 i, repsPart (cfg (gp52.map fun c => (c, c)) (FXof2 (fx52.map fun t => ((t.1, t.1), t.2, t.2))) cg52 cg52) oA52 oR52 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl52, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_52_0
  · simp only [osl52, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_52_1
  · simp only [osl52, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_52_2
  · simp only [osl52, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_52_3
  · simp only [osl52, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_52_4
  · simp only [osl52, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_52_5

theorem cent_le_52 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 52 []) (clsWB.getD 52 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 52 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_52 hpw_52 hfx_52 hb_52 hgm_52 hgr_52 hfor_52 osl52 cov_52 hs_52

theorem repC_52 : repC (clsWA.getD 52 []) (clsWB.getD 52 []) = cg52 := beq_iff_eq.1 hrc_52

end CFSG.LeanEval.Ore.Fi22S
