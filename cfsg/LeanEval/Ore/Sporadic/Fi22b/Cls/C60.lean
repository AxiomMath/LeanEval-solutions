module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO60_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_60 : ∀ i < 6, forestOK (cfg (gp60.map fun c => (c, c)) (FXof2 (fx60.map fun t => ((t.1, t.1), t.2, t.2))) cg60 cg60) oA60 i (oR60.getD i []) (oG60.getD i []) (oF60.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_60_0
  · exact hfor_60_1
  · exact hfor_60_2
  · exact hfor_60_3
  · exact hfor_60_4
  · exact hfor_60_5

theorem cov_60 : ∀ i < 6, covOK (oR60.getD i []).length 0 (osl60 i) = true := by
  decide +kernel

theorem hs_60 : ∀ i < 6, ∀ s ∈ osl60 i, repsPart (cfg (gp60.map fun c => (c, c)) (FXof2 (fx60.map fun t => ((t.1, t.1), t.2, t.2))) cg60 cg60) oA60 oR60 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl60, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_60_0
  · simp only [osl60, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_60_1
  · simp only [osl60, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_60_2
  · simp only [osl60, List.not_mem_nil] at hs
  · simp only [osl60, List.not_mem_nil] at hs
  · simp only [osl60, List.not_mem_nil] at hs

theorem cent_le_60 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 60 []) (clsWB.getD 60 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 60 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_60 hpw_60 hfx_60 hb_60 hgm_60 hgr_60 hfor_60 osl60 cov_60 hs_60

theorem repC_60 : repC (clsWA.getD 60 []) (clsWB.getD 60 []) = cg60 := beq_iff_eq.1 hrc_60

end CFSG.LeanEval.Ore.Fi22S
