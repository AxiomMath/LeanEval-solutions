module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO45_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_45 : ∀ i < 6, forestOK (cfg (gp45.map fun c => (c, c)) (FXof2 (fx45.map fun t => ((t.1, t.1), t.2, t.2))) cg45 cg45) oA45 i (oR45.getD i []) (oG45.getD i []) (oF45.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_45_0
  · exact hfor_45_1
  · exact hfor_45_2
  · exact hfor_45_3
  · exact hfor_45_4
  · exact hfor_45_5

theorem cov_45 : ∀ i < 6, covOK (oR45.getD i []).length 0 (osl45 i) = true := by
  decide +kernel

theorem hs_45 : ∀ i < 6, ∀ s ∈ osl45 i, repsPart (cfg (gp45.map fun c => (c, c)) (FXof2 (fx45.map fun t => ((t.1, t.1), t.2, t.2))) cg45 cg45) oA45 oR45 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl45, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_45_0
  · simp only [osl45, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_45_1
  · simp only [osl45, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_45_2
  · simp only [osl45, List.not_mem_nil] at hs
  · simp only [osl45, List.not_mem_nil] at hs
  · simp only [osl45, List.not_mem_nil] at hs

theorem cent_le_45 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 45 []) (clsWB.getD 45 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 45 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_45 hpw_45 hfx_45 hb_45 hgm_45 hgr_45 hfor_45 osl45 cov_45 hs_45

theorem repC_45 : repC (clsWA.getD 45 []) (clsWB.getD 45 []) = cg45 := beq_iff_eq.1 hrc_45

end CFSG.LeanEval.Ore.Fi22S
