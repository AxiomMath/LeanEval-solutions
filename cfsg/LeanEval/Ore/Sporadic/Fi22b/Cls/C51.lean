module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO51_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_51 : ∀ i < 6, forestOK (cfg (gp51.map fun c => (c, c)) (FXof2 (fx51.map fun t => ((t.1, t.1), t.2, t.2))) cg51 cg51) oA51 i (oR51.getD i []) (oG51.getD i []) (oF51.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_51_0
  · exact hfor_51_1
  · exact hfor_51_2
  · exact hfor_51_3
  · exact hfor_51_4
  · exact hfor_51_5

theorem cov_51 : ∀ i < 6, covOK (oR51.getD i []).length 0 (osl51 i) = true := by
  decide +kernel

theorem hs_51 : ∀ i < 6, ∀ s ∈ osl51 i, repsPart (cfg (gp51.map fun c => (c, c)) (FXof2 (fx51.map fun t => ((t.1, t.1), t.2, t.2))) cg51 cg51) oA51 oR51 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl51, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_51_0
  · simp only [osl51, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_51_1
  · simp only [osl51, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_51_2
  · simp only [osl51, List.not_mem_nil] at hs
  · simp only [osl51, List.not_mem_nil] at hs
  · simp only [osl51, List.not_mem_nil] at hs

theorem cent_le_51 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 51 []) (clsWB.getD 51 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 51 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_51 hpw_51 hfx_51 hb_51 hgm_51 hgr_51 hfor_51 osl51 cov_51 hs_51

theorem repC_51 : repC (clsWA.getD 51 []) (clsWB.getD 51 []) = cg51 := beq_iff_eq.1 hrc_51

end CFSG.LeanEval.Ore.Fi22S
