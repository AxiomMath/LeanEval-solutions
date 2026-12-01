module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO61_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_61 : ∀ i < 6, forestOK (cfg (gp61.map fun c => (c, c)) (FXof2 (fx61.map fun t => ((t.1, t.1), t.2, t.2))) cg61 cg61) oA61 i (oR61.getD i []) (oG61.getD i []) (oF61.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_61_0
  · exact hfor_61_1
  · exact hfor_61_2
  · exact hfor_61_3
  · exact hfor_61_4
  · exact hfor_61_5

theorem cov_61 : ∀ i < 6, covOK (oR61.getD i []).length 0 (osl61 i) = true := by
  decide +kernel

theorem hs_61 : ∀ i < 6, ∀ s ∈ osl61 i, repsPart (cfg (gp61.map fun c => (c, c)) (FXof2 (fx61.map fun t => ((t.1, t.1), t.2, t.2))) cg61 cg61) oA61 oR61 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl61, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_61_0
  · simp only [osl61, List.not_mem_nil] at hs
  · simp only [osl61, List.not_mem_nil] at hs
  · simp only [osl61, List.not_mem_nil] at hs
  · simp only [osl61, List.not_mem_nil] at hs
  · simp only [osl61, List.not_mem_nil] at hs

theorem cent_le_61 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 61 []) (clsWB.getD 61 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 61 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_61 hpw_61 hfx_61 hb_61 hgm_61 hgr_61 hfor_61 osl61 cov_61 hs_61

theorem repC_61 : repC (clsWA.getD 61 []) (clsWB.getD 61 []) = cg61 := beq_iff_eq.1 hrc_61

end CFSG.LeanEval.Ore.Fi22S
