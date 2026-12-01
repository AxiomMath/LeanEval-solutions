module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO58_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_58 : ∀ i < 6, forestOK (cfg (gp58.map fun c => (c, c)) (FXof2 (fx58.map fun t => ((t.1, t.1), t.2, t.2))) cg58 cg58) oA58 i (oR58.getD i []) (oG58.getD i []) (oF58.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_58_0
  · exact hfor_58_1
  · exact hfor_58_2
  · exact hfor_58_3
  · exact hfor_58_4
  · exact hfor_58_5

theorem cov_58 : ∀ i < 6, covOK (oR58.getD i []).length 0 (osl58 i) = true := by
  decide +kernel

theorem hs_58 : ∀ i < 6, ∀ s ∈ osl58 i, repsPart (cfg (gp58.map fun c => (c, c)) (FXof2 (fx58.map fun t => ((t.1, t.1), t.2, t.2))) cg58 cg58) oA58 oR58 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl58, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_58_0
  · simp only [osl58, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_58_1
  · simp only [osl58, List.not_mem_nil] at hs
  · simp only [osl58, List.not_mem_nil] at hs
  · simp only [osl58, List.not_mem_nil] at hs
  · simp only [osl58, List.not_mem_nil] at hs

theorem cent_le_58 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 58 []) (clsWB.getD 58 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 58 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_58 hpw_58 hfx_58 hb_58 hgm_58 hgr_58 hfor_58 osl58 cov_58 hs_58

theorem repC_58 : repC (clsWA.getD 58 []) (clsWB.getD 58 []) = cg58 := beq_iff_eq.1 hrc_58

end CFSG.LeanEval.Ore.Fi22S
