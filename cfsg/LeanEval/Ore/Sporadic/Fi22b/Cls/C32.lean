module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO32_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_32 : ∀ i < 6, forestOK (cfg (gp32.map fun c => (c, c)) (FXof2 (fx32.map fun t => ((t.1, t.1), t.2, t.2))) cg32 cg32) oA32 i (oR32.getD i []) (oG32.getD i []) (oF32.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_32_0
  · exact hfor_32_1
  · exact hfor_32_2
  · exact hfor_32_3
  · exact hfor_32_4
  · exact hfor_32_5

theorem cov_32 : ∀ i < 6, covOK (oR32.getD i []).length 0 (osl32 i) = true := by
  decide +kernel

theorem hs_32 : ∀ i < 6, ∀ s ∈ osl32 i, repsPart (cfg (gp32.map fun c => (c, c)) (FXof2 (fx32.map fun t => ((t.1, t.1), t.2, t.2))) cg32 cg32) oA32 oR32 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_32_0
  · simp only [osl32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_32_1
  · simp only [osl32, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_32_2
  · simp only [osl32, List.not_mem_nil] at hs
  · simp only [osl32, List.not_mem_nil] at hs
  · simp only [osl32, List.not_mem_nil] at hs

theorem cent_le_32 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 32 []) (clsWB.getD 32 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 32 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_32 hpw_32 hfx_32 hb_32 hgm_32 hgr_32 hfor_32 osl32 cov_32 hs_32

theorem repC_32 : repC (clsWA.getD 32 []) (clsWB.getD 32 []) = cg32 := beq_iff_eq.1 hrc_32

end CFSG.LeanEval.Ore.Fi22S
