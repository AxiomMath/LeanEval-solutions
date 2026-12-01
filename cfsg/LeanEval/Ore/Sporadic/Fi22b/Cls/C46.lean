module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO46_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_46 : ∀ i < 6, forestOK (cfg (gp46.map fun c => (c, c)) (FXof2 (fx46.map fun t => ((t.1, t.1), t.2, t.2))) cg46 cg46) oA46 i (oR46.getD i []) (oG46.getD i []) (oF46.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_46_0
  · exact hfor_46_1
  · exact hfor_46_2
  · exact hfor_46_3
  · exact hfor_46_4
  · exact hfor_46_5

theorem cov_46 : ∀ i < 6, covOK (oR46.getD i []).length 0 (osl46 i) = true := by
  decide +kernel

theorem hs_46 : ∀ i < 6, ∀ s ∈ osl46 i, repsPart (cfg (gp46.map fun c => (c, c)) (FXof2 (fx46.map fun t => ((t.1, t.1), t.2, t.2))) cg46 cg46) oA46 oR46 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl46, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_46_0
  · simp only [osl46, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_46_1
  · simp only [osl46, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_46_2
  · simp only [osl46, List.not_mem_nil] at hs
  · simp only [osl46, List.not_mem_nil] at hs
  · simp only [osl46, List.not_mem_nil] at hs

theorem cent_le_46 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 46 []) (clsWB.getD 46 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 46 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_46 hpw_46 hfx_46 hb_46 hgm_46 hgr_46 hfor_46 osl46 cov_46 hs_46

theorem repC_46 : repC (clsWA.getD 46 []) (clsWB.getD 46 []) = cg46 := beq_iff_eq.1 hrc_46

end CFSG.LeanEval.Ore.Fi22S
