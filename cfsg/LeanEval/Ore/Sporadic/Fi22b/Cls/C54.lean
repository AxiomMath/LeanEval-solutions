module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO54_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_54 : ∀ i < 6, forestOK (cfg (gp54.map fun c => (c, c)) (FXof2 (fx54.map fun t => ((t.1, t.1), t.2, t.2))) cg54 cg54) oA54 i (oR54.getD i []) (oG54.getD i []) (oF54.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_54_0
  · exact hfor_54_1
  · exact hfor_54_2
  · exact hfor_54_3
  · exact hfor_54_4
  · exact hfor_54_5

theorem cov_54 : ∀ i < 6, covOK (oR54.getD i []).length 0 (osl54 i) = true := by
  decide +kernel

theorem hs_54 : ∀ i < 6, ∀ s ∈ osl54 i, repsPart (cfg (gp54.map fun c => (c, c)) (FXof2 (fx54.map fun t => ((t.1, t.1), t.2, t.2))) cg54 cg54) oA54 oR54 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl54, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_54_0
  · simp only [osl54, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_54_1
  · simp only [osl54, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_54_2
  · simp only [osl54, List.not_mem_nil] at hs
  · simp only [osl54, List.not_mem_nil] at hs
  · simp only [osl54, List.not_mem_nil] at hs

theorem cent_le_54 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 54 []) (clsWB.getD 54 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 54 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_54 hpw_54 hfx_54 hb_54 hgm_54 hgr_54 hfor_54 osl54 cov_54 hs_54

theorem repC_54 : repC (clsWA.getD 54 []) (clsWB.getD 54 []) = cg54 := beq_iff_eq.1 hrc_54

end CFSG.LeanEval.Ore.Fi22S
