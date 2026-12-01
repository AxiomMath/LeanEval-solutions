module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO47_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_47 : ∀ i < 6, forestOK (cfg (gp47.map fun c => (c, c)) (FXof2 (fx47.map fun t => ((t.1, t.1), t.2, t.2))) cg47 cg47) oA47 i (oR47.getD i []) (oG47.getD i []) (oF47.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_47_0
  · exact hfor_47_1
  · exact hfor_47_2
  · exact hfor_47_3
  · exact hfor_47_4
  · exact hfor_47_5

theorem cov_47 : ∀ i < 6, covOK (oR47.getD i []).length 0 (osl47 i) = true := by
  decide +kernel

theorem hs_47 : ∀ i < 6, ∀ s ∈ osl47 i, repsPart (cfg (gp47.map fun c => (c, c)) (FXof2 (fx47.map fun t => ((t.1, t.1), t.2, t.2))) cg47 cg47) oA47 oR47 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl47, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_47_0
  · simp only [osl47, List.not_mem_nil] at hs
  · simp only [osl47, List.not_mem_nil] at hs
  · simp only [osl47, List.not_mem_nil] at hs
  · simp only [osl47, List.not_mem_nil] at hs
  · simp only [osl47, List.not_mem_nil] at hs

theorem cent_le_47 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 47 []) (clsWB.getD 47 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 47 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_47 hpw_47 hfx_47 hb_47 hgm_47 hgr_47 hfor_47 osl47 cov_47 hs_47

theorem repC_47 : repC (clsWA.getD 47 []) (clsWB.getD 47 []) = cg47 := beq_iff_eq.1 hrc_47

end CFSG.LeanEval.Ore.Fi22S
