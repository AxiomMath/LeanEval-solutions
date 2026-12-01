module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_R4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO34_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_34 : ∀ i < 6, forestOK (cfg (gp34.map fun c => (c, c)) (FXof2 (fx34.map fun t => ((t.1, t.1), t.2, t.2))) cg34 cg34) oA34 i (oR34.getD i []) (oG34.getD i []) (oF34.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_34_0
  · exact hfor_34_1
  · exact hfor_34_2
  · exact hfor_34_3
  · exact hfor_34_4
  · exact hfor_34_5

theorem cov_34 : ∀ i < 6, covOK (oR34.getD i []).length 0 (osl34 i) = true := by
  decide +kernel

theorem hs_34 : ∀ i < 6, ∀ s ∈ osl34 i, repsPart (cfg (gp34.map fun c => (c, c)) (FXof2 (fx34.map fun t => ((t.1, t.1), t.2, t.2))) cg34 cg34) oA34 oR34 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl34, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_34_0
  · simp only [osl34, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_34_1
  · simp only [osl34, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_34_2
  · simp only [osl34, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_34_3
  · simp only [osl34, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_34_4
  · simp only [osl34, List.not_mem_nil] at hs

theorem cent_le_34 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 34 []) (clsWB.getD 34 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 34 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_34 hpw_34 hfx_34 hb_34 hgm_34 hgr_34 hfor_34 osl34 cov_34 hs_34

theorem repC_34 : repC (clsWA.getD 34 []) (clsWB.getD 34 []) = cg34 := beq_iff_eq.1 hrc_34

end CFSG.LeanEval.Ore.Fi22S
