module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO43_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_43 : ∀ i < 6, forestOK (cfg (gp43.map fun c => (c, c)) (FXof2 (fx43.map fun t => ((t.1, t.1), t.2, t.2))) cg43 cg43) oA43 i (oR43.getD i []) (oG43.getD i []) (oF43.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_43_0
  · exact hfor_43_1
  · exact hfor_43_2
  · exact hfor_43_3
  · exact hfor_43_4
  · exact hfor_43_5

theorem cov_43 : ∀ i < 6, covOK (oR43.getD i []).length 0 (osl43 i) = true := by
  decide +kernel

theorem hs_43 : ∀ i < 6, ∀ s ∈ osl43 i, repsPart (cfg (gp43.map fun c => (c, c)) (FXof2 (fx43.map fun t => ((t.1, t.1), t.2, t.2))) cg43 cg43) oA43 oR43 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl43, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_43_0
  · simp only [osl43, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_43_1
  · simp only [osl43, List.not_mem_nil] at hs
  · simp only [osl43, List.not_mem_nil] at hs
  · simp only [osl43, List.not_mem_nil] at hs
  · simp only [osl43, List.not_mem_nil] at hs

theorem cent_le_43 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 43 []) (clsWB.getD 43 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 43 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_43 hpw_43 hfx_43 hb_43 hgm_43 hgr_43 hfor_43 osl43 cov_43 hs_43

theorem repC_43 : repC (clsWA.getD 43 []) (clsWB.getD 43 []) = cg43 := beq_iff_eq.1 hrc_43

end CFSG.LeanEval.Ore.Fi22S
