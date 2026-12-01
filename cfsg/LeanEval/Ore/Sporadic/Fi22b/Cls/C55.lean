module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO55_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_55 : ∀ i < 6, forestOK (cfg (gp55.map fun c => (c, c)) (FXof2 (fx55.map fun t => ((t.1, t.1), t.2, t.2))) cg55 cg55) oA55 i (oR55.getD i []) (oG55.getD i []) (oF55.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_55_0
  · exact hfor_55_1
  · exact hfor_55_2
  · exact hfor_55_3
  · exact hfor_55_4
  · exact hfor_55_5

theorem cov_55 : ∀ i < 6, covOK (oR55.getD i []).length 0 (osl55 i) = true := by
  decide +kernel

theorem hs_55 : ∀ i < 6, ∀ s ∈ osl55 i, repsPart (cfg (gp55.map fun c => (c, c)) (FXof2 (fx55.map fun t => ((t.1, t.1), t.2, t.2))) cg55 cg55) oA55 oR55 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl55, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_55_0
  · simp only [osl55, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_55_1
  · simp only [osl55, List.not_mem_nil] at hs
  · simp only [osl55, List.not_mem_nil] at hs
  · simp only [osl55, List.not_mem_nil] at hs
  · simp only [osl55, List.not_mem_nil] at hs

theorem cent_le_55 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 55 []) (clsWB.getD 55 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 55 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_55 hpw_55 hfx_55 hb_55 hgm_55 hgr_55 hfor_55 osl55 cov_55 hs_55

theorem repC_55 : repC (clsWA.getD 55 []) (clsWB.getD 55 []) = cg55 := beq_iff_eq.1 hrc_55

end CFSG.LeanEval.Ore.Fi22S
