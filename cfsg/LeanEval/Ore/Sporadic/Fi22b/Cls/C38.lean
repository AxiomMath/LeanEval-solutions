module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_R3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO38_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_38 : ∀ i < 6, forestOK (cfg (gp38.map fun c => (c, c)) (FXof2 (fx38.map fun t => ((t.1, t.1), t.2, t.2))) cg38 cg38) oA38 i (oR38.getD i []) (oG38.getD i []) (oF38.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_38_0
  · exact hfor_38_1
  · exact hfor_38_2
  · exact hfor_38_3
  · exact hfor_38_4
  · exact hfor_38_5

theorem cov_38 : ∀ i < 6, covOK (oR38.getD i []).length 0 (osl38 i) = true := by
  decide +kernel

theorem hs_38 : ∀ i < 6, ∀ s ∈ osl38 i, repsPart (cfg (gp38.map fun c => (c, c)) (FXof2 (fx38.map fun t => ((t.1, t.1), t.2, t.2))) cg38 cg38) oA38 oR38 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl38, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_38_0
  · simp only [osl38, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_38_1
  · simp only [osl38, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_38_2
  · simp only [osl38, List.not_mem_nil] at hs
  · simp only [osl38, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_38_3
  · simp only [osl38, List.not_mem_nil] at hs

theorem cent_le_38 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 38 []) (clsWB.getD 38 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 38 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_38 hpw_38 hfx_38 hb_38 hgm_38 hgr_38 hfor_38 osl38 cov_38 hs_38

theorem repC_38 : repC (clsWA.getD 38 []) (clsWB.getD 38 []) = cg38 := beq_iff_eq.1 hrc_38

end CFSG.LeanEval.Ore.Fi22S
