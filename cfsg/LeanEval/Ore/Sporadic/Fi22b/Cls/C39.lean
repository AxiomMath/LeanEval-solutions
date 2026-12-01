module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_H1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_H2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_G
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_F0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_F1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_F2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_F3
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_F4
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO39_F5

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem hfor_39 : ∀ i < 6, forestOK (cfg (gp39.map fun c => (c, c)) (FXof2 (fx39.map fun t => ((t.1, t.1), t.2, t.2))) cg39 cg39) oA39 i (oR39.getD i []) (oG39.getD i []) (oF39.getD i []) = true := by
  intro i hi
  interval_cases i
  · exact hfor_39_0
  · exact hfor_39_1
  · exact hfor_39_2
  · exact hfor_39_3
  · exact hfor_39_4
  · exact hfor_39_5

theorem cov_39 : ∀ i < 6, covOK (oR39.getD i []).length 0 (osl39 i) = true := by
  decide +kernel

theorem hs_39 : ∀ i < 6, ∀ s ∈ osl39 i, repsPart (cfg (gp39.map fun c => (c, c)) (FXof2 (fx39.map fun t => ((t.1, t.1), t.2, t.2))) cg39 cg39) oA39 oR39 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl39, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_39_0
  · simp only [osl39, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_39_1
  · simp only [osl39, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_39_2
  · simp only [osl39, List.not_mem_nil] at hs
  · simp only [osl39, List.not_mem_nil] at hs
  · simp only [osl39, List.not_mem_nil] at hs

theorem cent_le_39 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 39 []) (clsWB.getD 39 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 39 0 :=
  cent_le_of_classOK4P (fun x h => memK_sound x h) hrc_39 hpw_39 hfx_39 hb_39 hgm_39 hgr_39 hfor_39 osl39 cov_39 hs_39

theorem repC_39 : repC (clsWA.getD 39 []) (clsWB.getD 39 []) = cg39 := beq_iff_eq.1 hrc_39

end CFSG.LeanEval.Ore.Fi22S
