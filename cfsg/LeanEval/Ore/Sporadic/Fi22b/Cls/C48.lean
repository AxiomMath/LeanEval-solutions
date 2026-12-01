module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue4
public import LeanEval.Ore.Sporadic.Fi22b.ClassData
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO48D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO48_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO48_R1
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO48_R2
public import LeanEval.Ore.Sporadic.Fi22b.Cls.CO48_R3

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOK_48 : classOK4 memK (clsWA.getD 48 []) (clsWB.getD 48 []) 6 cg48 gp48 fx48
    oA48 oR48 oG48 oF48 (clsCent.getD 48 0) = true := by
  decide +kernel

theorem cov_48 : ∀ i < 6, covOK (oR48.getD i []).length 0 (osl48 i) = true := by
  decide +kernel

theorem hs_48 : ∀ i < 6, ∀ s ∈ osl48 i, repsPart (cfg (gp48.map fun c => (c, c)) (FXof2 (fx48.map fun t => ((t.1, t.1), t.2, t.2))) cg48 cg48) oA48 oR48 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [osl48, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_48_0
  · simp only [osl48, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_48_1
  · simp only [osl48, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_48_2
  · simp only [osl48, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rslice_48_3
  · simp only [osl48, List.not_mem_nil] at hs
  · simp only [osl48, List.not_mem_nil] at hs

theorem cent_le_48 :
    Nat.card (Subgroup.centralizer ({(⟨repP (clsWA.getD 48 []) (clsWB.getD 48 []),
      repP_mem _ _⟩ : fi22P)} : Set fi22P)) ≤ clsCent.getD 48 0 :=
  cent_le_of_classOK4 (fun x h => memK_sound x h) classOK_48 osl48 cov_48 hs_48

theorem repC_48 : repC (clsWA.getD 48 []) (clsWB.getD 48 []) = cg48 := repC_of_classOK4 classOK_48

end CFSG.LeanEval.Ore.Fi22S
