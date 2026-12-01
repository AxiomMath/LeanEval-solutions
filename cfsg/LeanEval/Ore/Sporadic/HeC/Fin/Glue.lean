module

public import LeanEval.Ore.Sporadic.HeC.Fin.Pairs0
public import LeanEval.Ore.Sporadic.HeC.Fin.Pairs1
public import LeanEval.Ore.Sporadic.HeC.Fin.Pairs2
public import LeanEval.Ore.Sporadic.HeC.Fin.Pairs3
public import LeanEval.Ore.Sporadic.HeC.Fin.Hard
public import LeanEval.Ore.Sporadic.HeC.FinalLem
public import LeanEval.Ore.Sporadic.HeC.Cls

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

@[expose] def HARDP : List (ℕ × ℕ) := [(10, 11), (19, 20)]

@[expose] def CNTP : List (ℕ × ℕ × ℕ × ℕ) := CNTP0 ++ CNTP1 ++ CNTP2 ++ CNTP3

theorem cntP_all : CNTP.all cntOK = true := by
  simp only [CNTP, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨cntchunk0, cntchunk1⟩, cntchunk2⟩, cntchunk3⟩

theorem cnt_ok : ∀ q ∈ CNTP, cntG DH labH (csN q.1) q.2.2.1 q.2.2.2 ≠ cntG DH labH (csN q.2.1) q.2.2.1 q.2.2.2 := by
  intro q hq
  have := List.all_eq_true.1 cntP_all q hq
  simpa [cntOK] using this

@[expose] def coverB : Bool := (List.range 32).all fun j => (List.range 32).all fun k => decide (¬ j < k) || (ordN j != ordN k) || (CNTP.any fun q => q.1 == j && q.2.1 == k) || (HARDP.contains (j, k))

theorem coverB_true : coverB = true := by decide +kernel

theorem cover : ∀ j k : Fin 32, j < k → ordN j.1 ≠ ordN k.1 ∨ (∃ q ∈ CNTP, q.1 = j.1 ∧ q.2.1 = k.1) ∨ (j.1, k.1) ∈ HARDP := by
  intro j k hjk
  have h := List.all_eq_true.1 (List.all_eq_true.1 coverB_true j.1 (List.mem_range.2 j.2)) k.1 (List.mem_range.2 k.2)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  have hjk' : j.1 < k.1 := hjk
  rcases h with ((h | h) | ⟨q, hq, h1, h2⟩) | h
  · exact absurd hjk' h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨q, hq, h1, h2⟩)
  · exact Or.inr (Or.inr h)

theorem hard_ok : ∀ q ∈ HARDP, (cfgP q.1 q.2).sub 5 0 [] = 0 := by
  intro q hq
  simp only [HARDP, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hard0
  · exact hard1

end CFSG.LeanEval.Ore.HeC
