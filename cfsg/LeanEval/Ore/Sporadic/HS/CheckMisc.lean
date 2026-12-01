module

public import LeanEval.Ore.Sporadic.HS.Cls

/-! # Certificate chunk for Higman–Sims group HS

One slice of the kernel-checked certificate used in the Ore argument for Higman–Sims group HS (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `len_ELS0`, `len_ELS0_1100`, `sum_vs`, `moved_all` …: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.HS

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem len_ELS0 : ELS0.length ≤ 100 * 11 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem len_ELS0_1100 : ELS0.length ≤ 1100 * 1 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem sum_vs : ∀ k < 23, ((List.range 11).map fun c => (VSL.getD k []).getD c 0).sum = CCL.getD k 0 := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem moved_all : ∀ k < 23, (List.range 1100).any (fun x => ev (repTE k).F x != x) = true := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem sumOK : 44352000 ≤ 1 + ∑ k : Fin 23, 44352000 / CCL.getD k.val 0 := by decide +kernel

end CFSG.LeanEval.Ore.HS
