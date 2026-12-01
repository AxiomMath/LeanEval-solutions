module

public import LeanEval.Ore.Sporadic.Fi22b.AdjFast

/-!
# `Fi22`: the fast adjacency table equals the stored one

`ADJf_eq`: the fast-evaluation adjacency table `ADJf` coincides with `ADJrow` on all 3510
points; checked by kernel evaluation (`decide +kernel`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- `ADJf` and `ADJrow` agree on all rows (kernel evaluation). -/
theorem ADJf_eq_all : (List.range 3510).all (fun p => ADJf p == ADJrow p) = true := by
  decide +kernel

/-- Pointwise form of `ADJf_eq_all`. -/
theorem ADJf_eq (p : Nat) (hp : p < 3510) : ADJf p = ADJrow p := by
  have := List.all_eq_true.1 ADJf_eq_all p (List.mem_range.2 hp)
  simpa using this

end CFSG.LeanEval.Ore.Fi22S
