module

public import LeanEval.Ore.Sporadic.M3B.Normal3.CheckBase

/-!
# M-3B P10′: kernel checks of the Sylow/centre certificate (centre)
-/

public section

set_option maxRecDepth 1000000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

theorem center_ok1 : ∀ k < 1100, (∀ i < 3, mm (elt k) (pcLit i) = mm (pcLit i) (elt k)) →
    elt k ∈ Zlit := by decide +kernel

theorem center_ok2 : ∀ k < 1100, 1100 + k < 2187 →
    (∀ i < 3, mm (elt (1100 + k)) (pcLit i) = mm (pcLit i) (elt (1100 + k))) →
    elt (1100 + k) ∈ Zlit := by decide +kernel

theorem center_ok : ∀ n < 2187, (∀ i < 3, mm (elt n) (pcLit i) = mm (pcLit i) (elt n)) →
    elt n ∈ Zlit := by
  intro n hn
  by_cases h : n < 1100
  · exact center_ok1 n h
  · have := center_ok2 (n - 1100) (by omega) (by omega)
    rwa [show 1100 + (n - 1100) = n by omega] at this

end CFSG.LeanEval.Ore.M3B.N3
