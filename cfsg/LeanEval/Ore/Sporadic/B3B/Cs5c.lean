module

public import LeanEval.Ore.Sporadic.B3B.Cs5b
public import LeanEval.Ore.Sporadic.B3B.Cls2

/-!
# B3B model: classification of `C_S(f)` (40 elements): 32 are covered, 8 are conjugate to `h60c`
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

theorem L40_len : L40.length = 40 := by decide +kernel

theorem L40_cls_ok : (List.range 40).all (fun k =>
    clsCheck (L40.getD k 1) (QJT.getD k 54) (QRID.getD k 0) (QUP.getD k 0) QUW) = true := by
  decide +kernel

theorem L40_rid : (List.range 40).all (fun k => decide (QJT.getD k 54 < 54) || decide (QRID.getD k 0 = 2)) = true := by
  decide +kernel

theorem L40_cls {p : S} (h : ((p : G8) : Mat8) ∈ L40) :
    Covered ⟨0, p⟩ ∨ ∃ m : Mod, m * ⟨0, p⟩ * m⁻¹ = ⟨0, h60c⟩ := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 h
  have hk' : k < 40 := by rw [← L40_len]; exact hk
  have h1 := List.all_eq_true.1 L40_cls_ok k (List.mem_range.2 hk')
  have h2 := List.all_eq_true.1 L40_rid k (List.mem_range.2 hk')
  have hg : L40.getD k 1 = ((p : G8) : Mat8) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, e]
  rw [hg] at h1
  have hc := cls_of_check h1
  by_cases hj : QJT.getD k 54 < 54
  · exact Or.inl (hc.1 hj)
  · right
    have hr : QRID.getD k 0 = 2 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 hj
      · exact h2
    have := hc.2 hj
    rw [hr] at this
    simpa [repS] using this

end CFSG.LeanEval.Ore.B3B.H3a
