module

public import LeanEval.Ore.Sporadic.B3B.Cls
public import LeanEval.Ore.Sporadic.B3B.P2Data

/-!
# B3B model: classification certificates (covered by one of the 54 conjugates of `j0`, or conjugate to a residual rep)

`clsCheck y jt rid up UW`: `jt < 54` means `y` commutes with the `jt`-th conjugate `JMS[jt]`; otherwise `y * B = B * rep`
for the conjugating word `B = UW[up]` and the representative with id `rid` (`0 = h12t, 1 = h24n, 2 = h60c`).
`jfacts`: `JMS[t] * Wm JWS[t] = Wm JWS[t] * j̄0`, i.e. `JMS[t] = B_t j̄0 B_t⁻¹`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

@[expose] def j0M : Mat8 := !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 2, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 2]
@[expose] def h12tM : Mat8 := !![2, 1, 2, 1, 1, 2, 2, 1; 2, 2, 1, 1, 1, 1, 1, 1; 2, 2, 1, 1, 2, 2, 2, 2; 2, 1, 2, 1, 2, 1, 1, 2; 2, 1, 0, 0, 0, 0, 2, 1; 2, 2, 0, 0, 0, 0, 1, 1; 0, 0, 1, 1, 2, 2, 0, 0; 0, 0, 2, 1, 2, 1, 0, 0]
@[expose] def h24nM : Mat8 := !![1, 2, 1, 2, 2, 1, 1, 2; 2, 2, 1, 1, 1, 1, 1, 1; 2, 2, 1, 1, 2, 2, 2, 2; 1, 2, 1, 2, 1, 2, 2, 1; 1, 2, 0, 0, 0, 0, 1, 2; 2, 2, 0, 0, 0, 0, 1, 1; 0, 0, 1, 1, 2, 2, 0, 0; 0, 0, 1, 2, 1, 2, 0, 0]
@[expose] def h60cM : Mat8 := !![1, 0, 0, 1, 0, 1, 2, 0; 2, 1, 1, 1, 2, 2, 2, 1; 2, 2, 1, 2, 2, 1, 2, 2; 1, 0, 0, 2, 0, 2, 2, 0; 0, 2, 1, 0, 1, 0, 0, 1; 2, 2, 2, 1, 1, 2, 2, 2; 2, 1, 2, 2, 1, 1, 2, 1; 0, 1, 1, 0, 1, 0, 0, 2]

theorem j0M_eq : j0M = ((j0bar : S) : G8).1 := j0bar_val.symm
theorem h12tM_eq : h12tM = ((h12t : S) : G8).1 := h12t_val.symm
theorem h24nM_eq : h24nM = ((h24n : S) : G8).1 := h24n_val.symm
theorem h60cM_eq : h60cM = ((h60c : S) : G8).1 := h60c_val.symm

@[expose] def repM (rid : ℕ) : Mat8 := if rid = 0 then h12tM else if rid = 1 then h24nM else h60cM
@[expose] def repS (rid : ℕ) : S := if rid = 0 then h12t else if rid = 1 then h24n else h60c

theorem repM_eq (rid : ℕ) : repM rid = ((repS rid : S) : G8).1 := by
  unfold repM repS
  split_ifs
  · exact h12tM_eq
  · exact h24nM_eq
  · exact h60cM_eq

theorem jfacts : ∀ t < 54, JMS.getD t 1 * Wm (JWS.getD t []) = Wm (JWS.getD t []) * j0M := by decide +kernel

@[expose] def clsCheck (y : Mat8) (jt rid up : ℕ) (UW : List (List ℕ)) : Bool :=
  if jt < 54 then decide (y * JMS.getD jt 1 = JMS.getD jt 1 * y)
  else decide (y * Wm (UW.getD up []) = Wm (UW.getD up []) * repM rid)

theorem cls_of_check {p : S} {jt rid up : ℕ} {UW : List (List ℕ)}
    (h : clsCheck ((p : G8) : Mat8) jt rid up UW = true) :
    (jt < 54 → Covered ⟨0, p⟩) ∧ (¬ jt < 54 → ∃ m : Mod, m * ⟨0, p⟩ * m⁻¹ = ⟨0, repS rid⟩) := by
  unfold clsCheck at h
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rw [if_pos hj] at h
    exact covered_of_comm (B := JWS.getD jt []) (Jm := JMS.getD jt 1)
      (by rw [jfacts jt hj, j0M_eq]) (of_decide_eq_true h)
  · rw [if_neg hj] at h
    exact resid_of (B := UW.getD up []) (by rw [← repM_eq]; exact of_decide_eq_true h)

end CFSG.LeanEval.Ore.B3B.H3a
