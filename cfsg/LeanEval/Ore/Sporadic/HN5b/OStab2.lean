module

public import LeanEval.Ore.Sporadic.HN5b.OStab

/-! `Kp` is the stabiliser of lane `0` in the `Ω₂` action. -/

public section

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native Matrix CFSG.KC.Benes

theorem lane_k1 : laneWord k1w 0 = 0 := by decide +kernel
theorem lane_k2 : laneWord k2w 0 = 0 := by decide +kernel

/-- lane `0` -/
@[expose] def lane0 : Fin 1539000 := ⟨0, by decide⟩

theorem k1_fix : k1 • lane0 = lane0 := by
  apply Fin.ext
  have := ev_lane k1w (by decide) lane0
  simpa [k1, lane0, lane_k1] using this

theorem k2_fix : k2 • lane0 = lane0 := by
  apply Fin.ext
  have := ev_lane k2w (by decide) lane0
  simpa [k2, lane0, lane_k2] using this

theorem Kp_le_stab : Kp ≤ MulAction.stabilizer JH lane0 := by
  unfold Kp
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact k1_fix
  · exact k2_fix

end HN5b
