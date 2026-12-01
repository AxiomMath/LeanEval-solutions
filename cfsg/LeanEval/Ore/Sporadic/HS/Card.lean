module

public import CFSG.Sporadic.Bridge.HSSurj
public import LeanEval.Ore.Sporadic.HS.Mat

/-! # HS: order of the model

The model `G0` of the Higman–Sims group has order `44352000` and is isomorphic to the native carrier.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2

/-- The model `G0` of the Higman–Sims group has order `44352000`. -/
theorem card_G0 : Nat.card G0 = 44352000 := by
  have e := CFSG.Sporadic.Bridge.HS.nativeEquiv
  rw [← Nat.card_congr e.toEquiv]
  exact CFSG.Sporadic.HS.card_HS

/-- The native carrier is isomorphic to `J hsData`. -/
noncomputable def nativeEquivG0 : CFSG.Blueprint.NativeSporadic.HS ≃* G0 :=
  CFSG.Sporadic.Bridge.HS.nativeEquiv

end CFSG.LeanEval.Ore.HS
