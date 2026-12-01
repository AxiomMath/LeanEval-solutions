module

public import LeanEval.Ore.Sporadic.Co2.ClassCheck
public import CFSG.Sporadic.Bridge.Co2Surj

/-!
# Instantiation to the corpus Co2 data
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native
open CFSG.Sporadic.Co2.Native (co2Data)
open scoped Matrix

/-- The seed data of Co2. -/
@[expose] def DD : VecData := co2Data ()

theorem hBD : BaseFacts DD := CFSG.Sporadic.Bridge.Co2.baseFacts

noncomputable def eqvD : CFSG.Blueprint.NativeSporadic.Co2 ≃* J DD :=
  CFSG.Sporadic.Bridge.Co2.nativeEquiv

theorem card_JD : Nat.card (J DD) = 42305421312000 := by
  rw [← Nat.card_congr eqvD.toEquiv]
  exact CFSG.Sporadic.Co2.card_Co2

/-- the invariant bilinear form (rows; symmetric) -/
@[expose] def Mr : Array ℕ := #[204200, 143848, 1145256, 1050551, 3505640, 3355551, 824210, 2784639, 2044159, 3725416, 1360025, 3523221, 3310583, 3031478, 3452564, 2776640, 133429, 635299, 2125136, 172992, 24380, 326320]

@[expose] def Mt : List ℕ := Mr.toList

theorem hMt : Mt.toArray = transposeRows DD.d Mr := by decide +kernel
theorem hMl : Mt.length = DD.d := by decide +kernel
theorem hMrA : mulRows DD.d (mulRows DD.d DD.colsA Mr) DD.rowsA = Mr := by decide +kernel
theorem hMrB : mulRows DD.d (mulRows DD.d DD.colsB Mr) DD.rowsB = Mr := by decide +kernel

theorem hMr : ∀ g : J DD, (mat DD g)ᵀ * rowsMatrix DD.d Mr * mat DD g = rowsMatrix DD.d Mr :=
  formInv (D := DD) (Mr := Mr) hBD hMrA hMrB

end CFSG.LeanEval.Ore.Co2M
