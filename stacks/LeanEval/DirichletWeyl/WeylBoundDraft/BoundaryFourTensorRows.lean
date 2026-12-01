module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Basic.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryFourTensorRows

open Complex

/-- The primitive zero-coordinate local row at modulus four. -/
noncomputable def zeroRow (c d : ZMod 4) : ℂ :=
  if c = 0 then (if IsUnit d then 1 else 0) else 0

/-- The unit first-coordinate local row at modulus four. -/
noncomputable def unitRow (c _d : ZMod 4) : ℂ := if IsUnit c then 1 else 0

/-- The primitive middle local row at modulus four. -/
noncomputable def middleRow (c d : ZMod 4) : ℂ :=
  if c = 2 then (if IsUnit d then 1 else 0) else 0

/-- Inverse units coincide with themselves modulo four. -/
theorem unit_inverse (u : (ZMod 4)ˣ) : (↑u⁻¹ : ZMod 4) = (u : ZMod 4) := by
  have h : ∀ u : (ZMod 4)ˣ, (↑u⁻¹ : ZMod 4) = (u : ZMod 4) := by decide +kernel
  exact h u

/-- The three genuine boundary strata expand as three distinct basis rows. -/
theorem classification_sum (A B C : ℂ) (c d : ZMod 4) :
    (if IsUnit c then B else if IsUnit d then (if c = 0 then A else C) else 0) =
      zeroRow c d * A + unitRow c d * B + middleRow c d * C := by
  have h0 : ¬IsUnit (0 : ZMod 4) := by decide +kernel
  have h2 : ¬IsUnit (2 : ZMod 4) := by decide +kernel
  have h20 : (2 : ZMod 4) ≠ 0 := by decide +kernel
  by_cases hc : IsUnit c
  · have hc0 : c ≠ 0 := fun he => h0 (he ▸ hc)
    have hc2 : c ≠ 2 := fun he => h2 (he ▸ hc)
    simp [zeroRow, unitRow, middleRow, hc, hc0, hc2]
  · have hcases : ∀ a : ZMod 4, ¬IsUnit a → a = 0 ∨ a = 2 := by decide +kernel
    rcases hcases c hc with rfl | rfl
    · by_cases hd : IsUnit d <;> simp [zeroRow, unitRow, middleRow, h0, h20.symm, hd]
    · by_cases hd : IsUnit d <;> simp [zeroRow, unitRow, middleRow, h2, h20, hd]

/-- The zero-row basis selects only the original zero-row constant. -/
theorem at_zero : (zeroRow 0 1, unitRow 0 1, middleRow 0 1) = (1, 0, 0) := by
  have h0 : ¬IsUnit (0 : ZMod 4) := by decide +kernel
  have h02 : (0 : ZMod 4) ≠ 2 := by decide +kernel
  simp [zeroRow, unitRow, middleRow, h0, h02]

/-- The unit-row basis selects only the original transverse constant. -/
theorem at_unit : (zeroRow 1 0, unitRow 1 0, middleRow 1 0) = (0, 1, 0) := by
  have h10 : (1 : ZMod 4) ≠ 0 := by decide +kernel
  have h12 : (1 : ZMod 4) ≠ 2 := by decide +kernel
  simp [zeroRow, unitRow, middleRow, h10, h12]

/-- The middle-row basis selects its own constant independently. -/
theorem at_middle : (zeroRow 2 1, unitRow 2 1, middleRow 2 1) = (0, 0, 1) := by
  have h2 : ¬IsUnit (2 : ZMod 4) := by decide +kernel
  have h20 : (2 : ZMod 4) ≠ 0 := by decide +kernel
  simp [zeroRow, unitRow, middleRow, h2, h20]

end DirichletWeylBound.BoundaryFourTensorRows
