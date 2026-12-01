module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourTensorRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourierRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryCRTFourDecomposition

open Complex BoundaryPartialFourier BoundaryPartialFourierDecomposition BoundaryCRTSlice
  CompleteCharacterSumCRT BoundaryFourTensorRows

/-- The genuine zero-coordinate basis has its exact Ramanujan transform. -/
theorem zeroRow_fourier (c k : ZMod 4) :
    value 4 zeroRow c k = if c = 0 then BoundaryFourierSums.ramanujan k / 4 else 0 := by
  by_cases hc : c = 0
  · rw [ite_eq_left hc]
    simpa using BoundaryFourierRows.units_row zeroRow c 1
      (fun d => by simp only [zeroRow, ite_eq_left hc]) k
  · rw [ite_eq_right hc]
    simpa using BoundaryFourierRows.constant_row zeroRow c 0
      (fun d => by simp only [zeroRow, ite_eq_right hc]) k

/-- The unit-coordinate basis transforms to the zero-frequency delta on unit rows. -/
theorem unitRow_fourier (c k : ZMod 4) :
    value 4 unitRow c k = if IsUnit c then (if k = 0 then 1 else 0) else 0 := by
  rw [BoundaryFourierRows.constant_row unitRow c (if IsUnit c then 1 else 0) (fun _ => rfl) k]
  by_cases hc : IsUnit c <;> simp [hc]

/-- The genuine middle basis has its own Ramanujan transform. -/
theorem middleRow_fourier (c k : ZMod 4) :
    value 4 middleRow c k = if c = 2 then BoundaryFourierSums.ramanujan k / 4 else 0 := by
  by_cases hc : c = 2
  · rw [ite_eq_left hc]
    simpa using BoundaryFourierRows.units_row middleRow c 1
      (fun d => by simp only [middleRow, ite_eq_left hc]) k
  · rw [ite_eq_right hc]
    simpa using BoundaryFourierRows.constant_row middleRow c 0
      (fun d => by simp only [middleRow, ite_eq_right hc]) k

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- A three-stratum CRT classification gives three actual tensors, not a tensor assumption. -/
theorem tensor_sum (h : (4 : ℕ).Coprime n) (K : ZMod (4*n) → ZMod (4*n) → ℂ)
    (hV : ∀ c₂ d₂ c₁ d₁,
      leftSlice (ZMod.chineseRemainder h) K c₂ d₂ c₁ d₁ =
        if IsUnit c₁ then leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 1 0
        else if IsUnit d₁ then
          (if c₁ = 0 then leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 0 1
           else leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 2 1) else 0) :
    let e := ZMod.chineseRemainder h
    K = fun c d =>
      zeroRow (e c).1 (e d).1 * leftSlice e K (e c).2 (e d).2 0 1 +
      unitRow (e c).1 (e d).1 * leftSlice e K (e c).2 (e d).2 1 0 +
      middleRow (e c).1 (e d).1 * leftSlice e K (e c).2 (e d).2 2 1 := by
  let e := ZMod.chineseRemainder h
  funext c d
  have hv := hV (e c).2 (e d).2 (e c).1 (e d).1
  change leftSlice e K (e c).2 (e d).2 (e c).1 (e d).1 = _ at hv
  simp only [leftSlice, Prod.mk.eta, e.symm_apply_apply] at hv
  change K c d = _ at hv
  rw [hv]
  exact classification_sum _ _ _ _ _

/-- The normalized global transform is a sum of three products at the genuine CRT frequencies. -/
theorem fourier (h : (4 : ℕ).Coprime n) (K : ZMod (4*n) → ZMod (4*n) → ℂ)
    (hV : ∀ c₂ d₂ c₁ d₁,
      leftSlice (ZMod.chineseRemainder h) K c₂ d₂ c₁ d₁ =
        if IsUnit c₁ then leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 1 0
        else if IsUnit d₁ then
          (if c₁ = 0 then leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 0 1
           else leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 2 1) else 0)
    (c k : ZMod (4*n)) :
    let e := ZMod.chineseRemainder h
    let k₁ := (↑(leftCrossUnit h)⁻¹ : ZMod 4) * (e k).1
    let k₂ := (↑(rightCrossUnit h)⁻¹ : ZMod n) * (e k).2
    value (4*n) K c k =
      value 4 zeroRow (e c).1 k₁ *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 0 1) (e c).2 k₂ +
      value 4 unitRow (e c).1 k₁ *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 1 0) (e c).2 k₂ +
      value 4 middleRow (e c).1 k₁ *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 2 1) (e c).2 k₂ := by
  dsimp only
  conv_lhs => rw [tensor_sum h K hV]
  rw [add, add]
  rw [BoundaryPartialFourierCRT.tensor h zeroRow
      (fun c₂ d₂ => leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 0 1),
    BoundaryPartialFourierCRT.tensor h unitRow
      (fun c₂ d₂ => leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 1 0),
    BoundaryPartialFourierCRT.tensor h middleRow
      (fun c₂ d₂ => leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 2 1)]

/-- The local factors in the three-product formula are explicit delta and Ramanujan factors. -/
theorem fourier_explicit (h : (4 : ℕ).Coprime n) (K : ZMod (4*n) → ZMod (4*n) → ℂ)
    (hV : ∀ c₂ d₂ c₁ d₁,
      leftSlice (ZMod.chineseRemainder h) K c₂ d₂ c₁ d₁ =
        if IsUnit c₁ then leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 1 0
        else if IsUnit d₁ then
          (if c₁ = 0 then leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 0 1
           else leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 2 1) else 0)
    (c k : ZMod (4*n)) :
    let e := ZMod.chineseRemainder h
    let k₁ := (↑(leftCrossUnit h)⁻¹ : ZMod 4) * (e k).1
    let k₂ := (↑(rightCrossUnit h)⁻¹ : ZMod n) * (e k).2
    value (4*n) K c k =
      (if (e c).1 = 0 then BoundaryFourierSums.ramanujan k₁ / 4 else 0) *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 0 1) (e c).2 k₂ +
      (if IsUnit (e c).1 then (if k₁ = 0 then 1 else 0) else 0) *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 1 0) (e c).2 k₂ +
      (if (e c).1 = 2 then BoundaryFourierSums.ramanujan k₁ / 4 else 0) *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 2 1) (e c).2 k₂ := by
  dsimp only
  rw [fourier h K hV, zeroRow_fourier, unitRow_fourier, middleRow_fourier]

end DirichletWeylBound.BoundaryCRTFourDecomposition
