module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourierRows

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryCRTGauss

open Complex BoundaryPartialFourier BoundaryPartialFourierDecomposition BoundaryCRTSlice
  CompleteCharacterSumCRT

/-- The local axis row has its exact shifted-Gauss Fourier value. -/
theorem axis_fourier {m : ℕ} [NeZero m] (κ : DirichletCharacter ℂ m) (c k : ZMod m) :
    value m (axis κ) c k = if c=0 then gaussSum κ (ZMod.stdAddChar.mulShift (-k))/(m:ℂ) else 0 := by
  by_cases hc : c=0
  · rw [ite_eq_left hc]
    simpa only [mul_one] using BoundaryFourierRows.character_row (axis κ) c κ 1
      (fun d => by simp only [axis, hc, ite_true, mul_one]) k
  · rw [ite_eq_right hc]
    simpa only [ite_self] using BoundaryFourierRows.constant_row (axis κ) c 0
      (fun d => by simp only [axis, hc, ite_false]) k

/-- The local transverse row is supported at zero horizontal frequency. -/
theorem transverse_fourier {m : ℕ} [NeZero m] (κ : DirichletCharacter ℂ m) (c k : ZMod m) :
    value m (transverse κ) c k = if c=0 then 0 else if k=0 then κ⁻¹ c else 0 := by
  have h := BoundaryFourierRows.constant_row (transverse κ) c (if c=0 then 0 else κ⁻¹ c)
    (fun d => rfl) k
  by_cases hc : c=0 <;> simpa only [hc, ite_true, ite_false, ite_self] using h

/-- Recursive CRT Fourier coefficient with the exact local Gauss/delta factors evaluated. -/
theorem explicit {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ) (κ : DirichletCharacter ℂ m)
    (hV : ∀ c₂ d₂ c₁ d₁,
      leftSlice (ZMod.chineseRemainder h) K c₂ d₂ c₁ d₁ =
        if c₁=0 then κ d₁*leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 0 1
        else κ⁻¹ c₁*leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 1 0)
    (c k : ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    let k₁ := (↑(leftCrossUnit h)⁻¹ : ZMod m) * (e k).1
    let k₂ := (↑(rightCrossUnit h)⁻¹ : ZMod n) * (e k).2
    value (m*n) K c k = if (e c).1=0 then
      (gaussSum κ (ZMod.stdAddChar.mulShift (-k₁))/(m:ℂ)) *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 0 1) (e c).2 k₂
      else if k₁=0 then κ⁻¹ (e c).1 *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 1 0) (e c).2 k₂ else 0 := by
  rw [two_strata h K κ hV, axis_fourier, transverse_fourier]
  dsimp only
  split_ifs <;> simp only [zero_mul, zero_add, add_zero]

end DirichletWeylBound.BoundaryCRTGauss
