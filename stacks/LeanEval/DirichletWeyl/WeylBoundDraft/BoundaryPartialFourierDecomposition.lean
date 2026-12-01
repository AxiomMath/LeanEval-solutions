module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierCRT

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryPartialFourierDecomposition

open Complex BoundaryPartialFourier BoundaryCRTSlice CompleteCharacterSumCRT

/-- The horizontal axis local row. -/
noncomputable def axis {m : ℕ} (κ : DirichletCharacter ℂ m) (c d : ZMod m) : ℂ :=
  if c=0 then κ d else 0

/-- The complementary primitive local row. -/
noncomputable def transverse {m : ℕ} (κ : DirichletCharacter ℂ m) (c _d : ZMod m) : ℂ :=
  if c=0 then 0 else κ⁻¹ c

/-- Linearity of the literal normalized horizontal Fourier coefficient. -/
theorem add {q : ℕ} [NeZero q] (K L : ZMod q → ZMod q → ℂ) (c k : ZMod q) :
    value q (fun c d => K c d+L c d) c k = value q K c k+value q L c k := by
  simp only [value, add_mul, Finset.sum_add_distrib, mul_add]

/-- A two-stratum CRT boundary row is the sum of two actual tensor rows. -/
theorem two_strata {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ) (κ : DirichletCharacter ℂ m)
    (hV : ∀ c₂ d₂ c₁ d₁,
      leftSlice (ZMod.chineseRemainder h) K c₂ d₂ c₁ d₁ =
        if c₁=0 then κ d₁*leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 0 1
        else κ⁻¹ c₁*leftSlice (ZMod.chineseRemainder h) K c₂ d₂ 1 0)
    (c k : ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    let k₁ := (↑(leftCrossUnit h)⁻¹ : ZMod m) * (e k).1
    let k₂ := (↑(rightCrossUnit h)⁻¹ : ZMod n) * (e k).2
    value (m*n) K c k =
      value m (axis κ) (e c).1 k₁ *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 0 1) (e c).2 k₂ +
      value m (transverse κ) (e c).1 k₁ *
        value n (fun c₂ d₂ => leftSlice e K c₂ d₂ 1 0) (e c).2 k₂ := by
  classical
  let e := ZMod.chineseRemainder h
  let A : ZMod n → ZMod n → ℂ := fun c₂ d₂ => leftSlice e K c₂ d₂ 0 1
  let B : ZMod n → ZMod n → ℂ := fun c₂ d₂ => leftSlice e K c₂ d₂ 1 0
  have hK : K = fun c d => axis κ (e c).1 (e d).1 * A (e c).2 (e d).2 +
      transverse κ (e c).1 (e d).1 * B (e c).2 (e d).2 := by
    funext c d
    have hv := hV (e c).2 (e d).2 (e c).1 (e d).1
    change leftSlice e K (e c).2 (e d).2 (e c).1 (e d).1 = _ at hv
    simp only [leftSlice, Prod.mk.eta, e.symm_apply_apply] at hv
    change K c d = _ at hv
    rw [hv]
    by_cases hc : (e c).1=0 <;> simp only [axis, transverse, hc, ite_true, ite_false,
      zero_mul, zero_add, add_zero, A, B, leftSlice, e]
  change value (m*n) K c k = _
  conv_lhs => rw [hK]
  rw [add, BoundaryPartialFourierCRT.tensor h, BoundaryPartialFourierCRT.tensor h]

end DirichletWeylBound.BoundaryPartialFourierDecomposition
