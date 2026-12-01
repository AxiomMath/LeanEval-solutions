module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTSlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumCRT

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryPartialFourierCRT

open Complex BoundaryPartialFourier BoundaryCRTSlice CompleteCharacterSumCRT

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Exact double-sum CRT formula with both inverse cross-modulus frequency factors. -/
theorem double_sum (h : m.Coprime n) (K : ZMod (m*n) → ZMod (m*n) → ℂ)
    (c k : ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    value (m*n) K c k = (m : ℂ)⁻¹ * (n : ℂ)⁻¹ *
      ∑ d₁ : ZMod m, ∑ d₂ : ZMod n,
        K c (e.symm (d₁,d₂)) *
          ZMod.stdAddChar (-(((↑(leftCrossUnit h)⁻¹ : ZMod m) * (e k).1)*d₁)) *
          ZMod.stdAddChar (-(((↑(rightCrossUnit h)⁻¹ : ZMod n) * (e k).2)*d₂)) := by
  dsimp only
  let e := ZMod.chineseRemainder h
  have hp (d₁ : ZMod m) (d₂ : ZMod n) :
      ZMod.stdAddChar (-(k*e.symm (d₁,d₂))) =
        ZMod.stdAddChar (-(((↑(leftCrossUnit h)⁻¹ : ZMod m) * (e k).1)*d₁)) *
        ZMod.stdAddChar (-(((↑(rightCrossUnit h)⁻¹ : ZMod n) * (e k).2)*d₂)) := by
    rw [stdAddChar_crt h]
    simp only [map_neg, map_mul, RingEquiv.apply_symm_apply, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_mul, Prod.snd_mul, mul_neg, mul_assoc, e]
  unfold value
  rw [← Equiv.sum_comp e.symm.toEquiv]
  change ((m*n : ℕ) : ℂ)⁻¹ * (∑ d : ZMod m × ZMod n,
    K c (e.symm d) * ZMod.stdAddChar (-(k*e.symm d))) = _
  simp only [Fintype.sum_prod_type, hp, Nat.cast_mul, mul_inv_rev]
  simp_rw [← mul_assoc]
  ring

/-- A horizontal global transform is the iterated local transform of the actual CRT slices. -/
theorem iterated (h : m.Coprime n) (K : ZMod (m*n) → ZMod (m*n) → ℂ)
    (c k : ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    value (m*n) K c k =
      value n (fun c₂ d₂ => value m (leftSlice e K c₂ d₂)
        (e c).1 ((↑(leftCrossUnit h)⁻¹ : ZMod m) * (e k).1))
        (e c).2 ((↑(rightCrossUnit h)⁻¹ : ZMod n) * (e k).2) := by
  dsimp only
  rw [double_sum h]
  simp only [value, leftSlice, Prod.mk.eta, RingEquiv.symm_apply_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, mul_assoc]
  simp_rw [Finset.sum_mul]
  ring_nf

/-- Tensor-product rows factor into local Fourier values, with the genuine CRT frequencies. -/
theorem tensor (h : m.Coprime n) (K₁ : ZMod m → ZMod m → ℂ)
    (K₂ : ZMod n → ZMod n → ℂ) (c k : ZMod (m*n)) :
    let e := ZMod.chineseRemainder h
    value (m*n) (fun c d => K₁ (e c).1 (e d).1 * K₂ (e c).2 (e d).2) c k =
      value m K₁ (e c).1 ((↑(leftCrossUnit h)⁻¹ : ZMod m) * (e k).1) *
      value n K₂ (e c).2 ((↑(rightCrossUnit h)⁻¹ : ZMod n) * (e k).2) := by
  dsimp only
  rw [double_sum h]
  simp only [RingEquiv.apply_symm_apply, value]
  simp_rw [show ∀ a b x y : ℂ, a*b*x*y=(a*x)*(b*y) by intros; ring]
  rw [← Finset.sum_mul_sum]
  ring

end DirichletWeylBound.BoundaryPartialFourierCRT
