module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourierSums

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryFourierRows

open Complex Finset AddChar

variable {q : ℕ} [NeZero q]

/-- A character row transforms to the actual shifted Gauss sum, without a primitivity premise. -/
theorem character_row (K : ZMod q → ZMod q → ℂ) (c : ZMod q)
    (κ : DirichletCharacter ℂ q) (B : ℂ) (h : ∀ d, K c d = κ d * B) (k : ZMod q) :
    BoundaryPartialFourier.value q K c k =
      gaussSum κ (ZMod.stdAddChar.mulShift (-k)) * B / (q : ℂ) := by
  unfold BoundaryPartialFourier.value
  simp_rw [h]
  rw [show (∑ d : ZMod q, κ d * B * ZMod.stdAddChar (-(k*d))) =
      (∑ d : ZMod q, κ d * ZMod.stdAddChar (-(k*d))) * B by
    rw [Finset.sum_mul]
    congr 1
    ext d
    ring]
  rw [BoundaryFourierSums.character_sum]
  ring

/-- The normalized transform of a constant row is supported exactly at frequency zero. -/
theorem constant_row (K : ZMod q → ZMod q → ℂ) (c : ZMod q)
    (B : ℂ) (h : ∀ d, K c d = B) (k : ZMod q) :
    BoundaryPartialFourier.value q K c k = if k = 0 then B else 0 := by
  unfold BoundaryPartialFourier.value
  simp_rw [h]
  rw [← Finset.mul_sum, BoundaryFourierSums.additive_sum]
  split_ifs with hk
  · have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    field_simp
  · simp

/-- The two-stratum boundary classification gives the exact horizontal Fourier formula. -/
theorem two_strata (K : ZMod q → ZMod q → ℂ) (κ : DirichletCharacter ℂ q)
    (B01 B10 : ℂ)
    (h : ∀ c d, K c d = if c = 0 then κ d * B01 else κ⁻¹ c * B10)
    (c k : ZMod q) :
    BoundaryPartialFourier.value q K c k =
      if c = 0 then gaussSum κ (ZMod.stdAddChar.mulShift (-k)) * B01 / (q : ℂ)
      else if k = 0 then κ⁻¹ c * B10 else 0 := by
  by_cases hc : c = 0
  · rw [ite_eq_left hc]
    exact character_row K c κ B01 (fun d => by rw [h, ite_eq_left hc]) k
  · rw [ite_eq_right hc]
    exact constant_row K c (κ⁻¹ c * B10) (fun d => by rw [h, ite_eq_right hc]) k

/-- A units-supported constant row gives the actual Ramanujan sum with q normalization. -/
theorem units_row (K : ZMod q → ZMod q → ℂ) (c : ZMod q)
    (B : ℂ) (h : ∀ d, K c d = if IsUnit d then B else 0) (k : ZMod q) :
    BoundaryPartialFourier.value q K c k = BoundaryFourierSums.ramanujan k * B / (q : ℂ) := by
  unfold BoundaryPartialFourier.value BoundaryFourierSums.ramanujan
  simp_rw [h]
  rw [Finset.sum_mul]
  have he : (∑ d : ZMod q, (if IsUnit d then B else 0) * ZMod.stdAddChar (-(k*d))) =
      ∑ d : ZMod q, (if IsUnit d then ZMod.stdAddChar (-(k*d)) else 0) * B := by
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> ring
  rw [he]
  ring

end DirichletWeylBound.BoundaryFourierRows
