module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FixedFiberDecay

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Numerical absorption of the overlap, principal, and nonprincipal fiber contributions. -/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Asymptotics

/-- A cutoff below the derivative-distribution range, within one of the desired real slope. -/
noncomputable def uniformOverlapCutoff (p : ℕ) (ρ : ℝ) (d : ℕ) : ℕ :=
  min ⌊ρ*(d : ℝ)⌋₊ ((d-1)/p)

/-- The cutoff `uniformOverlapCutoff p ρ d` lies between `ρ d - 1` and `ρ d` and is at most `(d + p - 1)/p`. -/
theorem uniformOverlapCutoff_bounds {p : ℕ} (hp : 0< p) {ρ : ℝ}
    (hρ : 0≤ρ) (hρp : ρ≤1/(p : ℝ)) (d : ℕ) :
    ρ*(d : ℝ)-1 ≤ (uniformOverlapCutoff p ρ d : ℝ) ∧
      (uniformOverlapCutoff p ρ d : ℝ) ≤ ρ*(d : ℝ) ∧
      uniformOverlapCutoff p ρ d ≤ (d+p-1)/p := by
  have hpR : (0 : ℝ)< p := by exact_mod_cast hp
  have hJ : (d : ℝ)/(p : ℝ) ≤ (((d-1)/p : ℕ) : ℝ)+1 := by
    apply (div_le_iff₀ hpR).mpr
    have hn : d ≤ ((d-1)/p+1)*p := by
      have h := Nat.lt_div_mul_add (a := d-1) hp
      rw [Nat.add_mul, one_mul]
      omega
    exact_mod_cast hn
  have hρd : ρ*(d : ℝ) ≤ (d : ℝ)/(p : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right hρp (Nat.cast_nonneg d)
  have hfloor := Nat.lt_floor_add_one (ρ*(d : ℝ))
  refine ⟨?_, ?_, ?_⟩
  · unfold uniformOverlapCutoff
    rw [Nat.cast_min]
    exact le_min (by linarith) (by linarith)
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hρ (Nat.cast_nonneg d)))
  · exact (min_le_right _ _).trans (Nat.div_le_div_right (by omega))

/-- The selected cutoff lies in the range where the natural minimum is exactly itself. -/
theorem min_uniformOverlapCutoff (p : ℕ) (ρ : ℝ) (d : ℕ) :
    min (uniformOverlapCutoff p ρ d) ((d-1)/p) = uniformOverlapCutoff p ρ d :=
  min_eq_left (min_le_right _ _)

/-- The three exceptional/good contributions have explicit exponential rates,
with the exact natural floor and ceiling cutoffs. -/
theorem uniform_fiber_envelope_le {p : ℕ} {q ρ γ β A B C : ℝ}
    (hp : 0< p) (hq : 1< q) (hρ : 0≤ρ) (hρp : ρ≤1/(p : ℝ)) (hβ : 0≤β)
    (hA : 0≤ A) (hB : 0≤ B) (hC : 0≤ C) (d : ℕ) :
    A*q^((1+γ)*(d : ℝ)-(uniformOverlapCutoff p ρ d : ℝ)) +
      B*q^((1/2+γ)*(d : ℝ)+(((d+p-1)/p : ℕ) : ℝ)) +
      C*q^((d : ℝ)+(uniformOverlapCutoff p ρ d : ℝ)-β*(((d+p-1)/p : ℕ) : ℝ)) ≤
    (A*q)*q^((1+γ-ρ)*(d : ℝ)) +
      (B*q)*q^((1/2+γ+1/(p : ℝ))*(d : ℝ)) +
      C*q^((1+ρ-β/(p : ℝ))*(d : ℝ)) := by
  have hq0 : 0< q := lt_trans zero_lt_one hq
  have hL := uniformOverlapCutoff_bounds hp hρ hρp d
  have ht := ceil_div_cast_bounds hp d
  apply add_le_add
  · apply add_le_add
    · calc
        _ ≤ A*q^((1+γ-ρ)*(d : ℝ)+1) := by
          apply mul_le_mul_of_nonneg_left _ hA
          apply Real.rpow_le_rpow_of_exponent_le hq.le
          nlinarith [hL.1]
        _ = _ := by rw [Real.rpow_add hq0, Real.rpow_one]; ring
    · calc
        _ ≤ B*q^((1/2+γ+1/(p : ℝ))*(d : ℝ)+1) := by
          apply mul_le_mul_of_nonneg_left _ hB
          apply Real.rpow_le_rpow_of_exponent_le hq.le
          simp only [div_eq_mul_inv] at ht ⊢
          nlinarith [ht.2]
        _ = _ := by rw [Real.rpow_add hq0, Real.rpow_one]; ring
  · apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have h := mul_le_mul_of_nonneg_left ht.1 hβ
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith [hL.2.1]

/-- Positive gaps for all three contributions imply little-o for any sequence with
the uniform envelope. No arithmetic cancellation is assumed implicitly. -/
theorem isLittleO_of_uniform_fiber_envelope {E : Type*} [Norm E] (a : ℕ → E)
    {p : ℕ} {q ρ γ β A B C : ℝ} (hp : 0< p) (hq : 1< q)
    (hρ : 0≤ρ) (hρp : ρ≤1/(p : ℝ)) (hβ : 0≤β)
    (hγρ : γ<ρ) (hprincipal : 1/2+γ+1/(p : ℝ)<1) (hgood : ρ<β/(p : ℝ))
    (hA : 0≤ A) (hB : 0≤ B) (hC : 0≤ C)
    (ha : ∀ᶠ d : ℕ in atTop,
      ‖a d‖ ≤ A*q^((1+γ)*(d : ℝ)-(uniformOverlapCutoff p ρ d : ℝ)) +
        B*q^((1/2+γ)*(d : ℝ)+(((d+p-1)/p : ℕ) : ℝ)) +
        C*q^((d : ℝ)+(uniformOverlapCutoff p ρ d : ℝ)-β*(((d+p-1)/p : ℕ) : ℝ))) :
    a =o[atTop] (fun d : ℕ => q^d) := by
  have h1 : (fun d : ℕ => (A*q)*q^((1+γ-ρ)*(d : ℝ))) =o[atTop]
      (fun d : ℕ => q^d) := by
    simpa only [pow_zero, one_mul, Real.rpow_natCast] using
      (isLittleO_nat_pow_mul_rpow hq (by linarith : 1+γ-ρ<1) 0).const_mul_left (A*q)
  have h2 : (fun d : ℕ => (B*q)*q^((1/2+γ+1/(p : ℝ))*(d : ℝ))) =o[atTop]
      (fun d : ℕ => q^d) := by
    simpa only [pow_zero, one_mul, Real.rpow_natCast] using
      (isLittleO_nat_pow_mul_rpow hq hprincipal 0).const_mul_left (B*q)
  have h3 : (fun d : ℕ => C*q^((1+ρ-β/(p : ℝ))*(d : ℝ))) =o[atTop]
      (fun d : ℕ => q^d) := by
    simpa only [pow_zero, one_mul, Real.rpow_natCast] using
      (isLittleO_nat_pow_mul_rpow hq (by linarith : 1+ρ-β/(p : ℝ)<1) 0).const_mul_left C
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [ha, ((h1.add h2).add h3).bound hc] with d hd hdecay
  exact (hd.trans (uniform_fiber_envelope_le hp hq hρ hρp hβ hA hB hC d)).trans
    ((le_abs_self _).trans hdecay)

/-- A common positive saving is chosen before all multiplicative constants and degrees. -/
theorem exists_uniform_fiber_saving {p : ℕ} {q ρ γ β : ℝ}
    (hp : 0< p) (hq : 1< q) (hρ : 0≤ρ) (hρp : ρ≤1/(p : ℝ)) (hβ : 0≤β)
    (hγρ : γ<ρ) (hprincipal : 1/2+γ+1/(p : ℝ)<1) (hgood : ρ<β/(p : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ A B C : ℝ, 0≤ A → 0≤ B → 0≤ C → ∀ d : ℕ,
      A*q^((1+γ)*(d : ℝ)-(uniformOverlapCutoff p ρ d : ℝ)) +
        B*q^((1/2+γ)*(d : ℝ)+(((d+p-1)/p : ℕ) : ℝ)) +
        C*q^((d : ℝ)+(uniformOverlapCutoff p ρ d : ℝ)-β*(((d+p-1)/p : ℕ) : ℝ)) ≤
      (A*q+B*q+C)*q^((1-δ)*(d : ℝ)) := by
  let δ := min (ρ-γ) (min (1/2-γ-1/(p : ℝ)) (β/(p : ℝ)-ρ))
  have hδ : 0<δ := lt_min (sub_pos.mpr hγρ)
    (lt_min (by linarith) (sub_pos.mpr hgood))
  have hδ1 : δ≤ρ-γ := min_le_left _ _
  have hδ2 : δ≤1/2-γ-1/(p : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ≤β/(p : ℝ)-ρ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun A B C hA hB hC d => ?_⟩
  have hd : (0 : ℝ)≤ d := Nat.cast_nonneg d
  apply (uniform_fiber_envelope_le hp hq hρ hρp hβ hA hB hC d).trans
  calc
    _ ≤ (A*q)*q^((1-δ)*(d : ℝ)) +
        (B*q)*q^((1-δ)*(d : ℝ)) + C*q^((1-δ)*(d : ℝ)) := by
      apply add_le_add
      · apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (by linarith))
          apply Real.rpow_le_rpow_of_exponent_le hq.le
          nlinarith
        · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (by linarith))
          apply Real.rpow_le_rpow_of_exponent_le hq.le
          nlinarith
      · apply mul_le_mul_of_nonneg_left _ hC
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        nlinarith
    _ = _ := by ring

end ChowlaAndTwinPrimeOverFqT
