import Mathlib
import LeanEval.Chowla.ChowlaDraft.ChowlaParameters
import LeanEval.Chowla.ChowlaDraft.UniformAffineBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Uniform affine cancellation under the sharp explicit field-size condition. -/
namespace ChowlaAndTwinPrimeOverFqT

/-- Strict field-size slack gives character parameters before any affine data. -/
theorem exists_short_character_parameters {C q : ℝ} (hC : 1 ≤ C)
    (hq : (C*Real.exp 1)^2 < q) :
    ∃ η β : ℝ, 0<η ∧ η≤1 ∧ 0<β ∧ β<1/2 ∧ η*C<1 ∧
      Real.exp 1/η ≤ q^((1 : ℝ)/2-β) := by
  have hC0 : 0< C := lt_of_lt_of_le zero_lt_one hC
  have he : 0< Real.exp 1 := Real.exp_pos 1
  let c := C*Real.exp 1
  have hc : 0< c := mul_pos hC0 he
  have hq0 : 0< q := lt_of_le_of_lt (sq_nonneg c) hq
  have hcs : c< Real.sqrt q := Real.lt_sqrt_of_sq_lt hq
  let B := (c+Real.sqrt q)/2
  have hcB : c< B := by dsimp [B]; linarith
  have hB : 0< B := hc.trans hcB
  have hBs : B< Real.sqrt q := by dsimp [B]; linarith
  have hBq : B^2< q := by nlinarith [Real.sq_sqrt hq0.le]
  let η := Real.exp 1/B
  have hη : 0<η := div_pos he hB
  have hec : Real.exp 1≤ c := by dsimp [c]; nlinarith
  have hη1 : η≤1 := (div_le_one hB).mpr (hec.trans hcB.le)
  have hηC : η*C<1 := by
    have h : η*C = c/B := by
      show Real.exp 1 / B * C = C * Real.exp 1 / B
      ring
    rw [h]
    exact (div_lt_one hB).mpr hcB
  have heη : Real.exp 1/η=B := by dsimp [η]; field_simp
  obtain ⟨β,hβ,hβhalf,hfield⟩ := exists_positive_exponent_saving hB hBq
  refine ⟨η,β,hη,hη1,hβ,hβhalf,hηC,?_⟩
  apply exp_div_le_rpow_of_field_bound hη hβhalf
  simpa only [heη] using hfield.le

open _root_.Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Sharp field-size threshold for uniform monic coprime affine cancellation.
The saving and implied constant precede all degrees and affine polynomials. -/
theorem exists_uniform_affine_power_saving_of_card_gt
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p) (i₀ : ι)
    (A H : ℝ) (hA : 0≤ A) (hH : 0≤ H)
    (hq : ((p : ℝ)*(Fintype.card ι : ℝ)*Real.exp 1*max (1+2*H) (A+H))^2 < Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∀ (d : ℕ), 0< d → ∀ (a M : ι → F[X]),
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ) ≤ A*d) →
      (∀ i, ((M i).natDegree : ℝ) ≤ H*d) →
      (∀ i, (a i).natDegree ≠ d+(M i).natDegree) →
      (∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (a i+f.val*M i)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  let D : ℝ := max (1+2*H) (A+H)
  have hD : 1≤ D := by dsimp [D]; exact le_trans (by linarith) (le_max_left _ _)
  have hp2 : (2 : ℝ)≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ)< p := by linarith
  have hk : (1 : ℝ)≤ Fintype.card ι := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  have hpk : 1≤(p : ℝ)*(Fintype.card ι : ℝ) := by nlinarith
  have hC : 1≤(p : ℝ)*(Fintype.card ι : ℝ)*D := by nlinarith
  have hfield : ((p : ℝ)*(Fintype.card ι : ℝ)*D*Real.exp 1)^2 < Nat.card F := by
    convert hq using 1
    dsimp [D]
    ring
  obtain ⟨η,β,hη,hη1,hβ,hβhalf,hsize,hscale⟩ := exists_short_character_parameters hC hfield
  apply exists_uniform_affine_power_saving_sharp hbound hp i₀ A H hA hH hη hη1 hβ hβhalf hscale
  apply (le_div_iff₀ hp0).mpr
  change η*(Fintype.card ι : ℝ)*D*(p : ℝ)≤1
  nlinarith [hsize.le]

end ChowlaAndTwinPrimeOverFqT
