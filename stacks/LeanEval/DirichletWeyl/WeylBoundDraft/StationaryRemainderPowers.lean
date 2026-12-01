module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real
namespace DirichletWeylBound.StationaryRemainderPowers

/-- True local X decay absorbs the complete coarse polynomial physical envelope. -/
lemma pointwise (N : ℕ) {q H T X L κ : ℝ} (hq : 1≤q) (_hH : 0≤H) (hHq : H≤q^(3*L))
    (hT : 0≤T) (hTq : T≤q) (hX : q^κ≤X) :
    H*T^2*X^(-2-(N : ℝ))≤q^(3*L+2-κ*((N : ℝ)+2)) := by
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have hqκ : 0<q^κ := Real.rpow_pos_of_pos hq0 _
  have hX0 : 0<X := hqκ.trans_le hX
  have he : X^(-2-(N : ℝ))≤(q^κ)^(-2-(N : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hqκ hX (by have := Nat.cast_nonneg (α := ℝ) N;linarith)
  calc
    _ ≤ q^(3*L)*q^2*((q^κ)^(-2-(N : ℝ))) := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_add hq0,← Real.rpow_mul hq0.le,← Real.rpow_add hq0]
      congr 1
      ring

/-- Expansion order is chosen before conductor, character and all physical scales. -/
theorem exists_order {L κ B : ℝ} (hκ : 0<κ) :
    ∃ N : ℕ, 7*L+3+B≤κ*((N : ℝ)+2) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((7*L+3+B)/κ)
  refine ⟨N,?_⟩
  have h := (div_le_iff₀ hκ).mp hN
  nlinarith

lemma saving {q L κ B : ℝ} {N : ℕ} (hq : 1≤q) (hN : 7*L+3+B≤κ*((N : ℝ)+2)) :
    q*q^(7*L+2-κ*((N : ℝ)+2))≤q^(-B) := by
  have hq0 : 0<q := zero_lt_one.trans_le hq
  calc
    _ = q^(7*L+3-κ*((N : ℝ)+2)) := by
      conv_lhs => lhs;rw [← Real.rpow_one q]
      rw [← Real.rpow_add hq0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq (by linarith)

end DirichletWeylBound.StationaryRemainderPowers
