module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real
namespace DirichletWeylBound.MinusRangePowers

lemma envelope {q H T L : ℝ} (hq : 0<q) (_hH : 0≤H) (hHq : H≤q^(3*L))
    (hT : 0≤T) (hTq : T≤q) : H*T^3≤q^(3*L+3) := by
  calc
    _ ≤ q^(3*L)*q^3 := by gcongr
    _ = _ := by rw [← Real.rpow_natCast q 3,← Real.rpow_add hq];norm_num

/-- Select all decay before conductor, character, height and dyadic scales. -/
theorem exists_order {L κ B : ℝ} (hκ : 0<κ) : ∃ N : ℕ,7*L+4+B≤κ*((N : ℝ)+1) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((7*L+4+B)/κ)
  refine ⟨N,?_⟩
  have hh := (div_le_iff₀ hκ).mp hN
  nlinarith

lemma saving {q L κ B : ℝ} {N : ℕ} (hq : 1≤q) (hN : 7*L+4+B≤κ*((N : ℝ)+1)) :
    q*q^(7*L+3-κ*((N : ℝ)+1))≤q^(-B) := by
  have hq0 : 0<q := zero_lt_one.trans_le hq
  calc
    _ = q^(7*L+4-κ*((N : ℝ)+1)) := by
      conv_lhs => lhs;rw [← Real.rpow_one q]
      rw [← Real.rpow_add hq0];congr 1;ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq (by linarith)

end DirichletWeylBound.MinusRangePowers
