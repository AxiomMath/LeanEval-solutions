module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real
namespace DirichletWeylBound.PlusFrequencyPowers

/-- Fixed interior delta=1/4 gives H*X^(1/2)*T^(3/2), bounded without deleting height powers. -/
lemma envelope {q H T X L : ℝ} (hq : 1≤q) (hL : 0≤L) (_hH : 0≤H) (hHq : H≤q^(3*L))
    (hT : 1≤T) (hTq : T≤q) (hX : 0≤X) (hXH : X≤H) :
    H*X^(1/2 : ℝ)*T^(3/2 : ℝ)≤q^(6*L+2) := by
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have hx : X^(1/2 : ℝ)≤q^(3*L) := by
    calc
      _ ≤ (q^(3*L))^(1/2 : ℝ) := Real.rpow_le_rpow hX (hXH.trans hHq) (by norm_num)
      _ = q^(3*L*(1/2 : ℝ)) := (Real.rpow_mul hq0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have ht : T^(3/2 : ℝ)≤q^(2 : ℝ) :=
    (Real.rpow_le_rpow (by linarith) hTq (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hq (by norm_num))
  calc
    _ ≤ q^(3*L)*q^(3*L)*q^(2 : ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hq0,← Real.rpow_add hq0];congr 1;ring

lemma decay {q A κ U Y : ℝ} (hq : 0<q) (hA : 0≤A) (hU : 0<U)
    (hY : U*q^κ≤Y) : (1+Y/U)^(-A)≤q^(-κ*A) := by
  have hpow := Real.rpow_pos_of_pos hq κ
  have hr : q^κ≤1+Y/U := by
    have hh := (le_div_iff₀ hU).mpr (by simpa [mul_comm] using hY)
    linarith
  calc
    _ ≤ (q^κ)^(-A) := Real.rpow_le_rpow_of_nonpos hpow hr (by linarith)
    _ = _ := by rw [← Real.rpow_mul hq.le];congr 1;ring

/-- Natural decay order is fixed before q, character, height and all physical scales. -/
theorem exists_order {L κ B : ℝ} (hκ : 0<κ) :
    ∃ N : ℕ, 10*L+3+B≤κ*((N : ℝ)+1) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((10*L+3+B)/κ)
  refine ⟨N,?_⟩
  have hh := (div_le_iff₀ hκ).mp hN
  nlinarith

lemma saving {q L κ B : ℝ} {N : ℕ} (hq : 1≤q) (hN : 10*L+3+B≤κ*((N : ℝ)+1)) :
    q*q^(10*L+2-κ*((N : ℝ)+1))≤q^(-B) := by
  have hq0 : 0<q := zero_lt_one.trans_le hq
  calc
    _ = q^(10*L+3-κ*((N : ℝ)+1)) := by
      conv_lhs => lhs;rw [← Real.rpow_one q]
      rw [← Real.rpow_add hq0];congr 1;ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq (by linarith)

end DirichletWeylBound.PlusFrequencyPowers
