module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselSmoothSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PolynomialSubexponential

/-- A signed polynomial coefficient bound supplies every exponential majorant. -/
theorem of_bound {c : ℤ → ℂ} {C : ℝ} (hC : 0<C) (k : ℕ)
    (hc : ∀ n : ℤ, ‖c n‖≤C*|(n:ℝ)|^k) : FourierBesselSmoothSynthesis.Subexponential c := by
  intro δ hδ
  refine ⟨C*(k.factorial:ℝ)/δ^k,by positivity,fun n => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ*|(n:ℝ)|) (by positivity) k
  have hfac : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hh : |(n:ℝ)|^k ≤ (k.factorial:ℝ)/δ^k*Real.exp (δ*|(n:ℝ)|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hδ k)]
    have hb := (div_le_iff₀ hfac).mp h
    simpa only [mul_pow,mul_comm] using hb
  calc
    ‖c n‖ ≤ C*|(n:ℝ)|^k := hc n
    _ ≤ C*((k.factorial:ℝ)/δ^k*Real.exp (δ*|(n:ℝ)|)) := mul_le_mul_of_nonneg_left hh hC.le
    _ = _ := by ring

end DirichletWeylBound.PolynomialSubexponential
