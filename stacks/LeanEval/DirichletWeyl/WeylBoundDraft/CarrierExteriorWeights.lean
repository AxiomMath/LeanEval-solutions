module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set MeasureTheory
namespace DirichletWeylBound.CarrierExteriorWeights

/-- Fixed integrable exterior majorant on the genuine whole v-line. -/
def base (v : ℝ) : ℝ := ((1+|v|)^2)⁻¹

lemma integrable_base : Integrable base := by
  have h := integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)
  convert h using 1
  funext v
  dsimp [base]
  rw [Real.rpow_neg (by positivity)]
  norm_num

lemma tail_bound {Δ δ v : ℝ} (hΔ : 1≤Δ) (hδ : 0<δ) (hv : δ≤|v|) (M : ℕ) :
    ((1+Δ*|v|)^(M+2))⁻¹≤((Δ*δ)^M)⁻¹*base v := by
  have hΔ0 : 0<Δ := by linarith
  have h₁ : Δ*δ≤1+Δ*|v| := by nlinarith
  have h₂ : 1+|v|≤1+Δ*|v| := by nlinarith [abs_nonneg v]
  have hp : (Δ*δ)^M*(1+|v|)^2≤(1+Δ*|v|)^(M+2) := by
    rw [pow_add]
    gcongr
  have hh := one_div_le_one_div_of_le (by positivity : 0<(Δ*δ)^M*(1+|v|)^2) hp
  simpa only [one_div,mul_inv_rev,base,mul_comm] using hh

/-- A bounded cutoff vanishing near zero inherits arbitrary width decay in a fixed L1 majorant. -/
lemma cutoff_bound {κ : ℝ → ℂ} {L Δ δ : ℝ} (hL : 0≤L) (hΔ : 1≤Δ) (hδ : 0<δ)
    (hκ : ∀v,‖κ v‖≤L) (hz : ∀v,|v|<δ → κ v=0) (M : ℕ) (v : ℝ) :
    ‖κ v‖/(1+Δ*|v|)^(M+2)≤(L/(Δ*δ)^M)*base v := by
  by_cases hv : δ≤|v|
  · rw [div_eq_mul_inv]
    calc
      _ ≤ L*(((Δ*δ)^M)⁻¹*base v) := mul_le_mul (hκ v) (tail_bound hΔ hδ hv M) (by positivity) hL
      _ = _ := by ring
  · rw [hz v (lt_of_not_ge hv),norm_zero,zero_div]
    dsimp [base]
    positivity

end DirichletWeylBound.CarrierExteriorWeights
