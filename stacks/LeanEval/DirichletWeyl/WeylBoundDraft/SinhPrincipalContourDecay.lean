module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SinhPrincipalContourDecay
open Real

/-- A radius proportional to the genuine scale converts both literal contour
losses into arbitrary inverse powers; the scalar interval contributes exactly nine powers. -/
lemma bound {K H B : ℝ}(hK : 1≤K)(hH : 2*K≤H)(hB : 0≤B)(A : ℕ) :
    (B*H)*(1+B*H)^8/Real.sqrt H/(H/(2*K))^(A+9)+1/H^A≤
      (B*(1+B)^8*(2*K)^(A+9)+1)/H^A := by
  have hK0 : 0<K := by linarith
  have hH1 : 1≤H := by linarith
  have hH0 : 0<H := by linarith
  have hs : 1≤Real.sqrt H := Real.one_le_sqrt.mpr hH1
  have hbase : 1+B*H≤(1+B)*H := by nlinarith only [hH1]
  have hnum : (B*H)*(1+B*H)^8≤B*(1+B)^8*H^9 := by
    calc
      _ ≤ (B*H)*((1+B)*H)^8 := by gcongr
      _ = _ := by ring
  have hb : (B*H)*(1+B*H)^8/Real.sqrt H/(H/(2*K))^(A+9)≤
      (B*(1+B)^8*(2*K)^(A+9))/H^A := by
    calc
      _ ≤ (B*H)*(1+B*H)^8/(H/(2*K))^(A+9) :=
        div_le_div_of_nonneg_right (div_le_self (by positivity) hs) (by positivity)
      _ ≤ (B*(1+B)^8*H^9)/(H/(2*K))^(A+9) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = _ := by
        rw [div_pow,pow_add]
        field_simp
  exact (add_le_add hb le_rfl).trans_eq (by ring)

end DirichletWeylBound.SinhPrincipalContourDecay
