module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspJets

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaOddPolynomialEnvelope

/-- An explicit source-uniform envelope for any fixed polynomial degree in the majorant. -/
lemma one_add_exp_bound {b R : ℝ} (hb : 0<b) (hR : 0≤R) (n : ℕ) :
    (1+R)^n*Real.exp (-b*R)≤Real.exp b*(n.factorial:ℝ)/b^n := by
  have h := TernaryThetaCuspJets.polynomial_exp_bound hb (by linarith : 0≤1+R) n
  calc
    _ = Real.exp b*((1+R)^n*Real.exp (-b*(1+R))) := by
      rw [mul_left_comm,←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h (Real.exp_pos b).le

end DirichletWeylBound.TernaryThetaOddPolynomialEnvelope
