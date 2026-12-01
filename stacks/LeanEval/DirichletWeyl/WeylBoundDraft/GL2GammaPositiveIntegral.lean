module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaCentralIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex MeasureTheory Set Filter
open GL2AFEWeightDerivative

/-- An actual scaled integrand envelope on every positive even integer Mellin line. -/
theorem exists_scaledIntegrand_integer_line_bound (j k m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y → ∀ v : ℝ,
      ‖multiplier k (AFEWeight.line (2*(m : ℝ)) v) *
        GL2AFEWeight.integrand χ j t y (AFEWeight.line (2*(m : ℝ)) v)‖ ≤
        C*(1+|t|)^(2*j*m)*y^(-(2*(m : ℝ)))*GL2AFEWeight.envelope j (2*j*m+k) v := by
  obtain ⟨C,hC,hshift⟩ := GammaFactorShift.exists_gammaFactor_integer_shift m
  have hc : 0 < 2*(m : ℝ) := by exact_mod_cast (show 0 < 2*m by omega)
  have hK := lineConstant_pos k (2*(m : ℝ))
  let D := lineConstant k (2*(m : ℝ))*C^(2*j)*Real.exp (2*(j : ℝ)*(2*(m : ℝ))^2)/(2*(m : ℝ))
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro q χ t y hy v
  have hg (u w : ℝ) : ‖χ.gammaFactor (AFEWeight.criticalPoint u + AFEWeight.line (2*(m : ℝ)) w)‖ ≤
      C*(1+|u|)^(m : ℝ)*(1+|w|)^m*Real.exp (6*|w|)*‖χ.gammaFactor (AFEWeight.criticalPoint u)‖ := by
    have ha : AFEWeight.criticalPoint u + AFEWeight.line (2*(m : ℝ)) w =
        1/2+I*u+((2*m : ℕ) : ℂ)+I*w := by
      dsimp [AFEWeight.criticalPoint,AFEWeight.line]
      push_cast
      ring
    rw [ha,Real.rpow_natCast]
    exact hshift q χ u w
  have hp := GL2AFEWeight.pair_shift_of_gamma_shift χ j m t hC.le hg v
  have hexp : (m : ℝ)*((2*j : ℕ) : ℝ) = ((2*j*m : ℕ) : ℝ) := by push_cast; ring
  rw [hexp,Real.rpow_natCast] at hp
  have hb := GL2AFEWeight.norm_integrand_le_of_pair_bound χ j t hy hc
    (by positivity : 0 ≤ C^(2*j)*(1+|t|)^(2*j*m)*(1+|v|)^(2*j*m)*Real.exp (12*(j : ℝ)*|v|)) v hp
  rw [norm_mul]
  calc
    _ ≤ (lineConstant k (2*(m : ℝ))*(1+|v|)^k) *
        (y^(-(2*(m : ℝ)))*(C^(2*j)*(1+|t|)^(2*j*m)*(1+|v|)^(2*j*m)*Real.exp (12*(j : ℝ)*|v|))*
          Real.exp (2*(j : ℝ)*(2*(m : ℝ))^2)*Real.exp (-2*(j : ℝ)*v^2)/(2*(m : ℝ))) :=
      mul_le_mul (norm_multiplier_line_le k _ v) hb (norm_nonneg _) (by positivity)
    _ = _ := by
      dsimp [D,GL2AFEWeight.envelope]
      rw [pow_add,sub_eq_add_neg,Real.exp_add]
      simp only [neg_mul]
      ring

/-- All spectral derivatives on the genuine large positive Mellin line gain their height powers. -/
theorem exists_central_positive_integral_bound (n j k m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ),
      4 ≤ |t| → 0 < y →
      (∫ v in {v : ℝ | |v| ≤ |t|/4},
        ‖iteratedDeriv n (fun u : ℝ => GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y
          (AFEWeight.line (2*(m : ℝ)) v)) t‖) ≤
        C*(1+|t|)^(2*j*m)*y^(-(2*(m : ℝ)))/|t|^n := by
  obtain ⟨C,hC,hb⟩ := exists_scaledIntegrand_integer_line_bound j k m hm
  obtain ⟨K,hK,hKbound⟩ := exists_central_integral_bound n j k (2*j*m+k) hj (2*(m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine ⟨K*C,by positivity,?_⟩
  intro q χ t y ht hy
  have h := hKbound q χ t y (C*(1+|t|)^(2*j*m)*y^(-(2*(m : ℝ)))) ht (by positivity)
    (fun v _ => hb q χ t y hy v)
  simpa only [GL2AFEWeightFullDerivative.scaledIntegrand, mul_assoc] using h

end DirichletWeylBound.GL2GammaDerivative
