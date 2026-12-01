module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaIntegrandJets

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex MeasureTheory Set Filter

lemma one_add_norm_line_le (c v : ℝ) :
    1 + ‖AFEWeight.line c v‖ ≤ (2+|c|)*(1+|v|) := by
  have hh := norm_add_le (c : ℂ) (I*(v : ℂ))
  simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hh
  simp only [AFEWeight.line, mul_comm (v : ℂ) I]
  change 1+‖(c : ℂ)+I*(v : ℂ)‖ ≤ _
  nlinarith [abs_nonneg c,abs_nonneg v,mul_nonneg (abs_nonneg c) (abs_nonneg v)]

/-- Central absolute Mellin mass from an actual pointwise integrand envelope. -/
theorem exists_central_integral_bound (n j k l : ℕ) (hj : 1 ≤ j)
    (c : ℝ) (hc : -(1/4 : ℝ) ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y A : ℝ),
      4 ≤ |t| → 0 ≤ A →
      (∀ v : ℝ, |v| ≤ |t|/4 →
        ‖GL2AFEWeightDerivative.multiplier k (AFEWeight.line c v) *
          GL2AFEWeight.integrand χ j t y (AFEWeight.line c v)‖ ≤
          A * GL2AFEWeight.envelope j l v) →
      (∫ v in {v : ℝ | |v| ≤ |t|/4},
        ‖iteratedDeriv n (fun u : ℝ => GL2AFEWeightDerivative.multiplier k (AFEWeight.line c v) *
          GL2AFEWeight.integrand χ j u y (AFEWeight.line c v)) t‖) ≤ K*A/|t|^n := by
  obtain ⟨C,hC,hb⟩ := exists_scaledIntegrand_jet_bound n j k
  let E := GL2AFEWeight.envelope j (n+l)
  have hE : Integrable E := GL2AFEWeight.integrable_envelope j (n+l) hj
  let K := C*(2+|c|)^n*(|∫ v : ℝ, E v|+1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro q χ t y A ht hA hbase
  let B := C*(2+|c|)^n*A/|t|^n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (v : ℝ) (hv : |v| ≤ |t|/4) :
      ‖iteratedDeriv n (fun u : ℝ => GL2AFEWeightDerivative.multiplier k (AFEWeight.line c v) *
          GL2AFEWeight.integrand χ j u y (AFEWeight.line c v)) t‖ ≤ B*E v := by
    have hre : -(1/4 : ℝ) ≤ (AFEWeight.line c v).re := by simpa [AFEWeight.line] using hc
    have him : |(AFEWeight.line c v).im| ≤ |t|/4 := by simpa [AFEWeight.line] using hv
    calc
      _ ≤ C*(1+‖AFEWeight.line c v‖)^n/|t|^n *
          ‖GL2AFEWeightDerivative.multiplier k (AFEWeight.line c v) *
            GL2AFEWeight.integrand χ j t y (AFEWeight.line c v)‖ := hb q χ t y _ ht hre him
      _ ≤ C*((2+|c|)*(1+|v|))^n/|t|^n * (A*GL2AFEWeight.envelope j l v) := by
        gcongr
        · exact one_add_norm_line_le c v
        · exact hbase v hv
      _ = _ := by dsimp [B,E,GL2AFEWeight.envelope]; rw [mul_pow,pow_add]; ring
  calc
    _ ≤ ∫ v in {v : ℝ | |v| ≤ |t|/4}, B*E v := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
        (hE.const_mul B).restrict
      exact (ae_restrict_iff' (isClosed_le continuous_abs continuous_const).measurableSet).mpr
        (Eventually.of_forall hpoint)
    _ ≤ ∫ v : ℝ, B*E v := setIntegral_le_integral (hE.const_mul B)
      (Eventually.of_forall (fun v => mul_nonneg hB (GL2AFEWeight.envelope_nonneg j (n+l) v)))
    _ = B*(∫ v : ℝ, E v) := integral_const_mul B E
    _ ≤ B*(|∫ v : ℝ, E v|+1) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by linarith)) hB
    _ = _ := by dsimp [B,K]; ring

/-- The genuine negative contour retains its natural y scale and gains every spectral power. -/
theorem exists_central_negative_integral_bound (n j k : ℕ) (hj : 1 ≤ j)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ),
      4 ≤ |t| → 0 < y →
      (∫ v in {v : ℝ | |v| ≤ |t|/4},
        ‖iteratedDeriv n (fun u : ℝ => GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y
          (AFEWeight.line (-δ) v)) t‖) ≤
        C*(1+|t|)^(-(j : ℝ)*δ)*y^δ/|t|^n := by
  obtain ⟨C,hC,hb⟩ := GL2AFEWeightFullDerivative.exists_scaled_negative_line_bound j k δ hδ hδ'
  obtain ⟨K,hK,hKbound⟩ := exists_central_integral_bound n j k k hj (-δ) (by linarith)
  refine ⟨K*C,by positivity,?_⟩
  intro q χ t y ht hy
  have h := hKbound q χ t y (C*(1+|t|)^(-(j : ℝ)*δ)*y^δ) ht (by positivity)
    (fun v _ => hb q χ t y hy v)
  simpa only [GL2AFEWeightFullDerivative.scaledIntegrand, mul_assoc] using h

end DirichletWeylBound.GL2GammaDerivative
