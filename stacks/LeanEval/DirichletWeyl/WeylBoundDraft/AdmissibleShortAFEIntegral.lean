module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortAFESpatial
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAFEMoments

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortAFEIntegral
open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open RescaledMinusJets AdmissibleShortDyadicWeight AdmissibleShortUniformIntegral AFEParameterDecay
open scoped ContDiff

/-- All actual unit derivatives have full AFE decay and retain the exact short width Delta. -/
lemma unit_deriv_bound (A : ℝ) (hA : 0<A) (k : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)(χ : DirichletCharacter ℂ q)(T Δ R X Y₁ Y₂ : ℝ),1≤Δ → Δ^2≤T →
    1≤R → R⁻¹≤X → X≤R → 0<Y₁ → 0<Y₂ → ∀(b : Bool)(u : Space),
      ‖iteratedFDeriv ℝ k (unit χ T Δ Y₁ Y₂ X b) u‖≤
        C*Δ*R^(2*k+1)*T^(k+2)*pair A T Y₁ Y₂ := by
  obtain ⟨C,hC,hb⟩ := ShortAFESpatial.global_bound A hA k
  obtain ⟨N,hN⟩ := exists_nat_ge (3*A)
  obtain ⟨M,hM,hm⟩ := AdmissibleShortAFEMoments.normalized_moment (k+1) N
  refine ⟨(2+2/Real.pi)*C*M,by positivity,?_⟩
  intro q χ T Δ R X Y₁ Y₂ hΔ hDT hR hXl hXu hY₁ hY₂ b u
  have hΔ0 : 0<Δ := zero_lt_one.trans_le hΔ
  have hT : 0<T := by nlinarith
  have hX : 0<X := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hXl
  have hE := (pair_pos A hT hY₁.le hY₂.le).le
  have hj := dominatedJets χ T hΔ0 hR hXl hXu hY₁ hY₂ b
  have hi : Integrable (fun t => iteratedFDeriv ℝ k (integrand χ T Δ Y₁ Y₂ X b t) u) := by
    obtain ⟨g,hg,hb⟩ := hj.2 k
    exact hg.mono' (hj.1 k u) (Eventually.of_forall (fun t => hb t u))
  change ‖iteratedFDeriv ℝ k (fun u => ∫t,integrand χ T Δ Y₁ Y₂ X b t u) u‖≤_
  rw [iteratedFDeriv_integral_of_dominated_jets _
    (fun t => smooth_integrand χ T Δ t hY₁ hY₂ hX b) hj k u]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫t : ℝ,((2+2/Real.pi)*C*R^(2*k+1)*pair A T Y₁ Y₂)*
        (‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^(k+1)*(1+((1+|t|)/T)^N)) := by
      apply integral_mono hi.norm ((hm T Δ hΔ hDT).1.const_mul _)
      intro t
      dsimp only
      rw [norm_integrand_deriv χ T Δ t hY₁ hY₂ hX b k u]
      have hp := pair_pos A (by positivity : 0<1+|t|) hY₁.le hY₂.le
      calc
        _ ≤ (2+2/Real.pi)*‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*
            (C*R^(2*k+1)*(1+|t|)^(k+1)*pair A (1+|t|) Y₁ Y₂) := by
          gcongr
          · exact coefficient_le b
          · exact hb q χ R X t Y₁ Y₂ hR hXl hXu hY₁ hY₂ b u
        _ ≤ (2+2/Real.pi)*‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*
            (C*R^(2*k+1)*(1+|t|)^(k+1)*(pair A T Y₁ Y₂*(1+((1+|t|)/T)^N))) := by
          gcongr
          exact pair_transport hA.le (by positivity) hT hY₁.le hY₂.le N hN
        _ = _ := by ring
    _ = ((2+2/Real.pi)*C*R^(2*k+1)*pair A T Y₁ Y₂)*
        (∫t : ℝ,‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^(k+1)*(1+((1+|t|)/T)^N)) := integral_const_mul _ _
    _ ≤ ((2+2/Real.pi)*C*R^(2*k+1)*pair A T Y₁ Y₂)*(M*Δ*T^((k+1)+1)) :=
      mul_le_mul_of_nonneg_left (hm T Δ hΔ hDT).2 (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortAFEIntegral
