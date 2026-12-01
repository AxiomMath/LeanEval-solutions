module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.DualAllPrimes

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalRightError
open Complex Real MeasureTheory ProductMellin

/-- The original principal spectrum error is on a right line. Absolute convergence
there removes any polynomial spectral loss, so the actual degree-four R mass suffices. -/
theorem exists_bound (a ε : ℝ) (ha : 1<a) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀σ : Fin 4 → ℝ,
      (∀i,a≤σ i) → ∀R : Space 4 → ℂ,
      Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R t‖) →
      ‖AnisotropicPrincipalProfile.error χ R σ‖≤
        C*(q:ℝ)^ε*(∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖) := by
  obtain ⟨C,hC,hb⟩ := DualAllPrimes.exists_principal_bound a ε ha hε
  refine ⟨C/(2*π)^4,by positivity,?_⟩
  intro q iq hq χ hχ σ hσ R hi
  have hp (t : Space 4) : ‖R t*DualAllPrimes.principal χ (verticalLine σ t)‖≤
      C*(q:ℝ)^ε*((1+‖verticalLine σ t‖)^4*‖R t‖) := by
    have h := hb q hq χ hχ (verticalLine σ t) (by
      simpa only [verticalLine,ofReal_re,add_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using hσ)
    have hw : 1≤(1+‖verticalLine σ t‖)^4 := one_le_pow₀ (by linarith [norm_nonneg (verticalLine σ t)])
    rw [norm_mul]
    calc
      _ ≤ ‖R t‖*(C*(q:ℝ)^ε) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ (‖R t‖*(C*(q:ℝ)^ε))*(1+‖verticalLine σ t‖)^4 :=
        le_mul_of_one_le_right (by positivity) hw
      _ = _ := by ring
  have hn := norm_integral_le_of_norm_le (hi.const_mul (C*(q:ℝ)^ε))
    (Filter.Eventually.of_forall hp)
  rw [integral_const_mul] at hn
  calc
    _ = ((2*π)^4)⁻¹*‖∫t : Space 4,R t*DualAllPrimes.principal χ (verticalLine σ t)‖ := by
      simp only [AnisotropicPrincipalProfile.error,norm_mul,norm_inv,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ ((2*π)^4)⁻¹*(C*(q:ℝ)^ε*(∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AnisotropicPrincipalRightError
