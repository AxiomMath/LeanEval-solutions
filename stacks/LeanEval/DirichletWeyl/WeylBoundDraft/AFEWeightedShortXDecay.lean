module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSeedBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortXDecay
open Complex Set MeasureTheory CenteredExponentialMoments PositiveWeightedL2Core KLHilbertMeasures
open AFEWeightedShortSynthesis KLSpectralEnvelope
open scoped ComplexConjugate

/-- The Re2 Mellin factor stays outside the constant, uniformly in the character and its modulus. -/
lemma integrand_bound (j : ℕ) (hj : 1≤j) : ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)
    (x : ℝ),0<x → ∀T Δ : ℝ,1≤Δ → ∀u : ℝ,0<u →
    ∀z : ℂ,z.im∈Icc (-5/4:ℝ) 0 → ‖AFEWeightedShortContour.integrand χ j x T Δ u z‖≤
      C*x^(-2:ℝ)*Real.exp u*(u/2)^(-z.im)*paired T (2*Δ) (4+2*j) z.re := by
  obtain ⟨A,hA,hb⟩ := ShortRootIContour.exists_integrand_bound
  obtain ⟨B,hB,hw⟩ := GL2ExtendedWeightBound.exists_scaledJet_bound j hj 0
  refine ⟨A*B,by positivity,?_⟩
  intro q χ x hx T Δ hΔ u hu z hz
  have hs : z∈GL2ExtendedWeightBound.closedStrip := by
    change |z.im|≤3/2
    rw [abs_le];constructor <;> linarith [hz.1,hz.2]
  have he : AFEWeightedShortContour.integrand χ j x T Δ u z=
      ShortRootIContour.integrand T Δ u z*GL2ComplexWeight.weight χ j z x := by
    unfold AFEWeightedShortContour.integrand AFEWeightedShortPacket.complexPacket ShortRootIContour.integrand
    ring
  rw [he,norm_mul]
  calc
    _ ≤ (A*Real.exp u*(u/2)^(-z.im)*paired T (2*Δ) 4 z.re)*
        (B*(1+|z.re|)^(2*j)*x^(-2:ℝ)) :=
      mul_le_mul (hb T Δ hΔ u hu z hz) (hw χ z hs x hx) (norm_nonneg _)
        (by have ht := paired_nonneg T (2*Δ) 4 z.re; positivity)
    _ = _ := by unfold paired packet;simp only [sub_neg_eq_add,pow_add];ring

/-- Fixed T,Delta constants in the actual shifted-I small-height estimate are uniform in x. -/
lemma small_bound (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (j : ℕ) (hj : 1≤j) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ),0<x →
      ∀u : ℝ,0<u → ‖seed T Δ χ j x u‖≤C*x^(-2:ℝ)*Real.exp u*u^(5/4:ℝ) := by
  obtain ⟨A,hA,hb⟩ := integrand_bound j hj
  let J : ℝ := ∫t : ℝ,paired T (2*Δ) (4+2*j) t
  have hJ : 0≤J := integral_nonneg (paired_nonneg _ _ _)
  refine ⟨(A/Real.pi)*(J+1),by positivity,?_⟩
  intro q χ x hx u hu
  have hi:=AFEWeightedShortContour.integrable_line χ j hj x hx hΔ hT hu (y:=-5/4) (by constructor <;> norm_num)
  have hline : ‖HorizontalContourShift.line (AFEWeightedShortContour.integrand χ j x T Δ u) (-5/4)‖≤
      (A*x^(-2:ℝ)*Real.exp u*(u/2)^(5/4:ℝ))*J := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      (∫t : ℝ,‖AFEWeightedShortContour.integrand χ j x T Δ u ((t:ℂ)+((-5/4:ℝ):ℂ)*I)‖) ≤
          ∫t : ℝ,(A*x^(-2:ℝ)*Real.exp u*(u/2)^(5/4:ℝ))*paired T (2*Δ) (4+2*j) t := by
        apply integral_mono hi.norm ((ShortRootIContour.integrable_tail hΔ hT (4+2*j)).const_mul _)
        intro t
        have h:=hb χ x hx T Δ hΔ u hu ((t:ℂ)+((-5/4:ℝ):ℂ)*I) (by norm_num)
        simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
          add_zero,zero_add,add_re,mul_re,zero_mul,sub_zero,neg_div,neg_neg] using h
      _ = _ := by rw [integral_const_mul]
  rw [AFEWeightedShortSeedBounds.synthesis_eq_I χ j hj x hx hΔ hT hu,norm_mul,norm_div,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc
    _ ≤ (1/Real.pi)*((A*x^(-2:ℝ)*Real.exp u*(u/2)^(5/4:ℝ))*J) :=
      mul_le_mul_of_nonneg_left hline (by positivity)
    _ ≤ (1/Real.pi)*((A*x^(-2:ℝ)*Real.exp u*u^(5/4:ℝ))*(J+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ (by linarith : J≤J+1) hJ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = _ := by ring

lemma root_envelope (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    Integrable (fun t : Positive => ((1+|(t:ℝ)|)^n*‖AdmissibleShortRoot.root T Δ (t:ℂ)‖)*envelope t) spectral := by
  apply ((AdmissibleShortSmooth.memLp_polynomial hΔ hT (n+3)).integrable_mul memLp_dual).congr
  filter_upwards [] with t
  change ((1+|(t:ℝ)|)^(n+3)*‖AdmissibleShortRoot.root T Δ (t:ℂ)‖)*dual t=_
  unfold dual envelope
  rw [pow_add]
  have hp : (1+|(t:ℝ)|)^3≠0 := by positivity
  field_simp

/-- Actual K synthesis has a large-height estimate with the same uniform x^-2 factor. -/
lemma large_bound (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (j : ℕ) (hj : 1≤j) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ),0<x →
      ∀u : ℝ,0<u → ‖seed T Δ χ j x u‖≤C*x^(-2:ℝ)*u^(-(1/2:ℝ)) := by
  obtain ⟨A,hA,hw⟩ := GL2ExtendedWeightBound.exists_scaledJet_bound j hj 0
  let J : ℝ := ∫t : Positive,((1+|(t:ℝ)|)^(2*j)*‖AdmissibleShortRoot.root T Δ (t:ℂ)‖)*envelope t ∂spectral
  have hJ : 0≤J := integral_nonneg (fun t => by have he:=envelope_nonneg (t:ℝ);positivity)
  refine ⟨A*(J+1)*(Real.exp 1*Real.sqrt Real.pi),by positivity,?_⟩
  intro q χ x hx u hu
  have hp (t : Positive) : ‖AFEWeightedShortPacket.packet T Δ χ j x t‖≤
      (A*x^(-2:ℝ))*((1+|(t:ℝ)|)^(2*j)*‖AdmissibleShortRoot.root T Δ (t:ℂ)‖) := by
    rw [AFEWeightedShortPacket.packet,norm_mul]
    have h := hw χ (t:ℂ) (by change |(t:ℂ).im|≤3/2;norm_num) x hx
    change ‖GL2ComplexWeight.weight χ j (t:ℂ) x‖≤_ at h
    rw [GL2ComplexWeight.weight_real] at h
    exact (mul_le_mul_of_nonneg_left (by simpa only [ofReal_re] using h) (norm_nonneg _)).trans_eq (by ring)
  rw [seed_eq_raw T Δ χ j x ⟨u,hu⟩,KLIntegrableSynthesis.raw]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫t : Positive,((A*x^(-2:ℝ))*(((1+|(t:ℝ)|)^(2*j)*‖AdmissibleShortRoot.root T Δ (t:ℂ)‖)*envelope t))*
        spatialFactor ⟨u,hu⟩ ∂spectral := by
      apply integral_mono (integrable_kernel T Δ hΔ hT χ j hj x hx ⟨u,hu⟩).norm
        (((root_envelope T Δ hΔ hT (2*j)).const_mul _).mul_const _)
      intro t
      change ‖AFEWeightedShortPacket.packet T Δ χ j x t*BesselK.K (I*(t:ℝ)) u‖≤_
      rw [norm_mul]
      apply (mul_le_mul (hp t) (kernel_bound t ⟨u,hu⟩) (norm_nonneg _) (by positivity)).trans_eq
      ring
    _ = (A*x^(-2:ℝ))*J*spatialFactor ⟨u,hu⟩ := by rw [integral_mul_const,integral_const_mul]
    _ ≤ (A*x^(-2:ℝ))*(J+1)*spatialFactor ⟨u,hu⟩ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : J≤J+1) (by positivity)) (spatialFactor_nonneg _)
    _ = _ := by unfold spatialFactor;ring

/-- Uniform global bounds for the true NEWshort synthesis. -/
lemma global_bounds (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (j : ℕ) (hj : 1≤j) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(x : ℝ),0<x →
      (∀u : ℝ,0<u → ‖seed T Δ χ j x u‖≤C*x^(-2:ℝ)*u^(5/4:ℝ)) ∧
      (∀u : ℝ,0<u → ‖seed T Δ χ j x u‖≤C*x^(-2:ℝ)) := by
  obtain ⟨A,hA,hs⟩ := small_bound T Δ hΔ hT j hj
  obtain ⟨B,hB,hl⟩ := large_bound T Δ hΔ hT j hj
  refine ⟨A*Real.exp 1+B,by positivity,?_⟩
  intro q χ x hx
  have hAx : 0≤A*x^(-2:ℝ) := by positivity
  have hBx : 0≤B*x^(-2:ℝ) := by positivity
  constructor
  · intro u hu
    by_cases hu1 : u≤1
    · calc
        _ ≤ A*x^(-2:ℝ)*Real.exp u*u^(5/4:ℝ) := hs χ x hx u hu
        _ ≤ (A*x^(-2:ℝ)*Real.exp 1+B*x^(-2:ℝ))*u^(5/4:ℝ) :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu1) hAx).trans
            (le_add_of_nonneg_right hBx)) (Real.rpow_nonneg hu.le _)
        _ = _ := by ring
    · have hp : u^(-(1/2:ℝ))≤u^(5/4:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu1) (by norm_num)
      exact (hl χ x hx u hu).trans (mul_le_mul (by nlinarith [mul_nonneg hAx (Real.exp_pos 1).le]) hp
        (Real.rpow_nonneg hu.le _) (by positivity))
  · intro u hu
    by_cases hu1 : u≤1
    · have hp : u^(5/4:ℝ)≤1 := Real.rpow_le_one hu.le hu1 (by norm_num)
      calc
        _ ≤ A*x^(-2:ℝ)*Real.exp u*u^(5/4:ℝ) := hs χ x hx u hu
        _ ≤ A*x^(-2:ℝ)*Real.exp 1*1 := by gcongr
        _ ≤ _ := by nlinarith
    · have hp : u^(-(1/2:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hu1) (by norm_num)
      exact (hl χ x hx u hu).trans ((mul_le_of_le_one_right hBx hp).trans
        (by nlinarith [mul_nonneg hAx (Real.exp_pos 1).le]))

end DirichletWeylBound.AFEWeightedShortXDecay
