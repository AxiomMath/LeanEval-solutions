module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortContour

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortSeedBounds
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures
open AFEWeightedShortSynthesis AFEWeightedShortContour

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (ξ : ℝ) (hξ : 0<ξ)

include hj hξ in
lemma synthesis_eq_I {T Δ x : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hx : 0<x) :
    seed T Δ χ j ξ x=(I/Real.pi:ℂ)*HorizontalContourShift.line (integrand χ j ξ T Δ x) (-5/4) := by
  have he := AFEWeightedShortPacket.even T Δ χ j ξ
  have hi := integrable_line χ j hj ξ hξ hΔ hT hx (y:=0) (by constructor <;> norm_num)
  simp only [ofReal_zero,zero_mul,add_zero,integrand,AFEWeightedShortPacket.complexPacket_real] at hi
  rw [seed,KLAbsoluteIConnection.synthesis_eq_I _ he hx hi]
  congr 1
  simpa only [HorizontalContourShift.line,ofReal_zero,zero_mul,add_zero,integrand,AFEWeightedShortPacket.complexPacket_real] using shift χ j hj ξ hξ hΔ hT hx

include hj hξ in
/-- A genuine contour shift gives power 5/4 at the positive-axis endpoint. -/
lemma exists_small_bound {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∃C : ℝ,0<C ∧ ∀x : ℝ,0<x → ‖seed T Δ χ j ξ x‖≤C*Real.exp x*x^(5/4:ℝ) := by
  obtain ⟨A,hA,hb⟩ := exists_integrand_bound χ j hj ξ hξ
  let J : ℝ := ∫t : ℝ,CenteredExponentialMoments.paired T (2*Δ) (4+2*j) t
  have hJ : 0≤J := integral_nonneg (CenteredExponentialMoments.paired_nonneg _ _ _)
  refine ⟨(A/Real.pi)*(J+1),by positivity,?_⟩
  intro x hx
  have hi:=integrable_line χ j hj ξ hξ hΔ hT hx (y:=-5/4) (by constructor <;> norm_num)
  have hline : ‖HorizontalContourShift.line (integrand χ j ξ T Δ x) (-5/4)‖≤
      (A*Real.exp x*(x/2)^(5/4:ℝ))*J := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      (∫t : ℝ,‖integrand χ j ξ T Δ x ((t:ℂ)+((-5/4:ℝ):ℂ)*I)‖) ≤
          ∫t : ℝ,(A*Real.exp x*(x/2)^(5/4:ℝ))*CenteredExponentialMoments.paired T (2*Δ) (4+2*j) t := by
        apply integral_mono hi.norm ((ShortRootIContour.integrable_tail hΔ hT (4+2*j)).const_mul _)
        intro t
        have h:=hb T Δ hΔ x hx ((t:ℂ)+((-5/4:ℝ):ℂ)*I) (by norm_num)
        simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
          add_zero,zero_add,add_re,mul_re,zero_mul,sub_zero,neg_div,neg_neg] using h
      _ = _ := by rw [integral_const_mul]
  rw [synthesis_eq_I χ j hj ξ hξ hΔ hT hx,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc
    _ ≤ (1/Real.pi)*((A*Real.exp x*(x/2)^(5/4:ℝ))*J) :=
      mul_le_mul_of_nonneg_left hline (by positivity)
    _ ≤ (1/Real.pi)*((A*Real.exp x*x^(5/4:ℝ))*(J+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ (by linarith : J≤J+1) hJ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = _ := by ring

include hj hξ in
lemma exists_large_bound {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∃C : ℝ,0<C ∧ ∀x : ℝ,0<x → ‖seed T Δ χ j ξ x‖≤C*x^(-(1/2:ℝ)) := by
  let J : ℝ := ∫t : Positive,‖AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)‖*KLSpectralEnvelope.envelope t ∂spectral
  have hJ : 0≤J := integral_nonneg (fun t => mul_nonneg (norm_nonneg _) (KLSpectralEnvelope.envelope_nonneg _))
  refine ⟨(J+1)*(Real.exp 1*Real.sqrt Real.pi),by positivity,?_⟩
  intro x hx
  rw [seed_eq_raw T Δ χ j ξ ⟨x,hx⟩,KLIntegrableSynthesis.raw]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫t : Positive,(‖AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)‖*KLSpectralEnvelope.envelope t)*
        KLSpectralEnvelope.spatialFactor ⟨x,hx⟩ ∂spectral := by
      apply integral_mono (integrable_kernel T Δ hΔ hT χ j hj ξ hξ ⟨x,hx⟩).norm ((integrable_envelope T Δ hΔ hT χ j hj ξ hξ).mul_const _)
      intro t
      change ‖AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)*BesselK.K (I*(t:ℝ)) x‖≤_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (KLSpectralEnvelope.kernel_bound t ⟨x,hx⟩) (norm_nonneg _)).trans_eq (by ring)
    _ = J*KLSpectralEnvelope.spatialFactor ⟨x,hx⟩ := integral_mul_const _ _
    _ ≤ (J+1)*KLSpectralEnvelope.spatialFactor ⟨x,hx⟩ :=
      mul_le_mul_of_nonneg_right (by linarith) (KLSpectralEnvelope.spatialFactor_nonneg _)
    _ = _ := by unfold KLSpectralEnvelope.spatialFactor;ring

include hj hξ in
/-- Both global pointwise bounds are for the actual inverse integral. -/
lemma exists_global_bounds {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∃A B : ℝ,0<A ∧ 0<B ∧ (∀x : ℝ,0<x → ‖seed T Δ χ j ξ x‖≤A*x^(5/4:ℝ)) ∧
      (∀x : ℝ,0<x → ‖seed T Δ χ j ξ x‖≤B) := by
  obtain ⟨A,hA,hs⟩ := exists_small_bound χ j hj ξ hξ hΔ hT
  obtain ⟨B,hB,hl⟩ := exists_large_bound χ j hj ξ hξ hΔ hT
  refine ⟨A*Real.exp 1+B,A*Real.exp 1+B,by positivity,by positivity,?_,?_⟩
  · intro x hx
    by_cases hx1 : x≤1
    · exact (hs x hx).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx1) hA.le).trans (le_add_of_nonneg_right hB.le))
        (Real.rpow_nonneg hx.le _))
    · have hx1' : 1≤x := le_of_not_ge hx1
      have hp : x^(-(1/2:ℝ))≤x^(5/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num)
      exact (hl x hx).trans (mul_le_mul
        (le_add_of_nonneg_left (mul_nonneg hA.le (Real.exp_pos _).le)) hp
        (Real.rpow_nonneg hx.le _) (by positivity))
  · intro x hx
    by_cases hx1 : x≤1
    · have hp : x^(5/4:ℝ)≤1 := Real.rpow_le_one hx.le hx1 (by norm_num)
      calc
        _ ≤ A*Real.exp x*x^(5/4:ℝ) := hs x hx
        _ ≤ A*Real.exp 1*1 := by gcongr
        _ ≤ _ := by nlinarith
    · have hp : x^(-(1/2:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hx1) (by norm_num)
      exact (hl x hx).trans ((mul_le_of_le_one_right hB.le hp).trans (le_add_of_nonneg_left (mul_nonneg hA.le (Real.exp_pos _).le)))

end DirichletWeylBound.AFEWeightedShortSeedBounds
