module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortRootIContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLAbsoluteIConnection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSeedBounds
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures
open AdmissibleShortSynthesis ShortRootIContour

lemma synthesis_eq_I {T Δ x : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hx : 0<x) :
    seed T Δ x=(I/Real.pi:ℂ)*HorizontalContourShift.line (integrand T Δ x) (-5/4) := by
  have he : Function.Even (fun t : ℝ => AdmissibleShortRoot.root T Δ (t:ℂ)) := by
    intro t
    simp only [ofReal_neg,AdmissibleShortRoot.even]
  have hi := integrable_line hΔ hT hx (y:=0) (by constructor <;> norm_num)
  simp only [ofReal_zero,zero_mul,add_zero,integrand] at hi
  rw [seed,KLAbsoluteIConnection.synthesis_eq_I _ he hx hi]
  congr 1
  simpa only [HorizontalContourShift.line,ofReal_zero,zero_mul,add_zero,integrand] using shift hΔ hT hx

/-- A genuine contour shift gives power 5/4 at the positive-axis endpoint. -/
lemma exists_small_bound {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∃C : ℝ,0<C ∧ ∀x : ℝ,0<x → ‖seed T Δ x‖≤C*Real.exp x*x^(5/4:ℝ) := by
  obtain ⟨A,hA,hb⟩ := exists_integrand_bound
  let J : ℝ := ∫t : ℝ,CenteredExponentialMoments.paired T (2*Δ) 4 t
  have hJ : 0≤J := integral_nonneg (CenteredExponentialMoments.paired_nonneg _ _ _)
  refine ⟨(A/Real.pi)*(J+1),by positivity,?_⟩
  intro x hx
  have hi:=integrable_line hΔ hT hx (y:=-5/4) (by constructor <;> norm_num)
  have hline : ‖HorizontalContourShift.line (integrand T Δ x) (-5/4)‖≤
      (A*Real.exp x*(x/2)^(5/4:ℝ))*J := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      (∫t : ℝ,‖integrand T Δ x ((t:ℂ)+((-5/4:ℝ):ℂ)*I)‖) ≤
          ∫t : ℝ,(A*Real.exp x*(x/2)^(5/4:ℝ))*CenteredExponentialMoments.paired T (2*Δ) 4 t := by
        apply integral_mono hi.norm ((integrable_tail hΔ hT 4).const_mul _)
        intro t
        have h:=hb T Δ hΔ x hx ((t:ℂ)+((-5/4:ℝ):ℂ)*I) (by norm_num)
        simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
          add_zero,zero_add,add_re,mul_re,zero_mul,sub_zero,neg_div,neg_neg] using h
      _ = _ := by rw [integral_const_mul]
  rw [synthesis_eq_I hΔ hT hx,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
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

lemma exists_large_bound {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∃C : ℝ,0<C ∧ ∀x : ℝ,0<x → ‖seed T Δ x‖≤C*x^(-(1/2:ℝ)) := by
  let J : ℝ := ∫t : Positive,‖AdmissibleShortRoot.root T Δ (t:ℝ)‖*KLSpectralEnvelope.envelope t ∂spectral
  have hJ : 0≤J := integral_nonneg (fun t => mul_nonneg (norm_nonneg _) (KLSpectralEnvelope.envelope_nonneg _))
  refine ⟨(J+1)*(Real.exp 1*Real.sqrt Real.pi),by positivity,?_⟩
  intro x hx
  rw [seed_eq_raw T Δ ⟨x,hx⟩,KLIntegrableSynthesis.raw]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫t : Positive,(‖AdmissibleShortRoot.root T Δ (t:ℝ)‖*KLSpectralEnvelope.envelope t)*
        KLSpectralEnvelope.spatialFactor ⟨x,hx⟩ ∂spectral := by
      apply integral_mono (integrable_kernel hΔ hT ⟨x,hx⟩).norm ((integrable_envelope hΔ hT).mul_const _)
      intro t
      change ‖AdmissibleShortRoot.root T Δ (t:ℝ)*BesselK.K (I*(t:ℝ)) x‖≤_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (KLSpectralEnvelope.kernel_bound t ⟨x,hx⟩) (norm_nonneg _)).trans_eq (by ring)
    _ = J*KLSpectralEnvelope.spatialFactor ⟨x,hx⟩ := integral_mul_const _ _
    _ ≤ (J+1)*KLSpectralEnvelope.spatialFactor ⟨x,hx⟩ :=
      mul_le_mul_of_nonneg_right (by linarith) (KLSpectralEnvelope.spatialFactor_nonneg _)
    _ = _ := by unfold KLSpectralEnvelope.spatialFactor;ring

/-- Both global pointwise bounds are for the actual inverse integral. -/
lemma exists_global_bounds {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∃A B : ℝ,0<A ∧ 0<B ∧ (∀x : ℝ,0<x → ‖seed T Δ x‖≤A*x^(5/4:ℝ)) ∧
      (∀x : ℝ,0<x → ‖seed T Δ x‖≤B) := by
  obtain ⟨A,hA,hs⟩ := exists_small_bound hΔ hT
  obtain ⟨B,hB,hl⟩ := exists_large_bound hΔ hT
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

end DirichletWeylBound.AdmissibleShortSeedBounds
