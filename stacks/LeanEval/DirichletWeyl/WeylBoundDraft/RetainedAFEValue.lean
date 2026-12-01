module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RetainedAFEIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAFEFrequencyDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RetainedAFEValue
open Complex Real Set MeasureTheory Filter ProductMellin DyadicRescale
open AdmissibleShortSpatialComplementIdentity

/-- Actual original arithmetic coefficient and spatial Jacobian retain arbitrary AFE suppression. -/
theorem exists_bound (A : ℝ) (hA : 0<A) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)(n : DyadicSeries.Scale)
      (s : ℝ)(r : ℕ+)(m : HOctantPoisson.Frequency),
      1≤Δ → Δ^2≤T → 0<d →
      ‖AdmissibleShortRetainedHArithmetic.value χ T Δ d n s AdmissibleShortRetainedHCompact.cutoff r m‖≤
        C*Δ*T*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*AdmissibleShortAFEFrequencyDecay.afeDecay A q T d n := by
  obtain ⟨C,hC,hb⟩ := RetainedAFEIntegral.exists_bound A hA
  refine ⟨C/Real.pi,div_pos hC Real.pi_pos,?_⟩
  intro q iq χ T Δ d n s r m hΔ hDT hd
  let : NeZero r.val := ⟨r.ne_zero⟩
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hc : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast NeZero.pos (q*r.val)
  have hY₁ : 0<firstScale q n := div_pos (DyadicPoisson.scales_pos _ _) hq
  have hY₂ : 0<secondScale q d n :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (DyadicPoisson.scales_pos _ _))
      (DyadicPoisson.scales_pos _ _)) (sq_pos_of_pos hq)
  have hT : 0<T := by nlinarith
  have hΔ0 : 0<Δ := by linarith
  have h := hb χ T Δ (firstScale q n) (secondScale q d n) s
    (NormalizedMinusEstimate.argumentScale n ((q*r.val:ℕ):ℝ))
    (fun i=>(m i:ℝ)*DyadicPoisson.scales n i/((q*r.val:ℕ):ℝ)) hΔ hDT hY₁ hY₂
  unfold AdmissibleShortRetainedHArithmetic.value
  rw [norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ((q*r.val:ℕ):ℝ)*‖(Real.sqrt (NormalizedMinusEstimate.volumeScale n):ℂ)*
        ((Δ*T/Real.pi:ℝ):ℂ)*(∫v,AdmissibleShortRetainedHCompact.cutoff v*retained χ T Δ (firstScale q n)
          (secondScale q d n) s (NormalizedMinusEstimate.argumentScale n ((q*r.val:ℕ):ℝ))
          (fun i=>(m i:ℝ)*DyadicPoisson.scales n i/((q*r.val:ℕ):ℝ)) v)‖ :=
      mul_le_mul_of_nonneg_right (ShortCompleteSumBound.norm_dualCoefficient_le χ false m) (norm_nonneg _)
    _ ≤ ((q*r.val:ℕ):ℝ)*(Real.sqrt (NormalizedMinusEstimate.volumeScale n)*(Δ*T/Real.pi)*
        (C*AFEParameterDecay.pair A T (firstScale q n) (secondScale q d n))) := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by positivity : 0<Δ*T/Real.pi)]
      gcongr
    _ = _ := by unfold AdmissibleShortAFEFrequencyDecay.afeDecay;ring

end DirichletWeylBound.RetainedAFEValue
