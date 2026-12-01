module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAFEFrequencyDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCompleteSumBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortInterpolation
public import LeanEval.DirichletWeyl.WeylBoundDraft.SharpLatticeInterpolation
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortDyadicCoarseBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortFourierMass
open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson DyadicRescale NormalizedMinusEstimate
open MultidimensionalPoisson ShortFrequencyDecay AdmissibleShortAFEFrequencyDecay
open scoped FourierTransform

/-- Zeroth Fourier bound retaining the full AFE scale factor and width Delta. -/
lemma exists_zero_bound (A : ℝ) (hA : 0<A) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → 0<c → ∀(b : Bool)(ξ : Space),
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) ξ‖≤
        C*Real.sqrt (volumeScale n)*Δ*radius (argumentScale n c)*T^2*afeDecay A q T d n := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortAFEFourier.power_bound A hA 0
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ d c n hΔ hDT hd hc b ξ
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  obtain ⟨hR,hXl,hXu⟩ := radius_bounds hX
  obtain ⟨hY₁,hY₂⟩ := ShortUniformSeminorm.positive_scales (q:=q) hd n
  rw [AdmissibleShortUniformLattice.fourier_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := hb q χ T Δ (radius (argumentScale n c)) _ _ _ hΔ hDT hR hXl hXu hY₁ hY₂ b (scale n ξ)
  simp only [pow_zero,one_mul,show 2*0+1=1 by norm_num,pow_one,show 0+2=2 by norm_num] at h
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by unfold afeDecay;ring)

/-- Full absolute lattice mass follows from fourth-order interpolation; no stationary estimate. -/
theorem exists_fourier_sum_bound (A : ℝ) (hA : 0<A) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → 0<c → ∀b : Bool,
      Summable (fun m => ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖) ∧
      (∑'m,‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖)≤
        C*Real.sqrt (volumeScale n)*Δ*(radius (argumentScale n c))^7*T^5*afeDecay A q T d n*
          ∏i,(1+c/scales n i) := by
  obtain ⟨C₀,hC₀,hzero⟩ := exists_zero_bound A hA
  obtain ⟨C₄,hC₄,hfour⟩ := AdmissibleShortAFEFrequencyDecay.exists_decay A hA 4
  obtain ⟨W,hW,hw⟩ := SharpLatticeInterpolation.sum_bound 4 (by norm_num)
  refine ⟨(C₀^(1/4:ℝ)*C₄^(3/4:ℝ))*W,by positivity,?_⟩
  intro q _ χ T Δ d c n hΔ hDT hd hc b
  have hD : 0<Δ := by linarith
  have hT : 0<T := by nlinarith
  have hH : 0<Real.sqrt (volumeScale n) := Real.sqrt_pos.mpr (volumeScale_pos n)
  have hX : 0<argumentScale n c := div_pos hH hc
  have hR := zero_lt_one.trans_le (radius_bounds hX).1
  have hE := afeDecay_pos A (q:=q) hT hd n
  obtain ⟨hs,hh⟩ := hw
    (C₀*Real.sqrt (volumeScale n)*Δ*radius (argumentScale n c)*T^2*afeDecay A q T d n)
    (C₄*Real.sqrt (volumeScale n)*Δ*(radius (argumentScale n c))^9*T^6*afeDecay A q T d n)
    (by positivity) (by positivity) (ratios n c) (ratios_pos n hc)
    (fun m => ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖)
    (fun _ => norm_nonneg _) (fun m => hzero q χ T Δ d c n hΔ hDT hd hc b _)
    (fun m => (hfour q χ T Δ d c n hΔ hDT hd hc b m).trans_eq (by norm_num))
  refine ⟨hs,hh.trans_eq ?_⟩
  norm_num only [show (1-3/(4:ℝ))=1/4 by norm_num] at *
  rw [show W*(C₀*Real.sqrt (volumeScale n)*Δ*radius (argumentScale n c)*T^2*afeDecay A q T d n)^(1/4:ℝ)*
      (C₄*Real.sqrt (volumeScale n)*Δ*(radius (argumentScale n c))^9*T^6*afeDecay A q T d n)^(3/4:ℝ)=
      W*((C₀*Real.sqrt (volumeScale n)*Δ*radius (argumentScale n c)*T^2*afeDecay A q T d n)^(1/4:ℝ)*
      (C₄*Real.sqrt (volumeScale n)*Δ*(radius (argumentScale n c))^9*T^6*afeDecay A q T d n)^(3/4:ℝ)) by ring,
    AdmissibleShortInterpolation.identity hC₀ hC₄ hD hT hH hR hE]
  have hp : (∏i : Fin 3,(1+1/ratios n c i))=∏i : Fin 3,(1+c/scales n i) := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [ratios,one_div,inv_div]
  rw [hp]
  ring

/-- Exact coarse Q^6*c^10*volume^4 envelope, sufficient for arbitrarily small dyadic tails. -/
theorem exists_coarse_bound (A : ℝ) (hA : 0<A) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → 1≤c → 2≤(q:ℝ)*T → ∀b : Bool,
      (∑'m,‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖)≤
        C*((q:ℝ)*T)^6*c^10*(volumeScale n)^4*
          DyadicTailDecay.decay A ((q:ℝ)*T) d (scales n 0) (scales n 1) (scales n 2) := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_sum_bound A hA
  refine ⟨8*C,by positivity,?_⟩
  intro q _ χ T Δ d c n hΔ hDT hd hc hQ b
  have hT : 1≤T := by nlinarith
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hTQ : T≤(q:ℝ)*T := by nlinarith
  have hc0 : 0<c := zero_lt_one.trans_le hc
  have hE := (afeDecay_pos A (q:=q) (zero_lt_one.trans_le hT) hd n).le
  have he : afeDecay A q T d n=DyadicTailDecay.decay A ((q:ℝ)*T) d (scales n 0) (scales n 1) (scales n 2) := afeDecay_eq A q T d n
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc0
  have hR0 : 0≤radius (argumentScale n c) := zero_le_one.trans (radius_bounds hX).1
  have hP0 : 0≤∏i,(1+c/scales n i) := Finset.prod_nonneg (fun i _ => by have hi := scales_pos n i;positivity)
  have hD0 : 0≤Δ := zero_le_one.trans hΔ
  apply (hb q χ T Δ d c n hΔ hDT hd hc0 b).2.trans
  calc
    _ ≤ C*Real.sqrt (volumeScale n)*T*(c*Real.sqrt (volumeScale n))^7*T^5*afeDecay A q T d n*(8*c^3) := by
      gcongr
      · nlinarith
      · exact ShortDyadicCoarseBounds.radius_le n hc
      · exact ShortDyadicCoarseBounds.product_le n hc
    _ = (8*C)*T^6*c^10*(volumeScale n)^4*afeDecay A q T d n := by
      have hs := Real.sq_sqrt (volumeScale_pos n).le
      calc
        _ = (8*C)*T^6*c^10*((Real.sqrt (volumeScale n))^2)^4*afeDecay A q T d n := by ring
        _ = _ := by rw [hs]
    _ ≤ _ := by rw [←he];gcongr

end DirichletWeylBound.AdmissibleShortFourierMass
