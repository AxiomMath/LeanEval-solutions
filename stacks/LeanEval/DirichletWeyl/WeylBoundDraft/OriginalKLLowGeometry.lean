module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactGeometricBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralTestMoments

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLLowGeometry
open Real Complex MeasureTheory Set UniversalKernelCubicBound OriginalKLLowTest
open scoped ComplexConjugate

/-- The actual low-test seed has an absolutely convergent original transform at every real order. -/
theorem integrable_transform (T : ℝ) (hT : 0<T) (t : ℝ) :
    IntegrableOn (fun y => seed T y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (I*(t:ℂ)) 1 y)) (Ioi 0) := by
  let h : ℝ→ℂ := fun t => LowTestSquareRootPacket.packet T (t:ℂ)
  have hp : (0:ℝ)<2*Real.pi := by positivity
  have hi : IntegrableOn (fun x:ℝ => KLCompactIsometry.synthesis h x/(x:ℂ)*
      BesselK.K (I*(t:ℂ)) x) (Ioi 0) := by
    simpa only [div_mul_eq_mul_div] using KLWholelineInversion.integrable_forward h
      (packet_even T) (LowTestSchwartzPacket.weightedProfile T hT) (weighted_eq T hT) t
  have H := (integrableOn_Ioi_comp_mul_left_iff
    (fun x:ℝ => KLCompactIsometry.synthesis h x/(x:ℂ)*BesselK.K (I*(t:ℂ)) x) 0 hp).mpr
      (by simpa only [mul_zero] using hi)
  apply (H.const_mul (2*Real.pi:ℝ)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (PoincareKLSeed.transform_integrand (KLCompactIsometry.synthesis h) t hy).symm

/-- The original low spectral weight is now bounded by the true infinite-modulus geometry.
Only the stronger exponential-logarithmic bounds remain as actual-seed premises. -/
theorem geometric_bound (T : ℝ) (hT : 0<T)
    (hFm : Integrable (momentDensity (profile T hT))) {CF : ℝ} (hCF : 0≤CF)
    (hFb : ∀r,‖profile T hT r‖≤CF*Real.exp r)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N) (hinj : Set.InjOn n (s:Set κ)) :
    (∫⁻t:ℝ,ENNReal.ofReal (ActualFrickeDensity.actualDensity χ t*
      (SpectralTest.lowTest T (t:ℂ)).re*‖OriginalFrickeCommonBessel.heckePolynomial χ s a n t‖^2)) ≤
      ENNReal.ofReal (2*Real.pi*OriginalNoncompactGeometricBound.geometry χ s a n (seed T)) := by
  have he := (isometry T hT).1
  rw [seed_eq T hT] at he
  have hi (t:ℝ) := integrable_transform T hT t
  simp only [seed_eq T hT] at hi
  have H := OriginalNoncompactGeometricBound.bound (profile T hT) (profile T hT).continuous
    hFm hCF hFb he hi χ hχ s a n N hN hn hnN hinj
  rw [←seed_eq T hT] at H
  simpa only [OriginalFrickeCommonBessel.weight,normalization T hT] using H

/-- A uniform quadratic bound for the actual low-test diagonal mass. -/
theorem exists_mass_bound : ∃C:ℝ,0<C ∧ ∀T:ℝ,1≤T → HyperbolicSeedDiagonal.mass (seed T)≤C*T^2 := by
  obtain ⟨C,hC,hb⟩ := SpectralTestMoments.exists_low_moment_bound
  refine ⟨(2/Real.pi^2)*C,by positivity,?_⟩
  intro T hT
  have hT0 : 0<T := lt_of_lt_of_le zero_lt_one hT
  obtain ⟨hi,hbT⟩ := hb T 1 hT (by norm_num) (by norm_num)
  simp only [Real.rpow_one,show (1:ℝ)+1=2 by norm_num,Real.rpow_two] at hi hbT
  have hpt (t:ℝ) (ht:0<t) :
      ‖LowTestSquareRootPacket.packet T (t:ℂ)‖^2*t*Real.sinh (Real.pi*t) ≤
        ‖SpectralTest.lowTest T (t:ℂ)‖*(1+|t|) := by
    have hsc : Real.sinh (Real.pi*t)≤Real.cosh (Real.pi*t) := by
      rw [Real.sinh_eq,Real.cosh_eq]
      linarith [Real.exp_pos (-(Real.pi*t))]
    calc
      _ ≤ ‖LowTestSquareRootPacket.packet T (t:ℂ)‖^2*t*Real.cosh (Real.pi*t) :=
        mul_le_mul_of_nonneg_left hsc (mul_nonneg (sq_nonneg _) ht.le)
      _ = ‖SpectralTest.lowTest T (t:ℂ)‖*t := by
        rw [←LowTestSquareRootPacket.norm_normalization T t]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [le_abs_self t]) (norm_nonneg _)
  have hInt := integral_mono_ae (LowTestSquareRootPacket.integrableOn_spectral_weight hT)
    hi.integrableOn (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpt t ht)
  have hfull := setIntegral_le_integral (s:=Ioi (0:ℝ)) hi (Filter.Eventually.of_forall fun t => by positivity)
  have he := (isometry T hT0).2
  change HyperbolicSeedDiagonal.mass (seed T)=_ at he
  rw [he]
  apply (mul_le_mul_of_nonneg_left (hInt.trans (hfull.trans hbT)) (by positivity : (0:ℝ)≤2/Real.pi^2)).trans_eq
  ring

end DirichletWeylBound.OriginalKLLowGeometry
