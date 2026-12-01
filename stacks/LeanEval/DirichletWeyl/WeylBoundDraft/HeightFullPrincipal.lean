module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightPrincipalOverlap
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightHalflinePrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightSeparatedResidues
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightPrincipalSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSmallPhaseBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeightFullPrincipal
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualPrincipalNonoscillatory ActualLargePhasePrincipal
open scoped ContDiff

/-- Full original principal coefficients throughout the genuine height-dependent frequency range, with fixed exponent32.
The large-phase branch retains the shifted integral and all fifteen nonempty residues;
the overlap branch controls the original expression directly. -/
theorem exists_bound (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ η K : ℝ, 7 ≤ N ∧ 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → (∀ i, M i ≤ (q:ℝ)^L) → (q:ℝ)/2 ≤ C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η) →
      NormalizedMinusEstimate.volumeScale k ≤ (q:ℝ)^3*T^3*(q:ℝ)^η →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖plusPrincipal χ T d k e M C Ψ‖/((q:ℝ)*C^2) ≤ K*J*T^32*(q:ℝ)^ε ∧
      ‖minusPrincipal χ T d k e M C Ψ‖/((q:ℝ)*C^2) ≤ K*J*T^32*(q:ℝ)^ε := by
  obtain ⟨η₀,K₀,hη₀,hη₀1,hK₀,h₀⟩ := HeightPrincipalOverlap.exists_bound L hL hε
  obtain ⟨c,ηs,Ks,hc,hc2,hηs,hηs1,hKs,hshift⟩ := HeightHalflinePrincipal.exists_bound L hL hε
  obtain ⟨A,Kr,hKr,hres⟩ := HeightSeparatedResidues.exists_bound L hL hη₀ hc hc2
  let η := min (η₀/2) ηs
  let N := max 7 (2*A+15)
  have hη : 0 < η := lt_min (half_pos hη₀) hηs
  have hηs' : η ≤ ηs := min_le_right _ _
  have hη₀' : η ≤ η₀ := (min_le_left _ _).trans (by linarith)
  have hη2 : 2*η ≤ η₀ := by have := min_le_left (η₀/2) ηs; dsimp [η]; linarith
  refine ⟨N,η,K₀+Ks+Kr,le_max_left _ _,hη,hηs'.trans hηs1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hMQ hClo hCQ hXup hμ hVup Ψ hΨ hs J hJ hΨJ
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hC : 0 < C := by linarith
  have hT0 : 0 < T := by linarith
  have he {η' : ℝ} (hle : η ≤ η') : (q:ℝ)^η ≤ (q:ℝ)^η' :=
    Real.rpow_le_rpow_of_exponent_le hq1 hle
  have hX₀ := hXup.trans (mul_le_mul_of_nonneg_left (he hη₀') (sq_nonneg T))
  have hμ₀ : ∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η₀ := fun i => (hμ i).trans (mul_le_mul_of_nonneg_left (he hη₀') (by positivity))
  have hV₀ := hVup.trans (mul_le_mul_of_nonneg_left (he hη₀') (by positivity))
  let P := (∏ i, M i)/C
  by_cases hsmall : P ≤ 4096*T^6*(q:ℝ)^η₀
  · have h := h₀ q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX₀ hμ₀ hsmall hV₀
      Ψ hΨ hs J hJ (fun j hj z hz => hΨJ j (by dsimp [N]; omega) z hz)
    have hup : K₀*J*T^32*(q:ℝ)^ε ≤ (K₀+Ks+Kr)*J*T^32*(q:ℝ)^ε := by gcongr; linarith
    exact ⟨h.1.trans hup,h.2.trans hup⟩
  · let X := NormalizedMinusEstimate.argumentScale k C
    let H := RescaledMinusFourierProfileJets.height T X (frequencyScale k M C)
    have hX : 0 < X := div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
    have hμabs : ∀ i, |frequencyScale k M C i| ≤ 16*T^2*(q:ℝ)^η := by
      intro i
      have hp : 0 < frequencyScale k M C i := div_pos (mul_pos (DyadicPoisson.scales_pos k i) (hM i)) hC
      rw [abs_of_pos hp]
      exact hμ i
    have hXT : X*T ≤ T^3*(q:ℝ)^η := by
      calc
        _ ≤ (T^2*(q:ℝ)^η)*T := mul_le_mul_of_nonneg_right hXup hT0.le
        _ = _ := by ring
    have hH : 0 ≤ H := by
      have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      dsimp [H,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]
      positivity
    have hHup : H ≤ 54*T^3*(q:ℝ)^η := by
      simpa [H,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale,add_assoc] using
        HeightOverlapParameters.height_le hq1 hT hη.le hXT hμabs
    obtain ⟨hP,hphase,hsep⟩ := HeightPrincipalSeparation.separated_of_large hq1 hT hη₀.le hη2 hH hHup (lt_of_not_ge hsmall)
    obtain ⟨hp,hm⟩ := hshift q hq2 hq χ hχ T d hT hTq hd k e M C hM hMQ hClo hCQ
      (hXup.trans (mul_le_mul_of_nonneg_left (he hηs') (sq_nonneg T)))
      (fun i => (hμ i).trans (mul_le_mul_of_nonneg_left (he hηs') (by positivity))) hP Ψ hΨ hs J hJ
      (fun j hj z hz => hΨJ j (by dsimp [N]; omega) z hz)
    obtain ⟨hrp,hrm⟩ := hres q hq2 hq χ hχ T d hT hTq hd k e M C η hM hMQ hClo hCQ hη.le (hηs'.trans hηs1)
      hXup hμ hVup hphase hsep Ψ hΨ hs J hJ
      (fun j hj z hz => hΨJ j (by dsimp [N]; omega) z hz)
    have hden : 0 ≤ (q:ℝ)*C^2 := by positivity
    have h30 : T^30 ≤ T^32 := pow_le_pow_right₀ hT (by norm_num)
    have hbase : 1 ≤ T^32*(q:ℝ)^ε := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hT) (Real.one_le_rpow hq1 hε.le)
    have hlast : Kr*J+Ks*J*T^30*(q:ℝ)^ε ≤ (K₀+Ks+Kr)*J*T^32*(q:ℝ)^ε := by
      calc
        _ ≤ Kr*J*(T^32*(q:ℝ)^ε)+Ks*J*T^32*(q:ℝ)^ε := add_le_add
          (le_mul_of_one_le_right (mul_nonneg hKr.le hJ) hbase) (by gcongr)
        _ = (Ks+Kr)*J*T^32*(q:ℝ)^ε := by ring
        _ ≤ _ := by gcongr; linarith
    exact ⟨(ActualSmallPhaseBound.norm_div_le hden hrp hp).trans hlast,
      (ActualSmallPhaseBound.norm_div_le hden hrm hm).trans hlast⟩

end DirichletWeylBound.HeightFullPrincipal
