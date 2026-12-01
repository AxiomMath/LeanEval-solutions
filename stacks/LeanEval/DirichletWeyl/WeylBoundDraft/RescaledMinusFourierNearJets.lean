module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileMinusNearKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusFourierProfileJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RescaledMinusFourierNearJets
open Complex Real MeasureTheory Set Filter CoupledPoissonWeight
open RescaledFourierProfile RescaledMinusFourierProfile FourierProfileGeometry FourierProfileMinusKernel
open RescaledMinusFourierProfileJets
open scoped ContDiff Topology FourierTransform RealInnerProductSpace

theorem exists_integrand_jet_bound {δ Adec : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hAdec : 0 < Adec) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ ν : Fin 3 → ℝ,
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ u : Space, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z‖ ≤
        C*J*X^(1-2*δ)*T^3*decay Adec T X*(height T X ν)^j := by
  obtain ⟨A,hA,ha⟩ := exists_phase_jet_bound N
  obtain ⟨B,hB,hb⟩ := FourierProfileMinusNearKernel.exists_family_jet_bound hδ hδ' N hAdec
  refine ⟨2^N*2^N*A*B,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ν Ψ hΨ hs J hJ hΨJ j hj u z
  have hsum : 0 ≤ ∑ i : Fin 3, |ν i| := Finset.sum_nonneg (fun i _ => abs_nonneg _ )
  have hS : 0 ≤ derivativeScale T X := by dsimp [derivativeScale]; positivity
  have hdec := (decay_pos Adec (by linarith : 0 < T) hX).le
  have hH : 1 ≤ height T X ν := by dsimp [height]; linarith
  have hsize : frequencySize ν ≤ height T X ν := by dsimp [frequencySize,height]; linarith
  have hTX : derivativeScale T X ≤ height T X ν := by dsimp [height]; linarith
  by_cases hz : z ∈ FourierProfileGeometry.box
  · by_cases hu0 : DyadicRescale.profile u = 0
    · rw [integrand_zero_profile χ T Y₁ Y₂ X ν Ψ hu0]
      simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      positivity
    · have hu : u ∈ spatialBox := fun i => RescaledMinusJets.profile_support hu0 i
      let f : FourSpace → ℂ := fun z => Complex.exp (I*(FourierProfileGeometry.phase ν u z : ℂ))
      let g : FourSpace → ℂ := family χ T Y₁ Y₂ X u
      have hf : ContDiff ℝ ∞ f := (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_phase ν u))).cexp
      have hg : ContDiff ℝ ∞ g := contDiff_family χ hT hY₁ hY₂ hX u
      have hfg (k : ℕ) (hk : k ≤ N) :
          ‖iteratedFDeriv ℝ k (fun z => f z*g z) z‖ ≤
            (2^N*A*B*X^(1-2*δ)*T^3*decay Adec T X)*(height T X ν)^k := by
        have h := FourierProfileCalculus.mul_jet_bound hf hg hA.le
          (by positivity : 0 ≤ B*X^(1-2*δ)*T^3*decay Adec T X) (by linarith : 0 ≤ height T X ν) k z
          (fun i hi => (ha ν u hu i (hi.trans hk) z hz).trans (by gcongr; dsimp [frequencySize]; positivity))
          (fun i hi => (hb χ T Y₁ Y₂ X hT hY₁ hY₂ hX u hu i (hi.trans hk) z hz).trans (by
            calc
              _ = B*X^(1-2*δ)*T^3*decay Adec T X*(derivativeScale T X)^i := by ring
              _ ≤ _ := by gcongr))
        apply h.trans
        calc
          _ = 2^k*A*B*X^(1-2*δ)*T^3*decay Adec T X*(height T X ν)^k := by ring
          _ ≤ _ := by gcongr; norm_num
      have h := FourierProfileCalculus.mul_jet_bound hΨ (hf.mul hg) hJ
        (by positivity : 0 ≤ 2^N*A*B*X^(1-2*δ)*T^3*decay Adec T X) (by linarith : 0 ≤ height T X ν) j z
        (fun i hi => (hΨJ i (hi.trans hj) z hz).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hH) hJ))
        (fun i hi => hfg i (hi.trans hj))
      change ‖iteratedFDeriv ℝ j (fun z => Ψ z*(f z*g z)) z‖ ≤ _
      apply h.trans
      calc
        _ = 2^j*2^N*A*B*J*X^(1-2*δ)*T^3*decay Adec T X*(height T X ν)^j := by ring
        _ ≤ _ := by gcongr; norm_num
  · rw [integrand_deriv_zero χ T Y₁ Y₂ X ν hs u j hz,norm_zero]
    positivity

theorem exists_integrated_jet_bound {δ Adec : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hAdec : 0 < Adec) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ ν : Fin 3 → ℝ,
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (integrated χ T Y₁ Y₂ X ν Ψ) z‖ ≤
        C*J*X^(1-2*δ)*T^3*decay Adec T X*(height T X ν)^N := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_jet_bound hδ hδ' hAdec N
  let V := (volume spatialBox).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(V+1)*C,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ν Ψ hΨ hs J hJ hΨJ j hj z
  have hsum : 0 ≤ ∑ i : Fin 3, |ν i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hS : 0 ≤ derivativeScale T X := by dsimp [derivativeScale]; positivity
  have hdec := (decay_pos Adec (by linarith : 0 < T) hX).le
  have hH : 1 ≤ height T X ν := by dsimp [height]; linarith
  let A := C*J*X^(1-2*δ)*T^3*decay Adec T X*(height T X ν)^N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm : AEStronglyMeasurable (fun u => iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z) :=
    (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv _
      (fun z => (continuous_integrand_spatial χ hT hY₁ hY₂ hX ν Ψ z).stronglyMeasurable)
      (contDiff_integrand χ hAdec hT hY₁ hY₂ hX ν hΨ) j z).aestronglyMeasurable
  have hg : Integrable (spatialBox.indicator (fun _ : Space => A)) :=
    (integrableOn_const compact_spatialBox.measure_lt_top.ne).integrable_indicator compact_spatialBox.measurableSet
  have hbound (u : Space) : ‖iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z‖ ≤
      spatialBox.indicator (fun _ => A) u := by
    by_cases hu : u ∈ spatialBox
    · rw [Set.indicator_of_mem hu]
      exact (hb χ T Y₁ Y₂ X hT hY₁ hY₂ hX ν Ψ hΨ hs J hJ hΨJ j hj u z).trans (by dsimp [A]; gcongr)
    · rw [Set.indicator_of_notMem hu,integrand_zero_outside χ T Y₁ Y₂ X ν Ψ hu]
      simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero,le_refl]
  have hi := hg.mono' hm (Eventually.of_forall hbound)
  rw [← (taylor_integrated χ hAdec hT hY₁ hY₂ hX ν hΨ hs).eq_iteratedFDeriv (m := j) (by simp) z]
  calc
    _ ≤ ∫ u : Space, ‖iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : Space, spatialBox.indicator (fun _ => A) u := integral_mono hi.norm hg hbound
    _ = V*A := by rw [integral_indicator compact_spatialBox.measurableSet,setIntegral_const,smul_eq_mul]; rfl
    _ ≤ _ := by dsimp [A]; nlinarith

theorem exists_unitMinus_jet_bound {δ Adec : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hAdec : 0 < Adec) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ ε μ : Fin 3 → ℝ,
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (unitMinus χ T Y₁ Y₂ X ε μ Ψ) z‖ ≤
        C*J*X^(1-2*δ)*T^3*decay Adec T X*(height T X (fun i => ε i*μ i))^N := by
  obtain ⟨C,hC,hb⟩ := exists_integrated_jet_bound hδ hδ' hAdec N
  refine ⟨C,hC,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ε μ Ψ hΨ hs J hJ hΨJ j hj z
  rw [← integrated_eq_unitMinus χ T Y₁ Y₂ X ε μ hs]
  exact hb χ T Y₁ Y₂ X hT hY₁ hY₂ hX _ Ψ hΨ hs J hJ hΨJ j hj z

/-- Physical bare Fourier jets, with the exact square-root-volume prefactor. -/
theorem exists_bareMinus_jet_bound {δ Adec : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hAdec : 0 < Adec) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
      (n : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ),
      1 ≤ T → 0 < d → 0 < C → ∀ ε : Fin 3 → ℝ,
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (bareMinus χ T d n ε (physicalScales q M C) Ψ) z‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*
          (NormalizedMinusEstimate.argumentScale n C)^(1-2*δ)*T^3*decay Adec T (NormalizedMinusEstimate.argumentScale n C)*
          (height T (NormalizedMinusEstimate.argumentScale n C) (fun i => ε i*frequencyScale n M C i))^N := by
  obtain ⟨K,hK,hb⟩ := exists_unitMinus_jet_bound hδ hδ' hAdec N
  refine ⟨K,hK,?_⟩
  intro q _ χ T d n M C hT hd hC ε Ψ hΨ hs J hJ hΨJ j hj z
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hY₁ : 0 < DyadicRescale.firstScale q n := div_pos (DyadicPoisson.scales_pos n 0) hq
  have hY₂ : 0 < DyadicRescale.secondScale q d n := by
    unfold DyadicRescale.secondScale
    exact div_pos (mul_pos (mul_pos (pow_pos hd 2) (DyadicPoisson.scales_pos n 1))
      (DyadicPoisson.scales_pos n 2)) (pow_pos hq 2)
  have hX : 0 < NormalizedMinusEstimate.argumentScale n C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hC
  have hdec := (decay_pos Adec (by linarith : 0 < T) hX).le
  rw [bareMinus_eq_unitMinus]
  change ‖iteratedFDeriv ℝ j (fun z =>
    (Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ) •
      unitMinus χ T (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n)
        (NormalizedMinusEstimate.argumentScale n C) ε (frequencyScale n M C) Ψ z) z‖ ≤ _
  have huc := contDiff_unitMinus χ hAdec hT hY₁ hY₂ hX ε (frequencyScale n M C) hΨ hs
  rw [iteratedFDeriv_const_smul_apply' (huc.of_le (by simp)).contDiffAt,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := mul_le_mul_of_nonneg_left
    (hb χ T _ _ _ hT hY₁ hY₂ hX ε (frequencyScale n M C) Ψ hΨ hs J hJ hΨJ j hj z)
    (show 0 ≤ Real.sqrt (NormalizedMinusEstimate.volumeScale n) by positivity)
  refine (le_of_eq rfl).trans (h.trans_eq ?_)
  ring

/-- For genuine signs, all frequency dependence is at most sum_i |mu_i|, still to degree N. -/
theorem exists_bareMinus_sign_jet_bound {δ Adec : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hAdec : 0 < Adec) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
      (n : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ),
      1 ≤ T → 0 < d → 0 < C → ∀ ε : Fin 3 → ℝ, (∀ i, |ε i| ≤ 1) →
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (bareMinus χ T d n ε (physicalScales q M C) Ψ) z‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*
          (NormalizedMinusEstimate.argumentScale n C)^(1-2*δ)*T^3*decay Adec T (NormalizedMinusEstimate.argumentScale n C)*
          (height T (NormalizedMinusEstimate.argumentScale n C) (frequencyScale n M C))^N := by
  obtain ⟨K,hK,hb⟩ := exists_bareMinus_jet_bound hδ hδ' hAdec N
  refine ⟨K,hK,?_⟩
  intro q _ χ T d n M C hT hd hC ε hε Ψ hΨ hs J hJ hΨJ j hj z
  apply (hb χ T d n M C hT hd hC ε Ψ hΨ hs J hJ hΨJ j hj z).trans
  have hX : 0 < NormalizedMinusEstimate.argumentScale n C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hC
  have hdec := (decay_pos Adec (by linarith : 0 < T) hX).le
  have hsum : ∑ i : Fin 3, |ε i*frequencyScale n M C i| ≤ ∑ i : Fin 3, |frequencyScale n M C i| := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hε i) (abs_nonneg (frequencyScale n M C i))
  have hs0 : 0 ≤ ∑ i : Fin 3, |ε i*frequencyScale n M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hh : 0 ≤ height T (NormalizedMinusEstimate.argumentScale n C) (fun i => ε i*frequencyScale n M C i) := by
    dsimp [height,derivativeScale]; nlinarith
  gcongr
  dsimp [height]
  linarith

end DirichletWeylBound.RescaledMinusFourierNearJets
