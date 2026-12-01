module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfilePlusKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RescaledFourierProfileJets
open Complex Real MeasureTheory Set Filter CoupledPoissonWeight
open RescaledFourierProfile FourierProfileGeometry FourierProfilePlusKernel
open scoped ContDiff Topology FourierTransform RealInnerProductSpace

def height (T X : ℝ) (ν : Fin 3 → ℝ) : ℝ := 1+T+X+∑ i : Fin 3, |ν i|

def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (ν : Fin 3 → ℝ)
    (Ψ : FourSpace → ℂ) (u : Space) (z : FourSpace) : ℂ :=
  Ψ z*(Complex.exp (I*(FourierProfileGeometry.phase ν u z : ℂ))*family χ T Y₁ Y₂ X u z)

def integrated {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (ν : Fin 3 → ℝ)
    (Ψ : FourSpace → ℂ) (z : FourSpace) : ℂ := ∫ u : Space, integrand χ T Y₁ Y₂ X ν Ψ u z

lemma contDiff_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T Y₁ Y₂ X : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X)
    (ν : Fin 3 → ℝ) {Ψ : FourSpace → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (u : Space) :
    ContDiff ℝ ∞ (integrand χ T Y₁ Y₂ X ν Ψ u) :=
  hΨ.mul (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_phase ν u))).cexp).mul
    (contDiff_family χ hδ hδ' hT hY₁ hY₂ hX u))

lemma continuous_integrand_spatial {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ X : ℝ}
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X)
    (ν : Fin 3 → ℝ) (Ψ : FourSpace → ℂ) (z : FourSpace) :
    Continuous (fun u => integrand χ T Y₁ Y₂ X ν Ψ u z) := by
  have hp : Continuous (fun u : Space => FourierProfileGeometry.phase ν u z) := by
    unfold FourierProfileGeometry.phase
    fun_prop
  exact continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp hp)).cexp.mul
    (RescaledPlusJets.contDiff_unitKernel χ hT hY₁ hY₂ (mul_pos hX (reciprocal_pos z))).continuous)

lemma support_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (ν : Fin 3 → ℝ)
    (Ψ : FourSpace → ℂ) (u : Space) :
    Function.support (integrand χ T Y₁ Y₂ X ν Ψ u) ⊆ Function.support Ψ := by
  intro z hz he
  exact hz (show integrand χ T Y₁ Y₂ X ν Ψ u z = 0 by simp only [integrand,he,zero_mul])

lemma integrand_zero_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (ν : Fin 3 → ℝ)
    (Ψ : FourSpace → ℂ) {u : Space} (hu : DyadicRescale.profile u = 0) :
    integrand χ T Y₁ Y₂ X ν Ψ u = 0 := by
  funext z
  simp only [integrand,family_zero χ T Y₁ Y₂ X hu,Pi.zero_apply,mul_zero]

lemma integrand_zero_outside {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (ν : Fin 3 → ℝ)
    (Ψ : FourSpace → ℂ) {u : Space} (hu : u ∉ spatialBox) :
    integrand χ T Y₁ Y₂ X ν Ψ u = 0 := by
  apply integrand_zero_profile
  by_contra hn
  exact hu (fun i => RescaledMinusJets.profile_support hn i)

lemma integrand_deriv_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (ν : Fin 3 → ℝ)
    {Ψ : FourSpace → ℂ} (hs : Function.support Ψ ⊆ FourierProfileGeometry.box) (u : Space) (j : ℕ)
    {z : FourSpace} (hz : z ∉ FourierProfileGeometry.box) : iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z = 0 := by
  by_contra hn
  exact hz ((closure_minimal ((support_integrand χ T Y₁ Y₂ X ν Ψ u).trans hs) compact_box.isClosed)
    (support_iteratedFDeriv_subset j hn))

/-- Actual integrand jets, with derivative degree preserved by two geometric Leibniz estimates. -/
theorem exists_integrand_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ ν : Fin 3 → ℝ,
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ u : Space, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z‖ ≤
        C*J*X^(1-2*δ)*T^(1+2*δ)*(height T X ν)^j := by
  obtain ⟨A,hA,ha⟩ := exists_phase_jet_bound N
  obtain ⟨B,hB,hb⟩ := exists_family_jet_bound hδ hδ' N
  refine ⟨2^N*2^N*A*B,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ν Ψ hΨ hs J hJ hΨJ j hj u z
  have hsum : 0 ≤ ∑ i : Fin 3, |ν i| := Finset.sum_nonneg (fun i _ => abs_nonneg _ )
  have hH : 1 ≤ height T X ν := by dsimp [height]; linarith
  have hsize : frequencySize ν ≤ height T X ν := by dsimp [frequencySize,height]; linarith
  have hTX : T+X ≤ height T X ν := by dsimp [height]; linarith
  by_cases hz : z ∈ FourierProfileGeometry.box
  · by_cases hu0 : DyadicRescale.profile u = 0
    · rw [integrand_zero_profile χ T Y₁ Y₂ X ν Ψ hu0]
      simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      positivity
    · have hu : u ∈ spatialBox := fun i => RescaledMinusJets.profile_support hu0 i
      let f : FourSpace → ℂ := fun z => Complex.exp (I*(FourierProfileGeometry.phase ν u z : ℂ))
      let g : FourSpace → ℂ := family χ T Y₁ Y₂ X u
      have hf : ContDiff ℝ ∞ f := (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_phase ν u))).cexp
      have hg : ContDiff ℝ ∞ g := contDiff_family χ hδ hδ' hT hY₁ hY₂ hX u
      have hfg (k : ℕ) (hk : k ≤ N) :
          ‖iteratedFDeriv ℝ k (fun z => f z*g z) z‖ ≤
            (2^N*A*B*X^(1-2*δ)*T^(1+2*δ))*(height T X ν)^k := by
        have h := FourierProfileCalculus.mul_jet_bound hf hg hA.le
          (by positivity : 0 ≤ B*X^(1-2*δ)*T^(1+2*δ)) (by linarith : 0 ≤ height T X ν) k z
          (fun i hi => (ha ν u hu i (hi.trans hk) z hz).trans (by gcongr; dsimp [frequencySize]; positivity))
          (fun i hi => (hb χ T Y₁ Y₂ X hT hY₁ hY₂ hX u hu i (hi.trans hk) z hz).trans (by gcongr))
        apply h.trans
        calc
          _ = 2^k*A*B*X^(1-2*δ)*T^(1+2*δ)*(height T X ν)^k := by ring
          _ ≤ _ := by gcongr; norm_num
      have h := FourierProfileCalculus.mul_jet_bound hΨ (hf.mul hg) hJ
        (by positivity : 0 ≤ 2^N*A*B*X^(1-2*δ)*T^(1+2*δ)) (by linarith : 0 ≤ height T X ν) j z
        (fun i hi => (hΨJ i (hi.trans hj) z hz).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hH) hJ))
        (fun i hi => hfg i (hi.trans hj))
      change ‖iteratedFDeriv ℝ j (fun z => Ψ z*(f z*g z)) z‖ ≤ _
      apply h.trans
      calc
        _ = 2^j*2^N*A*B*J*X^(1-2*δ)*T^(1+2*δ)*(height T X ν)^j := by ring
        _ ≤ _ := by gcongr; norm_num
  · rw [integrand_deriv_zero χ T Y₁ Y₂ X ν hs u j hz,norm_zero]
    positivity

lemma phase_eq_fourier (ε μ : Fin 3 → ℝ) (u : Space) {z : FourSpace} (hz : z ∈ FourierProfileGeometry.box) :
    FourierProfileGeometry.phase (fun i => ε i*μ i) u z = -2*Real.pi*⟪u,frequency ε μ z⟫ := by
  simp only [FourierProfileGeometry.phase,frequency,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
    reciprocal,denominator_eq hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The globally extended parameter integral agrees exactly with the genuine fixed-box Fourier profile. -/
lemma integrated_eq_unitPlus {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (ε μ : Fin 3 → ℝ)
    {Ψ : FourSpace → ℂ} (hs : Function.support Ψ ⊆ FourierProfileGeometry.box) :
    integrated χ T Y₁ Y₂ X (fun i => ε i*μ i) Ψ = unitPlus χ T Y₁ Y₂ X ε μ Ψ := by
  funext z
  by_cases hΨ : Ψ z = 0
  · simp only [integrated,integrand,unitPlus,hΨ,zero_mul,integral_zero]
  · have hz := hs hΨ
    rw [integrated,unitPlus,Real.fourier_eq',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with u
    simp only [integrand,phase_eq_fourier ε μ u hz,family,reciprocal,denominator_eq hz,
      div_eq_mul_inv,smul_eq_mul]
    rw [mul_comm I]

lemma dominated_jets {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T Y₁ Y₂ X : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X)
    (ν : Fin 3 → ℝ) {Ψ : FourSpace → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : Function.support Ψ ⊆ FourierProfileGeometry.box) :
    ∀ j : ℕ, ∃ g : Space → ℝ, Integrable g ∧ ∀ u z,
      ‖iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z‖ ≤ g u := by
  intro j
  obtain ⟨J,hJ,hΨJ⟩ := CompactJetBounds.exists_jet_bound hΨ compact_box j
  obtain ⟨C,hC,hb⟩ := exists_integrand_jet_bound hδ hδ' j
  let A := C*J*X^(1-2*δ)*T^(1+2*δ)*(height T X ν)^j
  refine ⟨spatialBox.indicator (fun _ => A),
    (integrableOn_const compact_spatialBox.measure_lt_top.ne).integrable_indicator compact_spatialBox.measurableSet,?_⟩
  intro u z
  by_cases hu : u ∈ spatialBox
  · rw [Set.indicator_of_mem hu]
    exact hb χ T Y₁ Y₂ X hT hY₁ hY₂ hX ν Ψ hΨ hs J (by linarith) hΨJ j le_rfl u z
  · rw [Set.indicator_of_notMem hu,integrand_zero_outside χ T Y₁ Y₂ X ν Ψ hu]
    simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero,le_refl]

lemma taylor_integrated {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T Y₁ Y₂ X : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X)
    (ν : Fin 3 → ℝ) {Ψ : FourSpace → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : Function.support Ψ ⊆ FourierProfileGeometry.box) :
    HasFTaylorSeriesUpTo ∞ (integrated χ T Y₁ Y₂ X ν Ψ)
      (fun z j => ∫ u : Space, iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z) := by
  apply JointSmoothIntegral.hasFTaylorSeries_integral_of_dominated_jets volume
  · exact contDiff_integrand χ hδ hδ' hT hY₁ hY₂ hX ν hΨ
  · intro j z
    exact (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv _
      (fun z => (continuous_integrand_spatial χ hT hY₁ hY₂ hX ν Ψ z).stronglyMeasurable)
      (contDiff_integrand χ hδ hδ' hT hY₁ hY₂ hX ν hΨ) j z).aestronglyMeasurable
  · exact dominated_jets χ hδ hδ' hT hY₁ hY₂ hX ν hΨ hs

/-- True Frechet jets of the compact parameter integral have explicit scale degree N. -/
theorem exists_integrated_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ ν : Fin 3 → ℝ,
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (integrated χ T Y₁ Y₂ X ν Ψ) z‖ ≤
        C*J*X^(1-2*δ)*T^(1+2*δ)*(height T X ν)^N := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_jet_bound hδ hδ' N
  let V := (volume spatialBox).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(V+1)*C,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ν Ψ hΨ hs J hJ hΨJ j hj z
  have hsum : 0 ≤ ∑ i : Fin 3, |ν i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hH : 1 ≤ height T X ν := by dsimp [height]; linarith
  let A := C*J*X^(1-2*δ)*T^(1+2*δ)*(height T X ν)^N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm : AEStronglyMeasurable (fun u => iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z) :=
    (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv _
      (fun z => (continuous_integrand_spatial χ hT hY₁ hY₂ hX ν Ψ z).stronglyMeasurable)
      (contDiff_integrand χ hδ hδ' hT hY₁ hY₂ hX ν hΨ) j z).aestronglyMeasurable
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
  rw [← (taylor_integrated χ hδ hδ' hT hY₁ hY₂ hX ν hΨ hs).eq_iteratedFDeriv (m := j) (by simp) z]
  calc
    _ ≤ ∫ u : Space, ‖iteratedFDeriv ℝ j (integrand χ T Y₁ Y₂ X ν Ψ u) z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : Space, spatialBox.indicator (fun _ => A) u := integral_mono hi.norm hg hbound
    _ = V*A := by rw [integral_indicator compact_spatialBox.measurableSet,setIntegral_const,smul_eq_mul]; rfl
    _ ≤ _ := by dsimp [A]; nlinarith

/-- The actual normalized unit Fourier profile is globally smooth. -/
theorem contDiff_unitPlus {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T Y₁ Y₂ X : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X)
    (ε μ : Fin 3 → ℝ) {Ψ : FourSpace → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : Function.support Ψ ⊆ FourierProfileGeometry.box) :
    ContDiff ℝ ∞ (unitPlus χ T Y₁ Y₂ X ε μ Ψ) := by
  rw [← integrated_eq_unitPlus χ T Y₁ Y₂ X ε μ hs]
  exact (taylor_integrated χ hδ hδ' hT hY₁ hY₂ hX (fun i => ε i*μ i) hΨ hs).contDiff

/-- True unit Fourier jets with explicit signed-frequency size and degree N. -/
theorem exists_unitPlus_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ ε μ : Fin 3 → ℝ,
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (unitPlus χ T Y₁ Y₂ X ε μ Ψ) z‖ ≤
        C*J*X^(1-2*δ)*T^(1+2*δ)*(height T X (fun i => ε i*μ i))^N := by
  obtain ⟨C,hC,hb⟩ := exists_integrated_jet_bound hδ hδ' N
  refine ⟨C,hC,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX ε μ Ψ hΨ hs J hJ hΨJ j hj z
  rw [← integrated_eq_unitPlus χ T Y₁ Y₂ X ε μ hs]
  exact hb χ T Y₁ Y₂ X hT hY₁ hY₂ hX _ Ψ hΨ hs J hJ hΨJ j hj z

/-- Physical bare Fourier jets, with the exact sqrt(volume)/(2I) prefactor absorbed as 1/2. -/
theorem exists_barePlus_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
      (n : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ),
      1 ≤ T → 0 < d → 0 < C → ∀ ε : Fin 3 → ℝ,
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (barePlus χ T d n ε (physicalScales q M C) Ψ) z‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*
          (NormalizedMinusEstimate.argumentScale n C)^(1-2*δ)*T^(1+2*δ)*
          (height T (NormalizedMinusEstimate.argumentScale n C) (fun i => ε i*frequencyScale n M C i))^N := by
  obtain ⟨K,hK,hb⟩ := exists_unitPlus_jet_bound hδ hδ' N
  refine ⟨K/2,by positivity,?_⟩
  intro q _ χ T d n M C hT hd hC ε Ψ hΨ hs J hJ hΨJ j hj z
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hY₁ : 0 < DyadicRescale.firstScale q n := div_pos (DyadicPoisson.scales_pos n 0) hq
  have hY₂ : 0 < DyadicRescale.secondScale q d n := by
    unfold DyadicRescale.secondScale
    exact div_pos (mul_pos (mul_pos (pow_pos hd 2) (DyadicPoisson.scales_pos n 1))
      (DyadicPoisson.scales_pos n 2)) (pow_pos hq 2)
  have hX : 0 < NormalizedMinusEstimate.argumentScale n C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hC
  rw [barePlus_eq_unitPlus]
  change ‖iteratedFDeriv ℝ j (fun z =>
    ((Real.sqrt (NormalizedMinusEstimate.volumeScale n) : ℂ)/(2*I)) •
      unitPlus χ T (DyadicRescale.firstScale q n) (DyadicRescale.secondScale q d n)
        (NormalizedMinusEstimate.argumentScale n C) ε (frequencyScale n M C) Ψ z) z‖ ≤ _
  have huc := contDiff_unitPlus χ hδ hδ' hT hY₁ hY₂ hX ε (frequencyScale n M C) hΨ hs
  rw [iteratedFDeriv_const_smul_apply' (huc.of_le (by simp)).contDiffAt,norm_smul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num only [norm_mul,Complex.norm_ofNat,norm_I,mul_one]
  have h := mul_le_mul_of_nonneg_left
    (hb χ T _ _ _ hT hY₁ hY₂ hX ε (frequencyScale n M C) Ψ hΨ hs J hJ hΨJ j hj z)
    (show 0 ≤ Real.sqrt (NormalizedMinusEstimate.volumeScale n)/2 by positivity)
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · rfl
  · ring

/-- For genuine signs, all frequency dependence is at most sum_i |mu_i|, still to degree N. -/
theorem exists_barePlus_sign_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
      (n : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ),
      1 ≤ T → 0 < d → 0 < C → ∀ ε : Fin 3 → ℝ, (∀ i, |ε i| ≤ 1) →
      ∀ Ψ : FourSpace → ℂ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ i ≤ N, ∀ z ∈ FourierProfileGeometry.box, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ J) →
      ∀ j ≤ N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (barePlus χ T d n ε (physicalScales q M C) Ψ) z‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*
          (NormalizedMinusEstimate.argumentScale n C)^(1-2*δ)*T^(1+2*δ)*
          (height T (NormalizedMinusEstimate.argumentScale n C) (frequencyScale n M C))^N := by
  obtain ⟨K,hK,hb⟩ := exists_barePlus_jet_bound hδ hδ' N
  refine ⟨K,hK,?_⟩
  intro q _ χ T d n M C hT hd hC ε hε Ψ hΨ hs J hJ hΨJ j hj z
  apply (hb χ T d n M C hT hd hC ε Ψ hΨ hs J hJ hΨJ j hj z).trans
  have hX : 0 < NormalizedMinusEstimate.argumentScale n C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hC
  have hsum : ∑ i : Fin 3, |ε i*frequencyScale n M C i| ≤ ∑ i : Fin 3, |frequencyScale n M C i| := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hε i) (abs_nonneg (frequencyScale n M C i))
  have hs0 : 0 ≤ ∑ i : Fin 3, |ε i*frequencyScale n M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hh : 0 ≤ height T (NormalizedMinusEstimate.argumentScale n C) (fun i => ε i*frequencyScale n M C i) := by
    dsimp [height]; linarith
  gcongr
  dsimp [height]
  linarith

lemma compact_barePlus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) (n : DyadicSeries.Scale)
    (ε : Fin 3 → ℝ) (L : Fin 4 → ℝ) {Ψ : FourSpace → ℂ}
    (hs : Function.support Ψ ⊆ FourierProfileGeometry.box) :
    HasCompactSupport (barePlus χ T d n ε L Ψ) :=
  compact_box.of_isClosed_subset isClosed_closure (closure_minimal
    ((support_barePlus χ T d n ε L Ψ).trans hs) compact_box.isClosed)

end DirichletWeylBound.RescaledFourierProfileJets
