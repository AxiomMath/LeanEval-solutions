module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralFiniteUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSpectralPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.CoshSpectralFinitePhysical
open CoupledPoissonWeight DyadicRescale NormalizedMinusEstimate CoshSpatialPhysical

/-- Inverse of the original dyadic spatial dilation. -/
def unscale (n : DyadicSeries.Scale) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => x i/DyadicPoisson.scales n i)

lemma unscale_scale (n : DyadicSeries.Scale) (u : Space) : unscale n (scale n u)=u := by
  ext i
  exact mul_div_cancel_left₀ _ (DyadicPoisson.scales_pos n i).ne'

lemma scale_unscale (n : DyadicSeries.Scale) (x : Space) : scale n (unscale n x)=x := by
  ext i
  exact mul_div_cancel₀ _ (DyadicPoisson.scales_pos n i).ne'

lemma contDiff_unscale (n : DyadicSeries.Scale) : ContDiff ℝ ∞ (unscale n) :=
  DyadicFourierRescale.coordinates.symm.contDiff.comp
    (contDiff_pi.mpr (fun i => (CoupledPoissonWeight.contDiff_coordinate i).div_const _))

/-- The two actual signed amplitudes, with every finite spectral correction and the original 1/(2i). -/
def signedAmplitude (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (x : Space) : ℂ :=
  prefactor T c s n*CoshSpectralFiniteUnit.unit χ R T (firstScale q n) (secondScale q d n)
    s (argumentScale n c) (unscale n x)

lemma signedAmplitude_scale (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (u : Space) :
    signedAmplitude R χ T d c s n (scale n u)=
      prefactor T c s n*CoshSpectralFiniteUnit.unit χ R T (firstScale q n) (secondScale q d n)
        s (argumentScale n c) u := by rw [signedAmplitude,unscale_scale]

lemma contDiff_signedAmplitude (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 1≤T) (hd : 0<d) (c s : ℝ) (n : DyadicSeries.Scale) :
    ContDiff ℝ ∞ (signedAmplitude R χ T d c s n) :=
  contDiff_const.mul ((CoshSpectralFiniteUnit.contDiff_unit χ R hT (firstScale_pos n)
    (secondScale_pos hd n) s _).comp (contDiff_unscale n))

lemma signedAmplitude_zero (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) {x : Space} (hx : (NormalizedDyadicWeight.cutoff n).value x=0) :
    signedAmplitude R χ T d c s n x=0 := by
  have hu : profile (unscale n x)=0 := by
    have he := normalized_cutoff_scale n (unscale n x)
    rw [scale_unscale,hx] at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right (Real.sqrt_pos.mpr (volumeScale_pos n)).ne'
  unfold signedAmplitude
  rw [show CoshSpectralFiniteUnit.unit χ R T (firstScale q n) (secondScale q d n) s
    (argumentScale n c) (unscale n x)=0 from not_not.mp
      (fun hn => CoshSpectralFiniteUnit.support_unit χ R T _ _ s _ hn hu),mul_zero]

lemma compact_signedAmplitude (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) : HasCompactSupport (signedAmplitude R χ T d c s n) :=
  HasCompactSupport.of_support_subset_isCompact (NormalizedDyadicWeight.cutoff n).compact
    (fun _x hx => subset_closure (fun hz => hx (signedAmplitude_zero R χ T d c s n hz)))

/-- Exact spectral normalization at every point, with no support term deleted. -/
lemma signedAmplitude_eq (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    {c : ℝ} (hc : 0<c) (n : DyadicSeries.Scale) (x : Space) :
    signedAmplitude R χ T d c s n x=
      ((NormalizedDyadicWeight.cutoff n).value x : ℂ)*(T : ℂ)^2/(2*I*(Real.pi : ℂ))*
        CoshSpectralSigns.prefactor s (besselArgument c x)*
        CoshSpectralLocalized.profile χ R 0 0 T (firstVariable q x) (secondVariable q d x) s (besselArgument c x) := by
  obtain ⟨u,rfl⟩ := DyadicFourierRescale.scale_surjective n x
  rw [signedAmplitude_scale,CoshSpectralFiniteUnit.unit_eq_profile]
  by_cases hu : profile u=0
  · simp [CoshSpatialUnit.multiplier,hu,normalized_cutoff_scale]
  have hb : 4*Real.pi*argumentScale n c*Real.sqrt (u 0*u 1*u 2)=argumentScale n c*RescaledMinusJets.bessel u := by
    simp only [RescaledMinusJets.bessel,RescaledMinusJets.coord_eq hu]
    ring
  rw [normalized_cutoff_scale,firstVariable_scale,secondVariable_scale,besselArgument_scale,hb]
  unfold prefactor CoshSpatialUnit.multiplier CoshSpectralSigns.prefactor
  rw [sqrt_factor (argumentScale_pos hc n) (zero_lt_one.trans_le (RescaledMinusJets.bessel_lower u))]
  simp only [RescaledMinusJets.first,RescaledMinusJets.second,RescaledMinusJets.coord_eq hu]
  unfold TriplePhaseStationaryDyadic.heightScale
  have he : I*((s*Real.pi/4 : ℝ) : ℂ)=I*(s : ℂ)*Real.pi/4 := by push_cast;ring
  rw [he]
  push_cast
  ring

lemma signedAmplitude_one {q : ℕ} (χ : DirichletCharacter ℂ q) {T c : ℝ}
    (hT : T≠0) (hc : 0<c) (d s : ℝ) (n : DyadicSeries.Scale) (x : Space) :
    signedAmplitude 1 χ T d c s n x=TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n x := by
  obtain ⟨u,rfl⟩ := DyadicFourierRescale.scale_surjective n x
  rw [signedAmplitude_scale,CoshSpectralFiniteUnit.unit_one,CoshSpatialPhysical.signedAmplitude_scale χ hT hc]

/-- The literal root full finite main equals the two genuine oscillatory main amplitudes. -/
lemma main_eq (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ)
    {c : ℝ} (hc : 0<c) (n : DyadicSeries.Scale) (x : Space) :
    ActualSpectralPhysical.main R χ T d c n x=
      TriplePhaseFourier.oscillatoryMain 1 c (signedAmplitude R χ T d c 1 n) x+
      TriplePhaseFourier.oscillatoryMain (-1) c (signedAmplitude R χ T d c (-1) n) x := by
  have hp (s : ℝ) : (I*((2*Real.pi/c : ℝ) : ℂ))*((2*s*TriplePhaseGeometry.height x : ℝ) : ℂ)=
      I*((s*besselArgument c x : ℝ) : ℂ) := by
    unfold besselArgument TriplePhaseGeometry.height
    push_cast
    ring
  simp only [TriplePhaseFourier.oscillatoryMain,hp,signedAmplitude_eq R χ T d _ hc]
  unfold ActualSpectralPhysical.main CoshSpectralLocalized.main CoshSpectralLocalized.signedMain
  ring

/-- All spectral corrections retain the same physical height exponent on X>=T². -/
theorem exists_signedAmplitude_bound (R N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale),
      1≤T → 0<d → 0<c → |s|≤1 → T^2≤argumentScale n c →
      ∀ j≤N, ∀ u : Space,
      ‖iteratedFDeriv ℝ j (fun v => signedAmplitude R χ T d c s n (scale n v)) u‖≤
        C*T^2/(TriplePhaseStationaryDyadic.heightScale n*Real.sqrt (argumentScale n c)) := by
  obtain ⟨C,hC,hb⟩ := CoshSpectralFiniteUnit.exists_unit_bound R N
  refine ⟨C/(2*Real.pi),by positivity,?_⟩
  intro q _ χ T d c s n hT hd hc hs hX j hj u
  have hY₁ := firstScale_pos (q := q) n
  have hY₂ := secondScale_pos (q := q) hd n
  have he : (fun v => signedAmplitude R χ T d c s n (scale n v))=
      fun v => prefactor T c s n*CoshSpectralFiniteUnit.unit χ R T (firstScale q n) (secondScale q d n)
        s (argumentScale n c) v := funext (signedAmplitude_scale R χ T d c s n)
  rw [he]
  change ‖iteratedFDeriv ℝ j (fun v => prefactor T c s n • CoshSpectralFiniteUnit.unit χ R T
    (firstScale q n) (secondScale q d n) s (argumentScale n c) v) u‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((CoshSpectralFiniteUnit.contDiff_unit χ R hT hY₁ hY₂ s _).of_le (by simp)).contDiffAt,
    norm_smul,prefactor_norm hc]
  have hH := TriplePhaseStationaryDyadic.heightScale_pos n
  have hX0 := argumentScale_pos hc n
  calc
    _ ≤ ((1/(2*Real.pi))*(T^2/(TriplePhaseStationaryDyadic.heightScale n*Real.sqrt (argumentScale n c))))*C :=
      mul_le_mul_of_nonneg_left (hb χ T _ _ s _ hT hY₁ hY₂ hs hX j hj u) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.CoshSpectralFinitePhysical
