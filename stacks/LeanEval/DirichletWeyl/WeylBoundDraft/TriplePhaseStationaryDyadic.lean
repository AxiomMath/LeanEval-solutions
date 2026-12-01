module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseCoshMain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseStationaryDyadic
open ProductMellin TriplePhaseGeometry TriplePhaseStationaryAmplitude

def heightScale (n : DyadicSeries.Scale) : ℝ := Real.sqrt (NormalizedMinusEstimate.volumeScale n)
def frequencyParameters (s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : Param :=
  fun i => s*m i*DyadicPoisson.scales n i/heightScale n

def main (s c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) (f : Vector → ℂ) : ℂ :=
  (NormalizedMinusEstimate.volumeScale n : ℂ)*TriplePhaseStationaryIntegral.main s (heightScale n/c)
    (frequencyParameters s n m) (fun u => f (DyadicRescale.scale n u))

lemma heightScale_pos (n : DyadicSeries.Scale) : 0<heightScale n :=
  Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)

lemma heightScale_sq (n : DyadicSeries.Scale) : (heightScale n)^2=NormalizedMinusEstimate.volumeScale n :=
  Real.sq_sqrt (NormalizedMinusEstimate.volumeScale_pos n).le

lemma normalized_phase {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) (u : Vector) :
    phase (s*heightScale n) (fun i => m i*DyadicPoisson.scales n i) u=
      heightScale n*phase s (fun i => s*frequencyParameters s n m i) u := by
  have he (i : Fin 3) : s*frequencyParameters s n m i=m i*DyadicPoisson.scales n i/heightScale n := by
    unfold frequencyParameters
    calc
      _ = s^2*(m i*DyadicPoisson.scales n i/heightScale n) := by ring
      _ = _ := by rw [hs,one_mul]
  simp_rw [he]
  unfold phase
  simp only [Fin.sum_univ_three]
  field_simp [(heightScale_pos n).ne']

/-- Exact anisotropic rescaling to the normalized stationary integral. -/
lemma integral_eq {s : ℝ} (hs : s^2=1) (c : ℝ) (n : DyadicSeries.Scale)
    (m : Fin 3 → ℝ) (f : Vector → ℂ) :
    TriplePhaseIntegral.integral s 1 c m f=(NormalizedMinusEstimate.volumeScale n : ℂ)*
      TriplePhaseStationaryIntegral.integral s (heightScale n/c) (frequencyParameters s n m)
        (fun u => f (DyadicRescale.scale n u)) := by
  rw [TriplePhaseFourier.integral_scale]
  congr 1
  unfold TriplePhaseIntegral.integral TriplePhaseStationaryIntegral.integral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    change Complex.exp (I*((2*Real.pi/c : ℝ) : ℂ)*((phase (s*heightScale n) (fun i => m i*DyadicPoisson.scales n i) u : ℝ) : ℂ))*f (DyadicRescale.scale n u)=_
    rw [normalized_phase hs]
    have he : (I*((2*Real.pi/c : ℝ) : ℂ))*((heightScale n*phase s (fun i => s*frequencyParameters s n m i) u : ℝ) : ℂ)=
        I*((2*Real.pi*(heightScale n/c)*phase s (fun i => s*frequencyParameters s n m i) u : ℝ) : ℂ) := by push_cast;ring
    rw [he,mul_comm]

lemma contDiff_scale (n : DyadicSeries.Scale) : ContDiff ℝ ∞ (DyadicRescale.scale n) := by
  have he : DyadicRescale.scale n=(DyadicFourierRescale.scaleMap n : Vector → Vector) :=
    (funext (DyadicFourierRescale.scaleMap_apply n)).symm
  rw [he]
  exact (DyadicFourierRescale.scaleMap n).contDiff

/-- The actual dyadic stationary estimate, with the exact normalized main and spatial volume. -/
theorem exists_stationary_bound : ∃ C : ℝ, 0<C ∧
    ∀ (s c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ), s^2=1 → 0<c →
      frequencyParameters s n m ∈ parameterBox →
      ∀ f : Vector → ℂ, ContDiff ℝ ∞ f →
        Function.support f ⊆ box (fun i => DyadicPoisson.scales n i/2) (fun i => 2*DyadicPoisson.scales n i) →
      ∀ B : ℝ, 0≤B →
        (∀ j≤6, ∀ u : Vector, ‖iteratedFDeriv ℝ j (fun v => f (DyadicRescale.scale n v)) u‖≤B) →
        ‖TriplePhaseIntegral.integral s 1 c m f-main s c n m f‖≤
          C*NormalizedMinusEstimate.volumeScale n*B*(heightScale n/c)^(-5/2 : ℝ) := by
  obtain ⟨C,hC,hCb⟩ := TriplePhaseStationaryIntegral.exists_stationary_bound
  refine ⟨C,hC,?_⟩
  intro s c n m hs hc hm f hf hsupport B hB hb
  have hX := div_pos (heightScale_pos n) hc
  have hbox : Function.support (fun u => f (DyadicRescale.scale n u)) ⊆ sourceBox :=
    TriplePhaseFourier.support_scaled n hsupport
  have he := hCb s (heightScale n/c) hs hX (frequencyParameters s n m) hm _
    (hf.comp (contDiff_scale n)) hbox B hB hb
  rw [integral_eq hs c n m f,main,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (NormalizedMinusEstimate.volumeScale_pos n)]
  exact (mul_le_mul_of_nonneg_left he (NormalizedMinusEstimate.volumeScale_pos n).le).trans_eq (by ring)

/-- A genuine stationary estimate for the literal signed cosh main, retaining only its actual six spatial jets. -/
theorem exists_cosh_main_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ),
      0<T → 0<d → 0<c → s^2=1 → frequencyParameters s n m ∈ parameterBox →
      ∀ B : ℝ, 0≤B →
        (∀ j≤6, ∀ u : Vector, ‖iteratedFDeriv ℝ j
          (fun v => TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n (DyadicRescale.scale n v)) u‖≤B) →
      ‖𝓕 (TriplePhaseFourier.oscillatoryMain s c (TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n))
        (TriplePhaseFourier.frequency c m)-main s c n m (TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n)‖≤
        C*NormalizedMinusEstimate.volumeScale n*B*(heightScale n/c)^(-5/2 : ℝ) := by
  obtain ⟨C,hC,hCb⟩ := exists_stationary_bound
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c s n m hT hd hc hs hm B hB hb
  rw [TriplePhaseFourier.fourier_eq_integral]
  exact hCb s c n m hs hc hm _ (TriplePhaseCoshAmplitude.contDiff_signedAmplitude χ hT hd hc s n)
    (TriplePhaseCoshMain.signedAmplitude_support χ T d c s n) B hB hb

end DirichletWeylBound.TriplePhaseStationaryDyadic
