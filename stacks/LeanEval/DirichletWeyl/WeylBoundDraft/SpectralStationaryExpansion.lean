module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralFiniteFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.SpectralStationaryExpansion
open CoupledPoissonWeight DyadicRescale TriplePhaseStationaryDyadic
open CoshSpectralFinitePhysical (signedAmplitude)

def signedFourier (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  𝓕 (TriplePhaseFourier.oscillatoryMain s c (signedAmplitude R χ T d c s n)) (TriplePhaseFourier.frequency c m)

/-- The actual P-term spatial stationary expansion of the entire R-term spectral amplitude. -/
def main (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) (hT : 1≤T) (hd : 0<d)
    (ha : frequencyParameters s n m∈TriplePhaseStationaryAmplitude.parameterBox) : ℂ :=
  TripleStationaryDyadic.main P s c n m ha (signedAmplitude R χ T d c s n)
    (CoshSpectralFinitePhysical.contDiff_signedAmplitude R χ hT hd c s n)
    (CoshSpectralFiniteFourier.signedAmplitude_support R χ T d c s n)

/-- Exact phase-removed spatial coefficient of the full finite spectral amplitude. -/
def bare (R J : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale)
    (m : Fin 3 → ℝ) : ℂ :=
  StationaryCorrectionPhysical.prefactor J T c n*
    StationaryCorrectionOperator.raw s J (CoshSpectralFiniteUnit.unit χ R T (firstScale q n)
      (secondScale q d n) s (NormalizedMinusEstimate.argumentScale n c)) (frequencyParameters s n m)

def globalMain (R P : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*∑J∈Finset.range P,bare R J χ T d c s n m

lemma main_eq_global (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (hT : 1≤T) (hd : 0<d) (hc : 0<c) (hs : s^2=1)
    (ha : frequencyParameters s n m∈TriplePhaseStationaryAmplitude.parameterBox) :
    main R P χ T d c s n m hT hd ha=globalMain R P χ T d c s n m := by
  have hY₁ := CoshSpatialPhysical.firstScale_pos (q := q) n
  have hY₂ := CoshSpatialPhysical.secondScale_pos (q := q) hd n
  have hf := CoshSpectralFiniteUnit.contDiff_unit χ R hT hY₁ hY₂ s (NormalizedMinusEstimate.argumentScale n c)
  have hscale : (fun u => signedAmplitude R χ T d c s n (scale n u))=
      fun u => CoshSpatialPhysical.prefactor T c s n*CoshSpectralFiniteUnit.unit χ R T
        (firstScale q n) (secondScale q d n) s (NormalizedMinusEstimate.argumentScale n c) u :=
    funext (CoshSpectralFinitePhysical.signedAmplitude_scale R χ T d c s n)
  unfold main TripleStationaryDyadic.main
  erw [StationaryCorrectionOperator.main_eq_sum]
  rw [TriplePhaseStationaryPhysical.cubicFactor_eq hs c n m]
  simp_rw [hscale,StationaryCorrectionOperator.raw_const_mul hf]
  rw [Finset.mul_sum]
  unfold globalMain
  calc
    _ = Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*
        ∑J∈Finset.range P,
          (NormalizedMinusEstimate.volumeScale n : ℂ)*CoshSpatialPhysical.prefactor T c s n*
          (((((2*(heightScale n/c))^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)))*
          TripleStationaryOperator.coefficient (heightScale n/c) J*
          StationaryCorrectionOperator.raw s J (CoshSpectralFiniteUnit.unit χ R T (firstScale q n)
            (secondScale q d n) s (NormalizedMinusEstimate.argumentScale n c)) (frequencyParameters s n m) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro J _
      rw [← heightScale_sq n]
      unfold CoshSpatialPhysical.prefactor TripleStationaryOperator.coefficient NormalizedMinusEstimate.argumentScale
      erw [StationaryCorrectionScalar.factor J (heightScale_pos n) (div_pos (heightScale_pos n) hc)]
      rfl

/-- True all-order spatial error with fixed spectral order R, and no assumed amplitude jets. -/
theorem exists_remainder_bound (R P : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℝ),
      ∀ (hT : 1≤T) (hd : 0<d), 0<c → s^2=1 → T^2≤NormalizedMinusEstimate.argumentScale n c →
      ∀ (ha : frequencyParameters s n m∈TriplePhaseStationaryAmplitude.parameterBox),
      ‖signedFourier R χ T d c s n m-main R P χ T d c s n m hT hd ha‖≤
        C*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n c)^(-2-(P : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := TripleStationaryDyadic.exists_bound P
  obtain ⟨D,hD,hDb⟩ := CoshSpectralFinitePhysical.exists_signedAmplitude_bound R (2*P+4)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ χ T d c s n m hT hd hc hs hTX ha
  have hsabs : |s|≤1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hH := heightScale_pos n
  have hX := CoshSpatialPhysical.argumentScale_pos hc n
  have hf := CoshSpectralFinitePhysical.contDiff_signedAmplitude R χ hT hd c s n
  have hsupport := CoshSpectralFiniteFourier.signedAmplitude_support R χ T d c s n
  have he := hCb s c n m hs hc ha _ hf hsupport
    (D*T^2/(heightScale n*Real.sqrt (NormalizedMinusEstimate.argumentScale n c))) (by positivity)
    (hDb χ T d c s n hT hd hc hsabs hTX)
  unfold signedFourier
  rw [TriplePhaseFourier.fourier_eq_integral]
  apply he.trans_eq
  have hr := TripleStationaryDyadic.remainder_factor P hH hX T
  calc
    _ = (C*D)*((heightScale n)^2*(T^2/(heightScale n*Real.sqrt (NormalizedMinusEstimate.argumentScale n c)))*
        (NormalizedMinusEstimate.argumentScale n c)^(-3/2-(P : ℝ))) := by
      rw [heightScale_sq]
      change C*NormalizedMinusEstimate.volumeScale n*(D*T^2/(heightScale n*Real.sqrt (NormalizedMinusEstimate.argumentScale n c)))*
        (NormalizedMinusEstimate.argumentScale n c)^(-3/2-(P : ℝ))=_
      ring
    _ = _ := by rw [hr];ring

end DirichletWeylBound.SpectralStationaryExpansion
