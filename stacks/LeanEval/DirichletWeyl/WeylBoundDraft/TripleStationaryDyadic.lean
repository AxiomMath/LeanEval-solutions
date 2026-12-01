module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryAllOrders
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.TripleStationaryDyadic
open ProductMellin TriplePhaseGeometry TriplePhaseStationaryAmplitude TriplePhaseStationaryDyadic
open NormalizedMinusEstimate

/-- The spatial volume converts the true 1/(2i*pi) amplitude normalization to sqrt(V)/(2i). -/
lemma volume_prefactor (T c s : ℝ) (n : DyadicSeries.Scale) :
    (volumeScale n : ℂ)*CoshSpatialPhysical.prefactor T c s n=
      ((heightScale n : ℂ)/(2*I))*((T^2/(Real.pi*Real.sqrt (argumentScale n c)) : ℝ) : ℂ)*
      Complex.exp (I*((s*Real.pi/4 : ℝ) : ℂ)) := by
  unfold CoshSpatialPhysical.prefactor
  rw [← heightScale_sq n]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (heightScale_pos n).ne']

def main (N : ℕ) (s c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (ha : frequencyParameters s n m∈parameterBox) (f : Vector → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ box (fun i => DyadicPoisson.scales n i/2) (fun i => 2*DyadicPoisson.scales n i)) : ℂ :=
  (volumeScale n : ℂ)*TripleStationaryAllOrders.main N s (heightScale n/c) (frequencyParameters s n m) ha
    (fun u => f (DyadicRescale.scale n u)) (hf.comp (contDiff_scale n)) (TriplePhaseFourier.support_scaled n hs)

/-- All-order expansion for the actual anisotropic triple spatial integral. -/
theorem exists_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (s c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ), s^2=1 → 0<c →
      ∀ (ha : frequencyParameters s n m∈parameterBox) (f : Vector → ℂ) (hf : ContDiff ℝ ∞ f)
      (hsupport : Function.support f ⊆ box (fun i => DyadicPoisson.scales n i/2) (fun i => 2*DyadicPoisson.scales n i))
      (B : ℝ), 0≤B →
      (∀ j≤2*N+4, ∀ u : Vector, ‖iteratedFDeriv ℝ j (fun v => f (DyadicRescale.scale n v)) u‖≤B) →
      ‖TriplePhaseIntegral.integral s 1 c m f-main N s c n m ha f hf hsupport‖≤
        C*volumeScale n*B*(heightScale n/c)^(-3/2-(N : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := TripleStationaryAllOrders.exists_bound N
  refine ⟨C,hC,?_⟩
  intro s c n m hs hc ha f hf hsupport B hB hb
  have he := hCb s (heightScale n/c) hs (div_pos (heightScale_pos n) hc) _ ha _
    (hf.comp (contDiff_scale n)) (TriplePhaseFourier.support_scaled n hsupport) B hB hb
  rw [TriplePhaseStationaryDyadic.integral_eq hs c n m f,main,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (volumeScale_pos n)]
  exact (mul_le_mul_of_nonneg_left he (volumeScale_pos n).le).trans_eq (by ring)

/-- The literal actual signed cosh expansion, including every differential coefficient. -/
def coshMain (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) (hT : 1≤T) (hd : 0<d) (hc : 0<c)
    (ha : frequencyParameters s n m∈parameterBox) : ℂ :=
  main N s c n m ha (TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n)
    (TriplePhaseCoshAmplitude.contDiff_signedAmplitude χ (zero_lt_one.trans_le hT) hd hc s n)
    (TriplePhaseCoshMain.signedAmplitude_support χ T d c s n)

lemma remainder_factor (N : ℕ) {H X : ℝ} (hH : 0<H) (hX : 0<X) (T : ℝ) :
    H^2*(T^2/(H*Real.sqrt X))*X^(-3/2-(N : ℝ))=H*T^2*X^(-2-(N : ℝ)) := by
  have he : Real.sqrt X*X^(-2-(N : ℝ))=X^(-3/2-(N : ℝ)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hX]
    congr 1
    ring
  rw [← he]
  field_simp [hH.ne',(Real.sqrt_pos.mpr hX).ne']

/-- Unconditional arbitrary-order actual signed-cosh Fourier expansion; no amplitude-jet or inert-family premise. -/
theorem exists_cosh_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ),
      ∀ (hT : 1≤T) (hd : 0<d) (hc : 0<c), s^2=1 → ∀ (ha : frequencyParameters s n m∈parameterBox),
      ‖𝓕 (TriplePhaseFourier.oscillatoryMain s c (TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n))
        (TriplePhaseFourier.frequency c m)-coshMain N χ T d c s n m hT hd hc ha‖≤
        C*heightScale n*T^2*(argumentScale n c)^(-2-(N : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := exists_bound N
  obtain ⟨D,hD,hDb⟩ := CoshSpatialPhysical.exists_signedAmplitude_bound (2*N+4)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ χ T d c s n m hT hd hc hs ha
  have hH := heightScale_pos n
  have hX := CoshSpatialPhysical.argumentScale_pos hc n
  have hf := TriplePhaseCoshAmplitude.contDiff_signedAmplitude χ (zero_lt_one.trans_le hT) hd hc s n
  have hsupport := TriplePhaseCoshMain.signedAmplitude_support χ T d c s n
  have he := hCb s c n m hs hc ha _ hf hsupport
    (D*T^2/(heightScale n*Real.sqrt (argumentScale n c))) (by positivity)
    (hDb χ T d c s n hT hd hc)
  rw [TriplePhaseFourier.fourier_eq_integral]
  apply he.trans_eq
  have hr := remainder_factor N hH hX T
  calc
    _ = (C*D)*((heightScale n)^2*(T^2/(heightScale n*Real.sqrt (argumentScale n c)))*(argumentScale n c)^(-3/2-(N : ℝ))) := by
      rw [heightScale_sq]
      change C*volumeScale n*(D*T^2/(heightScale n*Real.sqrt (argumentScale n c)))*(argumentScale n c)^(-3/2-(N : ℝ))=_
      ring
    _ = _ := by rw [hr];ring

lemma coshMain_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) (hT : 1≤T) (hd : 0<d) (hc : 0<c) (hs : s^2=1)
    (ha : frequencyParameters s n m∈parameterBox) :
    coshMain 1 χ T d c s n m hT hd hc ha=CoshSpatialConsumer.leading χ T d c n m := by
  unfold coshMain main
  erw [TripleStationaryAllOrders.main_one]
  exact CoshSpatialConsumer.leading_eq χ T d hs hc n m ha

end DirichletWeylBound.TripleStationaryDyadic
