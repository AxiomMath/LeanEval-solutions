module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.ActualCoshOffstationary
open TriplePhaseGeometry TriplePhaseCoshAmplitude TriplePhaseStationaryDyadic NormalizedMinusEstimate

/-- All physical anisotropic frequencies, with no stationary-support cutoff. -/
def frequencies (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => m i*DyadicPoisson.scales n i

def frequencyScale (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℝ :=
  OffstationaryIntegral.frequencyScale (heightScale n) (frequencies n m)

def Offstationary (s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : Prop :=
  OffstationaryIntegral.Offstationary s (heightScale n) (frequencies n m)

/-- The exact signed term used by both the spatial stationary consumer and the cosh decomposition. -/
def signedFourier {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  𝓕 (TriplePhaseFourier.oscillatoryMain s c (signedAmplitude χ T d c s n))
    (TriplePhaseFourier.frequency c m)

lemma offstationary_iff (s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    Offstationary s n m ↔ ∃ i, s*m i≤0 ∨
      |m i| *DyadicPoisson.scales n i≤heightScale n/4 ∨
      4*heightScale n≤|m i| *DyadicPoisson.scales n i := by
  unfold Offstationary OffstationaryIntegral.Offstationary OffstationarySlice.Offstationary frequencies
  have hm (i : Fin 3) : s*m i*DyadicPoisson.scales n i≤0 ↔ s*m i≤0 := by
    have hi := DyadicPoisson.scales_pos n i
    constructor <;> intro h <;> nlinarith
  simp only [abs_mul,abs_of_pos (DyadicPoisson.scales_pos n _),← mul_assoc,
    hm]

/-- Actual signed-cosh Fourier decay at every offstationary physical frequency.
The amplitude constant is proved from its genuine spectral integral, not assumed. -/
theorem exists_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℝ),
      1≤T → 0<d → 0<c → s^2=1 → Offstationary s n m →
      ‖signedFourier χ T d c s n m‖ ≤
        C*heightScale n*T^2/Real.sqrt (argumentScale n c)*(c/frequencyScale n m)^N := by
  obtain ⟨C,hC,hCb⟩ := OffstationaryIntegral.exists_bound N
  obtain ⟨D,hD,hDb⟩ := CoshSpatialPhysical.exists_signedAmplitude_bound N
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ χ T d c s n m hT hd hc hs hoff
  have hT0 : 0<T := by linarith
  have hH := heightScale_pos n
  have hV := volumeScale_pos n
  have hX := CoshSpatialPhysical.argumentScale_pos hc n
  have ha := contDiff_signedAmplitude χ hT0 hd hc s n
  have hscale : ContDiff ℝ ∞ (DyadicRescale.scale n) := by
    have he : DyadicRescale.scale n=(DyadicFourierRescale.scaleMap n : Vector → Vector) :=
      (funext (DyadicFourierRescale.scaleMap_apply n)).symm
    rw [he]
    exact (DyadicFourierRescale.scaleMap n).contDiff
  have he := hCb s (heightScale n) c (frequencies n m) hs hH hc.ne' hoff
    (fun u => signedAmplitude χ T d c s n (DyadicRescale.scale n u)) (ha.comp hscale)
    (TriplePhaseFourier.support_scaled n (TriplePhaseCoshMain.signedAmplitude_support χ T d c s n))
    (D*T^2/(heightScale n*Real.sqrt (argumentScale n c))) (by positivity)
    (hDb χ T d c s n hT hd hc)
  unfold signedFourier
  rw [TriplePhaseFourier.fourier_eq_integral,TriplePhaseFourier.integral_scale s c m n,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV]
  change volumeScale n*‖TriplePhaseIntegral.integral s (heightScale n) c (frequencies n m)
    (fun u => signedAmplitude χ T d c s n (DyadicRescale.scale n u))‖≤_
  apply (mul_le_mul_of_nonneg_left he hV.le).trans_eq
  rw [← heightScale_sq,abs_of_pos hc]
  unfold frequencyScale
  field_simp

/-- The complementary-frequency estimate concerns the literal two signed main terms.
The distinct spectral expansion remainder is preserved without alteration. -/
lemma actual_plus_decomposition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 0<T) (hd : 0<d) (hc : 0<c)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    𝓕 (NormalizedDyadicWeight.plus χ T d c n) (TriplePhaseFourier.frequency c m) =
      signedFourier χ T d c 1 n m+signedFourier χ T d c (-1) n m+
      𝓕 (TriplePhaseCoshMain.remainder χ T d c n) (TriplePhaseFourier.frequency c m) := by
  simp only [signedFourier,TriplePhaseFourier.fourier_eq_integral]
  exact TriplePhaseCoshMain.fourier_decomposition χ hT hd hc n m

/-- The originally requested enlarged-box complement is included in the stronger center complement. -/
lemma offstationary_of_outside_eight {s : ℝ} {n : DyadicSeries.Scale} {m : Fin 3 → ℝ}
    (h : ∃ i, s*m i≤0 ∨ |m i| *DyadicPoisson.scales n i<heightScale n/8 ∨
      8*heightScale n< |m i| *DyadicPoisson.scales n i) : Offstationary s n m := by
  rw [offstationary_iff]
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  have hH := heightScale_pos n
  rcases hi with hi | hi | hi
  · exact Or.inl hi
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- Exact disjunction with the center box used by the finite stationary corrections. -/
lemma stationary_or_offstationary {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale)
    (m : Fin 3 → ℝ) :
    frequencyParameters s n m ∈ Icc (fun _ => 1/4) (fun _ => 4) ∨ Offstationary s n m := by
  by_cases hoff : Offstationary s n m
  · exact Or.inr hoff
  · left
    rw [offstationary_iff] at hoff
    push Not at hoff
    have hH := heightScale_pos n
    have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
    have habs (i : Fin 3) : s*m i=|m i| := by
      have h := (hoff i).1
      calc
        s*m i = |s*m i| := (abs_of_pos h).symm
        _ = |m i| := by rw [abs_mul,hsabs,one_mul]
    constructor <;> intro i
    · unfold frequencyParameters
      rw [habs]
      exact (le_div_iff₀ hH).mpr (by linarith [(hoff i).2.1])
    · unfold frequencyParameters
      rw [habs]
      exact (div_le_iff₀ hH).mpr (by linarith [(hoff i).2.2])

end DirichletWeylBound.ActualCoshOffstationary
