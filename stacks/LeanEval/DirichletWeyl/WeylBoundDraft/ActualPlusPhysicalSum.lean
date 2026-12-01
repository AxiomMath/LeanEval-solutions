module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralFiniteFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralPhysicalSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.LargePhaseBands

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPlusPhysicalSum
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)
open scoped FourierTransform

/-- Original normalized plus transform, with the complete arithmetic factor and physical window. -/
def originalTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : Index) (e : Signs) (w : GlobalHSeries.Index) : ℂ :=
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  (StationaryRemainderRange.cutoff q (dual v) (modulus v) w : ℂ)*
    StationaryRemainderArithmetic.factor (r := w.2.2.val) χ (octant e (HActualMellin.frequency w))*
    𝓕 (NormalizedDyadicWeight.plus χ T d (StationaryRemainderRange.modulus q w) (primal v))
      (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))

/-- Every finite spectral coefficient, with both signed spatial oscillations. -/
def mainTerm (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : Index) (e : Signs) (w : GlobalHSeries.Index) : ℂ :=
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  (StationaryRemainderRange.cutoff q (dual v) (modulus v) w : ℂ)*
    StationaryRemainderArithmetic.factor (r := w.2.2.val) χ (octant e (HActualMellin.frequency w))*
    (TriplePhaseIntegral.integral 1 1 (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w)
      (CoshSpectralFinitePhysical.signedAmplitude R χ T d (StationaryRemainderRange.modulus q w) 1 (primal v))+
     TriplePhaseIntegral.integral (-1) 1 (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w)
      (CoshSpectralFinitePhysical.signedAmplitude R χ T d (StationaryRemainderRange.modulus q w) (-1) (primal v)))

def original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) : ℂ :=
  ∑ v∈S, ∑ e : Signs, ∑ w∈StationaryRemainderRange.band q (dual v) (modulus v), originalTerm χ T d v e w

def main (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) : ℂ :=
  ∑ v∈S, ∑ e : Signs, ∑ w∈StationaryRemainderRange.band q (dual v) (modulus v), mainTerm R χ T d v e w

theorem term_decomposition (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 1≤T) (hd : 0<d) (v : Index) (e : Signs) (w : GlobalHSeries.Index) :
    originalTerm χ T d v e w=mainTerm R χ T d v e w+SpectralPhysicalSum.term R χ T d v e w := by
  unfold originalTerm mainTerm SpectralPhysicalSum.term
  rw [CoshSpectralFiniteFourier.fourier_decomposition R χ hT hd (StationaryRemainderRange.modulus_pos q w)]
  ring

/-- Exact finite physical decomposition; spectral and spatial expansion orders remain distinct. -/
theorem decomposition (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 1≤T) (hd : 0<d) (S : Finset Index) :
    original χ T d S=main R χ T d S+SpectralPhysicalSum.error R χ T d S := by
  simp only [original,main,SpectralPhysicalSum.error,term_decomposition R χ hT hd,Finset.sum_add_distrib]

/-- The full spectral expansion approximates the original physical sum with any prescribed
conductor saving on center-large bands, without a finite-field cancellation premise. -/
theorem exists_approximation {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ R : ℕ, ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q], 2≤q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1≤T → T≤q → 0<d →
      ∀ S : Finset Index, (∀ v∈S, ∀ i, (2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀ v∈S, 2*T^2*(q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v)) →
      ‖original χ T d S-main R χ T d S‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨R,K,hK,hb⟩ := SpectralPhysicalSum.exists_conductor_saving (B := B) hL hκ
  refine ⟨R,K,hK,?_⟩
  intro q _ hq χ hχ T d hT hTq hd S hscale hX
  rw [decomposition R χ hT hd,add_sub_cancel_left]
  exact (hb q hq χ hχ T d hT hTq hd S hscale
    (fun v hv => LargePhaseBands.spectral_of_center v (hX v hv))).2

end DirichletWeylBound.ActualPlusPhysicalSum
