module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryFrequencyCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualCoshOffstationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.StationaryFrequencyPartition
open ActualCoshOffstationary TriplePhaseStationaryDyadic

/-- The cutoff is evaluated at the actual signed frequency, never at its dyadic center. -/
def weight (s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℝ :=
  StationaryFrequencyCutoff.theta (frequencyParameters s n m)

/-- The globally smooth formula for the full finite expansion, including every coefficient. -/
def main (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*
    ∑ J ∈ Finset.range R, StationaryCorrectionPhysical.bare χ T d c s n m J

def remainder (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  signedFourier χ T d c s n m-main R χ T d c s n m

/-- Exact three-part decomposition, including every transition-frequency contribution. -/
lemma partition (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    signedFourier χ T d c s n m=
      (weight s n m : ℂ)*main R χ T d c s n m+
      (weight s n m : ℂ)*remainder R χ T d c s n m+
      (1-(weight s n m : ℂ))*signedFourier χ T d c s n m := by
  unfold remainder
  ring

lemma stationary_of_weight_ne_zero {s : ℝ} {n : DyadicSeries.Scale} {m : Fin 3 → ℝ}
    (h : weight s n m≠0) : frequencyParameters s n m∈TriplePhaseStationaryAmplitude.parameterBox :=
  StationaryFrequencyCutoff.support_theta h

/-- On the cutoff support the global formula is exactly the established finite spatial expansion. -/
lemma main_eq_coshMain (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (hT : 1≤T) (hd : 0<d) (hc : 0<c) (hs : s^2=1) (hθ : weight s n m≠0) :
    main R χ T d c s n m=
      TripleStationaryDyadic.coshMain R χ T d c s n m hT hd hc (stationary_of_weight_ne_zero hθ) :=
  (StationaryCorrectionPhysical.coshMain_eq_sum R χ T d c s n m hT hd hc hs _).symm

lemma remainder_eq_actual (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (hT : 1≤T) (hd : 0<d) (hc : 0<c) (hs : s^2=1) (hθ : weight s n m≠0) :
    remainder R χ T d c s n m=signedFourier χ T d c s n m-
      TripleStationaryDyadic.coshMain R χ T d c s n m hT hd hc (stationary_of_weight_ne_zero hθ) := by
  rw [remainder,main_eq_coshMain R χ T d c s n m hT hd hc hs hθ]

/-- Every nonzero complement belongs to the verified strong-four offstationary range. -/
lemma offstationary_of_weight_ne_one {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale)
    (m : Fin 3 → ℝ) (hθ : weight s n m≠1) : Offstationary s n m := by
  rcases stationary_or_offstationary hs n m with h | h
  · exact False.elim (hθ (StationaryFrequencyCutoff.theta_one h))
  · exact h

lemma norm_weight_le_one (s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ‖(weight s n m : ℂ)‖≤1 := by
  unfold weight
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (StationaryFrequencyCutoff.theta_nonneg _)]
  exact StationaryFrequencyCutoff.theta_le_one _

lemma norm_complement_le_one (s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ‖1-(weight s n m : ℂ)‖≤1 := by
  unfold weight
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (StationaryFrequencyCutoff.complement_nonneg _)]
  exact StationaryFrequencyCutoff.complement_le_one _

/-- The smooth complementary part has genuine arbitrary-order Fourier decay at every actual frequency. -/
theorem exists_complement_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℝ), 1≤T → 0<d → 0<c → s^2=1 →
      ‖(1-(weight s n m : ℂ))*signedFourier χ T d c s n m‖≤
        C*heightScale n*T^2/Real.sqrt (NormalizedMinusEstimate.argumentScale n c)*(c/frequencyScale n m)^N := by
  obtain ⟨C,hC,hb⟩ := ActualCoshOffstationary.exists_bound N
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c s n m hT hd hc hs
  by_cases hθ : weight s n m=1
  · rw [hθ,Complex.ofReal_one,sub_self,zero_mul,norm_zero]
    have hH := heightScale_pos n
    have hscale : 0<frequencyScale n m := by
      unfold frequencyScale OffstationaryIntegral.frequencyScale
      positivity
    positivity
  · rw [norm_mul]
    calc
      _ ≤ 1*‖signedFourier χ T d c s n m‖ := mul_le_mul_of_nonneg_right (norm_complement_le_one s n m) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hb χ T d c s n m hT hd hc hs (offstationary_of_weight_ne_one hs n m hθ)

end DirichletWeylBound.StationaryFrequencyPartition
