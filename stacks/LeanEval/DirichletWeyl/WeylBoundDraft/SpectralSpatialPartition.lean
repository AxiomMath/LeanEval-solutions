module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralSpatialOffstationary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.SpectralSpatialPartition
open SpectralStationaryExpansion TriplePhaseStationaryDyadic

/-- Genuine theta-localized spatial stationary error of the full finite spectral amplitude. -/
def localError (R P : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  (StationaryFrequencyPartition.weight s n m : ℂ)*
    (signedFourier R χ T d c s n m-globalMain R P χ T d c s n m)

/-- The entire true complementary Fourier term, retaining all transition frequencies. -/
def offError (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  (1-(StationaryFrequencyPartition.weight s n m : ℂ))*signedFourier R χ T d c s n m

/-- A shared exact error family; the false branch has no dependence on spatial truncation order. -/
def kernel (inside : Bool) (R P : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  if inside then localError R P χ T d c s n m else offError R χ T d c s n m

lemma partition (R P : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    signedFourier R χ T d c s n m=
      (StationaryFrequencyPartition.weight s n m : ℂ)*globalMain R P χ T d c s n m+
      kernel true R P χ T d c s n m+kernel false R P χ T d c s n m := by
  simp only [kernel,Bool.false_eq_true,ite_false,ite_true]
  unfold localError offError
  ring

/-- Actual localized remainder, with all amplitude jets proved internally. -/
lemma exists_local_bound (R P : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℝ), 1≤T → 0<d → 0<c → s^2=1 →
      T^2≤NormalizedMinusEstimate.argumentScale n c →
      ‖localError R P χ T d c s n m‖≤C*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n c)^(-2-(P : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_remainder_bound R P
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c s n m hT hd hc hs hX
  have hH := heightScale_pos n
  have hX0 := CoshSpatialPhysical.argumentScale_pos hc n
  by_cases hθ : StationaryFrequencyPartition.weight s n m=0
  · simp only [localError,hθ,Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  have ha := StationaryFrequencyPartition.stationary_of_weight_ne_zero hθ
  rw [localError,← main_eq_global R P χ T d c s n m hT hd hc hs ha,norm_mul]
  exact (mul_le_mul_of_nonneg_right (StationaryFrequencyPartition.norm_weight_le_one s n m) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hb χ T d c s n m hT hd hc hs hX ha)

/-- Both distinct true errors have the same arbitrary-order scalar envelope. -/
theorem exists_kernel_bound (R P : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℝ), 1≤T → 0<d → 0<c → s^2=1 →
      T^2≤NormalizedMinusEstimate.argumentScale n c → ∀ inside : Bool,
      ‖kernel inside R P χ T d c s n m‖≤C*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n c)^(-2-(P : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_local_bound R P
  obtain ⟨D,hD,hd⟩ := SpectralSpatialOffstationary.exists_complement_bound R P
  refine ⟨C+D,by positivity,?_⟩
  intro q _ χ T d c s n m hT hd0 hc hs hX inside
  have hH := heightScale_pos n
  have hX0 := CoshSpatialPhysical.argumentScale_pos hc n
  cases inside
  · exact (hd χ T d c s n m hT hd0 hc hs hX).trans (by gcongr;linarith)
  · exact (hb χ T d c s n m hT hd0 hc hs hX).trans (by gcongr;linarith)

end DirichletWeylBound.SpectralSpatialPartition
