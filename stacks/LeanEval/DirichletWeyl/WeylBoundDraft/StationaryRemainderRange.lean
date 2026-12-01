module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryDyadic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
namespace DirichletWeylBound.StationaryRemainderRange
open HOctantPoisson RescaledFourierProfile TriplePhaseStationaryDyadic

abbrev Index := GlobalHSeries.Index

def modulus (q : ℕ) (w : Index) : ℝ := (q : ℝ)*(w.2.2 : ℝ)
def frequencies (e : Signs) (w : Index) : Fin 3 → ℝ := fun i => ((octant e (HActualMellin.frequency w)) i : ℝ)

lemma modulus_pos (q : ℕ) [NeZero q] (w : Index) : 0<modulus q w := by
  unfold modulus
  exact mul_pos (by exact_mod_cast NeZero.pos q) (by exact_mod_cast w.2.2.property)

lemma modulus_eq (q : ℕ) (w : Index) : modulus q w=((q*w.2.2.val : ℕ) : ℝ) := by
  simp [modulus]

lemma frequencies_ne_zero (e : Signs) (w : Index) (i : Fin 3) : frequencies e w i≠0 := by
  change ((signed (e i) (HActualMellin.frequency w i) : ℤ) : ℝ)≠0
  exact_mod_cast (signed_ne_zero (e i) (HActualMellin.frequency w i))

/-- The original smooth physical window in positive frequency and complementary-modulus coordinates. -/
def cutoff (q : ℕ) (M : Fin 3 → ℝ) (C : ℝ) (w : Index) : ℝ :=
  ActualScaledPhaseBound.cutoff (physicalScales q M C) DyadicFourierCutoff.window (HSeriesMellin.point w)

lemma norm_cutoff_le_one (q : ℕ) (M : Fin 3 → ℝ) (C : ℝ) (w : Index) : ‖(cutoff q M C w : ℂ)‖≤1 := by
  unfold cutoff ActualScaledPhaseBound.cutoff DyadicFourierCutoff.window
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun i _ => DyadicPartition.window_nonneg _))]
  exact Finset.prod_le_one₀ (fun i _ => DyadicPartition.window_nonneg _) (fun i _ => DyadicPartition.window_le_one _)

/-- The actual finite frequency/modulus band, including all four lower window bounds. -/
def band (q : ℕ) (M : Fin 3 → ℝ) (C : ℝ) : Finset Index := by
  classical
  exact (StationaryRemainderCount.box (fun i => 2*physicalScales q M C i)).filter
    (fun w => ∀ i, physicalScales q M C i/2≤HSeriesMellin.point w i)

lemma cutoff_mem_band {q : ℕ} [NeZero q] {M : Fin 3 → ℝ} {C : ℝ}
    (hM : ∀ i, 0<M i) (hC : 0<C) (w : Index) (hw : cutoff q M C w≠0) : w∈band q M C := by
  classical
  have hL := physicalScales_pos (q := q) hM hC
  have h := ActualScaledPhaseBound.support_cutoff (physicalScales q M C) hL DyadicFourierCutoff.support_window hw
  rw [band,Finset.mem_filter]
  constructor
  · apply (StationaryRemainderCount.mem_box (fun i => mul_nonneg (by norm_num) (hL i).le) w).mpr
    exact ⟨by simpa [HSeriesMellin.point,mul_comm] using (h 0).2,by simpa [HSeriesMellin.point,mul_comm] using (h 1).2,
      by simpa [HSeriesMellin.point,mul_comm] using (h 2).2,by simpa [HSeriesMellin.point,mul_comm] using (h 3).2⟩
  · intro i
    simpa only [div_eq_mul_inv,one_mul] using (h i).1

lemma band_modulus {q : ℕ} [NeZero q] {M : Fin 3 → ℝ} {C : ℝ}
    (hM : ∀ i, 0<M i) (hC : 0<C) {w : Index} (hw : w∈band q M C) :
    C/2≤modulus q w ∧ modulus q w≤2*C := by
  classical
  have hq : (0 : ℝ)<q := by exact_mod_cast NeZero.pos q
  have hL := physicalScales_pos (q := q) hM hC
  obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hw
  have hu := (StationaryRemainderCount.mem_box (fun i => mul_nonneg (by norm_num) (hL i).le) w).mp hb
  have hlo := hl 3
  change C/(q : ℝ)/2≤(w.2.2 : ℝ) at hlo
  have hup : (w.2.2 : ℝ)≤2*(C/q) := hu.2.2.2
  constructor
  · have ht := mul_le_mul_of_nonneg_left hlo hq.le
    change C/2≤(q : ℝ)*(w.2.2 : ℝ)
    calc
      _ = (q : ℝ)*(C/(q : ℝ)/2) := by field_simp
      _ ≤ _ := ht
  · have ht := mul_le_mul_of_nonneg_left hup hq.le
    change (q : ℝ)*(w.2.2 : ℝ)≤2*C
    calc
      _ ≤ (q : ℝ)*(2*(C/q)) := ht
      _ = _ := by field_simp

/-- The genuine nonzero stationary lattice subset of the actual physical band. -/
def stationary (q : ℕ) (k : DyadicSeries.Scale) (s : ℝ) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) : Finset Index := by
  classical
  exact (band q M C).filter (fun w => frequencyParameters s k (frequencies e w)∈TriplePhaseStationaryAmplitude.parameterBox)

lemma mem_stationary {q : ℕ} {k : DyadicSeries.Scale} {s : ℝ} {e : Signs} {M : Fin 3 → ℝ} {C : ℝ} {w : Index} :
    w∈stationary q k s e M C ↔ w∈band q M C ∧ frequencyParameters s k (frequencies e w)∈TriplePhaseStationaryAmplitude.parameterBox := by
  classical
  exact Finset.mem_filter

/-- Explicit stationary lattice cardinality, including the complementary-modulus factor C/q. -/
lemma card_stationary {q : ℕ} [NeZero q] {M : Fin 3 → ℝ} {C : ℝ}
    (hM : ∀ i, 0<M i) (hC : 0<C) (k : DyadicSeries.Scale) (s : ℝ) (e : Signs) :
    ((stationary q k s e M C).card : ℝ)≤16*M 0*M 1*M 2*C/q := by
  classical
  have hL := physicalScales_pos (q := q) hM hC
  have hcard : (stationary q k s e M C).card≤(StationaryRemainderCount.box (fun i => 2*physicalScales q M C i)).card :=
    Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  apply (Nat.cast_le.mpr hcard).trans
  apply (StationaryRemainderCount.card_box (fun i => mul_nonneg (by norm_num) (hL i).le)).trans_eq
  simp only [physicalScales]
  change (2*M 0)*(2*M 1)*(2*M 2)*(2*(C/q))=_
  ring

end DirichletWeylBound.StationaryRemainderRange
