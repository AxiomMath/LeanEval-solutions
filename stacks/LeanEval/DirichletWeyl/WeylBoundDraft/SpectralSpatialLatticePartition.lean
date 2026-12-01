module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationarySampling
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralSpatialErrorSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryDyadicAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPlusPhysicalSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.SpectralSpatialLatticePartition
open HOctantPoisson StationaryRemainderRange

/-- Original completeSum/c-weighted signed Fourier term of the full finite spectral amplitude. -/
def originalTerm (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (w : Index) : ℂ :=
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  (cutoff q M C w : ℂ)*StationaryRemainderArithmetic.factor (r := w.2.2.val) χ (octant e (HActualMellin.frequency w))*
    SpectralStationaryExpansion.signedFourier R χ T d (modulus q w) s k (frequencies e w)

lemma term_partition (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d s : ℝ) (k : DyadicSeries.Scale) (e : Signs) {M : Fin 3 → ℝ} {C : ℝ} (w : Index)
    (hT : 1≤T) (hd : 0<d) (hM : ∀i,0<M i) (hC : 0<C) :
    originalTerm R χ T d s k e M C w=
      SpectralStationarySampling.term R P χ T d s k e M C w+
      SpectralSpatialErrorBlock.term true R P χ T d s k e M C w+
      SpectralSpatialErrorBlock.term false R P χ T d s k e M C w := by
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  rw [SpectralStationarySampling.term,SpectralStationarySampling.term_eq_main χ T d C s k M R P hT hd hC
    (fun i => (hM i).ne') e w]
  rw [← modulus_eq q w]
  change (cutoff q M C w : ℂ)*StationaryRemainderArithmetic.factor (r := w.2.2.val) χ (octant e (HActualMellin.frequency w))*
      SpectralStationaryExpansion.signedFourier R χ T d (modulus q w) s k (frequencies e w)=
    StationaryRemainderArithmetic.factor (r := w.2.2.val) χ (octant e (HActualMellin.frequency w))*
      (cutoff q M C w : ℂ)*(StationaryFrequencyPartition.weight s k (frequencies e w) : ℂ)*
      SpectralStationaryExpansion.globalMain R P χ T d (modulus q w) s k (frequencies e w)+_+_
  unfold SpectralSpatialErrorBlock.term
  have he := SpectralSpatialPartition.partition R P χ T d (modulus q w) s k (frequencies e w)
  linear_combination ((cutoff q M C w : ℂ)*StationaryRemainderArithmetic.factor (r := w.2.2.val) χ
    (octant e (HActualMellin.frequency w)))*he

lemma band_partition (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d s : ℝ) (k : DyadicSeries.Scale) (e : Signs) {M : Fin 3 → ℝ} {C : ℝ}
    (hT : 1≤T) (hd : 0<d) (hM : ∀i,0<M i) (hC : 0<C) :
    (∑w∈band q M C,originalTerm R χ T d s k e M C w)=
      (∑'w,SpectralStationarySampling.term R P χ T d s k e M C w)+
      (∑w∈band q M C,SpectralSpatialErrorBlock.term true R P χ T d s k e M C w)+
      ∑w∈band q M C,SpectralSpatialErrorBlock.term false R P χ T d s k e M C w := by
  rw [SpectralStationarySampling.tsum_eq_sum R P χ T d s k e hT hd hM hC,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun w _ => term_partition R P χ T d s k e w hT hd hM hC)

def original (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset NonoscillatoryDyadicAssembly.Index) : ℂ :=
  ∑v∈S,∑b : Bool,∑e : Signs,∑w∈band q (NonoscillatoryDyadicAssembly.dual v) (NonoscillatoryDyadicAssembly.modulus v),
    originalTerm R χ T d (SignedPoissonMellin.sign b) (NonoscillatoryDyadicAssembly.primal v) e
      (NonoscillatoryDyadicAssembly.dual v) (NonoscillatoryDyadicAssembly.modulus v) w

/-- This is literally the parent numerical two-order stationary block sum. -/
def main (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset NonoscillatoryDyadicAssembly.Index) : ℂ :=
  ∑v∈S,∑b : Bool,∑e : Signs,SpectralStationaryDyadicAssembly.block R P χ T d v b e

lemma original_eq (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset NonoscillatoryDyadicAssembly.Index) : original R χ T d S=ActualPlusPhysicalSum.main R χ T d S := by
  unfold original ActualPlusPhysicalSum.main
  apply Finset.sum_congr rfl
  intro v _
  simp only [Fintype.sum_bool,SignedPoissonMellin.sign,Bool.false_eq_true,ite_false,ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro w _
  unfold originalTerm ActualPlusPhysicalSum.mainTerm SpectralStationaryExpansion.signedFourier
  rw [TriplePhaseFourier.fourier_eq_integral,TriplePhaseFourier.fourier_eq_integral]
  ring

lemma summable_main_norm (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 1≤T) (hd : 0<d) (v : NonoscillatoryDyadicAssembly.Index) (b : Bool) (e : Signs) :
    Summable (fun w => ‖SpectralStationarySampling.term R P χ T d (SignedPoissonMellin.sign b)
      (NonoscillatoryDyadicAssembly.primal v) e (NonoscillatoryDyadicAssembly.dual v) (NonoscillatoryDyadicAssembly.modulus v) w‖) :=
  SpectralStationarySampling.summable_norm R P χ T d _ _ e hT hd
    (fun _ => pow_pos (by norm_num) _) (pow_pos (by norm_num) _)

/-- Exact three-part partition of the parent's full finite spectral main over every physical band. -/
theorem partition (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset NonoscillatoryDyadicAssembly.Index) (hT : 1≤T) (hd : 0<d) :
    ActualPlusPhysicalSum.main R χ T d S=main R P χ T d S+
      SpectralSpatialErrorSum.error true R P χ T d S+SpectralSpatialErrorSum.error false R P χ T d S := by
  rw [← original_eq]
  have hp (v : NonoscillatoryDyadicAssembly.Index) (b : Bool) (e : Signs) :=
    band_partition R P χ T d (SignedPoissonMellin.sign b) (NonoscillatoryDyadicAssembly.primal v) e
      (M := NonoscillatoryDyadicAssembly.dual v) (C := NonoscillatoryDyadicAssembly.modulus v) hT hd
      (fun _ => pow_pos (by norm_num) _) (pow_pos (by norm_num : (0 : ℝ)<2) (v 6))
  unfold original
  simp_rw [hp]
  simp only [Finset.sum_add_distrib]
  rfl

/-- The original normalized-plus sum retains all three distinct genuine errors. -/
theorem original_partition (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset NonoscillatoryDyadicAssembly.Index) (hT : 1≤T) (hd : 0<d) :
    ActualPlusPhysicalSum.original χ T d S=main R P χ T d S+
      SpectralSpatialErrorSum.error true R P χ T d S+SpectralSpatialErrorSum.error false R P χ T d S+
      SpectralPhysicalSum.error R χ T d S := by
  rw [ActualPlusPhysicalSum.decomposition R χ hT hd,partition R P χ T d S hT hd]

/-- Fix R first; a separate spatial order P makes both true spatial errors negligible. -/
theorem exists_approximation (R : ℕ) {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ P : ℕ, ∃ K : ℝ, 0<K ∧ 7*L+3+B≤κ*((P : ℝ)+2) ∧ ∀ (q : ℕ) [NeZero q], 2≤q →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T d : ℝ,1≤T → T≤q → 0<d →
      ∀S : Finset NonoscillatoryDyadicAssembly.Index,
      (∀v∈S,∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) →
      (∀v∈S,SpectralPhysicalSum.largeOscillation q T κ v) →
      ‖ActualPlusPhysicalSum.main R χ T d S-main R P χ T d S‖≤K*(q : ℝ)^(-B) := by
  obtain ⟨P,K,hK,hP,hb⟩ := SpectralSpatialErrorSum.exists_conductor_saving R (B := B) hL hκ
  refine ⟨P,2*K,by positivity,hP,?_⟩
  intro q _ hq χ hχ T d hT hTq hd S hscale hX
  rw [partition R P χ T d S hT hd]
  have ht := (hb q hq χ hχ T d hT hTq hd S hscale hX true).2
  have hf := (hb q hq χ hχ T d hT hTq hd S hscale hX false).2
  rw [show main R P χ T d S+SpectralSpatialErrorSum.error true R P χ T d S+
    SpectralSpatialErrorSum.error false R P χ T d S-main R P χ T d S=
    SpectralSpatialErrorSum.error true R P χ T d S+SpectralSpatialErrorSum.error false R P χ T d S by ring]
  exact (norm_add_le _ _).trans (by linarith)

end DirichletWeylBound.SpectralSpatialLatticePartition
