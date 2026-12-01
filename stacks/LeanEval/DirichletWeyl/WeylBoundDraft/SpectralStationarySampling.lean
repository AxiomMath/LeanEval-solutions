module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationarySampling
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryFrequencyPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderRange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.SpectralStationarySampling
open RescaledFourierProfile HOctantPoisson StationaryRemainderRange
open StationaryFrequencyPartition (weight)

theorem term_eq_main {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d C s : ℝ) (n : DyadicSeries.Scale) (M : Fin 3 → ℝ) (R P : ℕ)
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (hM : ∀ i, M i≠0) (e : Signs) (v : GlobalHSeries.Index) :
    StationarySampling.term χ e C M
      (SpectralStationaryPhysical.profile χ T d C s n (HActualMellin.realSigns e) M R P) v =
      let : NeZero v.2.2.val := ⟨Nat.ne_of_gt v.2.2.property⟩
      StationaryRemainderArithmetic.factor (r := v.2.2.val) χ (octant e (HActualMellin.frequency v))*
        (DyadicFourierCutoff.window (MellinScaling.scalePoint (physicalScales q M C) (HSeriesMellin.point v)) : ℂ)*
        (weight s n (fun i => ((octant e (HActualMellin.frequency v)) i : ℝ)) : ℂ)*
        SpectralStationaryExpansion.globalMain R P χ T d ((q*v.2.2.val:ℕ):ℝ) s n (fun i => ((octant e (HActualMellin.frequency v)) i : ℝ)) := by
  let : NeZero v.2.2.val := ⟨Nat.ne_of_gt v.2.2.property⟩
  have hf : (fun i => HActualMellin.realSigns e i*HSeriesMellin.point v i.castSucc) =
      (fun i => ((octant e (HActualMellin.frequency v)) i : ℝ)) := by
    funext i
    simp only [octant,SignedPoissonMellin.signed_real,HActualMellin.realSigns]
    fin_cases i <;> rfl
  have hp : SignedPoissonMellin.phase (-1) ((q*v.2.2.val:ℕ):ℝ) e
      (SignedPoissonMellin.point (HActualMellin.frequency v)) =
      Complex.exp (-I*((2*Real.pi*
        (((octant e (HActualMellin.frequency v)) 0 : ℝ)*((octant e (HActualMellin.frequency v)) 1 : ℝ)*
          ((octant e (HActualMellin.frequency v)) 2 : ℝ))/((q*v.2.2.val:ℕ):ℝ) : ℝ) : ℂ)) := by
    unfold SignedPoissonMellin.phase
    simp only [octant,SignedPoissonMellin.signed_real,SignedPoissonMellin.point]
    push_cast
    congr 1
    ring
  rw [StationarySampling.term,SpectralStationaryIdentity.dilate_profile χ T d C s n _ M R P hT hd hC hM]
  dsimp only
  rw [HActualMellin.modulus_point,hf,hp]
  unfold StationaryFrequencyPartition.weight SpectralStationaryExpansion.globalMain
  ring

/-- The actual localized full stationary profile sampled with the literal completeSum/c coefficient. -/
def term (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (w : Index) : ℂ :=
  StationarySampling.term χ e C M
    (SpectralStationaryPhysical.profile χ T d C s k (HActualMellin.realSigns e) M R P) w

/-- The physical window, not a cardinality assumption, forces finite lattice support. -/
lemma term_zero_of_not_mem (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d s : ℝ) (k : DyadicSeries.Scale) (e : Signs) {M : Fin 3 → ℝ} {C : ℝ}
    (hT : 1≤T) (hd : 0<d) (hM : ∀ i, 0<M i) (hC : 0<C) (w : Index) (hw : w∉band q M C) :
    term R P χ T d s k e M C w=0 := by
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  have hz : cutoff q M C w=0 := by
    by_contra h
    exact hw (cutoff_mem_band hM hC w h)
  rw [term,term_eq_main χ T d C s k M R P hT hd hC (fun i => (hM i).ne') e w]
  change StationaryRemainderArithmetic.factor (r := w.2.2.val) χ (octant e (HActualMellin.frequency w))*
    (cutoff q M C w : ℂ)*_ * _=0
  rw [hz,Complex.ofReal_zero,mul_zero,zero_mul,zero_mul]

/-- Absolute convergence follows even from the genuine finite support, without analytic estimates. -/
lemma summable_norm (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d s : ℝ) (k : DyadicSeries.Scale) (e : Signs) {M : Fin 3 → ℝ} {C : ℝ}
    (hT : 1≤T) (hd : 0<d) (hM : ∀ i, 0<M i) (hC : 0<C) : Summable (fun w => ‖term R P χ T d s k e M C w‖) := by
  apply summable_of_ne_finset_zero (s := band q M C)
  intro w hw
  rw [term_zero_of_not_mem R P χ T d s k e hT hd hM hC w hw,norm_zero]

/-- The actual localized main lattice tsum is exactly its finite physical-band sum. -/
lemma tsum_eq_sum (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d s : ℝ) (k : DyadicSeries.Scale) (e : Signs) {M : Fin 3 → ℝ} {C : ℝ}
    (hT : 1≤T) (hd : 0<d) (hM : ∀ i, 0<M i) (hC : 0<C) :
    (∑' w, term R P χ T d s k e M C w)=∑ w∈band q M C, term R P χ T d s k e M C w :=
  _root_.tsum_eq_sum (term_zero_of_not_mem R P χ T d s k e hT hd hM hC)

end DirichletWeylBound.SpectralStationarySampling
