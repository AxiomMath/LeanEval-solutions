module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusFrequencyBands
public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusRangePowers
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusFrequencyPowers
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusPhysicalSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped FourierTransform
namespace DirichletWeylBound.ActualMinusFrequencyTail
open HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)
open ActualMinusPhysicalSum (mass norm_original_le_mass)

/-- Full positive mass of the genuine minus summands on one actual dyadic band. -/
def blockMass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) : ℝ :=
  ∑e : Signs,∑w∈StationaryRemainderRange.band q (dual v) (modulus v),‖ActualMinusPhysicalSum.term χ T d v e w‖

/-- All-X Fourier tails retain the genuine reflected minus arithmetic and the fixed interior shift. -/
theorem exists_term_bound (N : ℕ) {L κ : ℝ} (_hL : 0≤L) : ∃ D : ℝ,0<D ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ∀v : Index,
      (∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) → MinusFrequencyBands.high q T κ v →
      ∀e : Signs,∀w∈StationaryRemainderRange.band q (dual v) (modulus v),
      ‖ActualMinusPhysicalSum.term χ T d v e w‖≤D*(q : ℝ)^(3*L+3-κ*((N : ℝ)+1)) := by
  obtain ⟨D,hD,hDb⟩ := AllMinusFourier.exists_normalized_minus_fourier_bound
    (δ := 1/4) (by norm_num) (by norm_num) 1 ((N : ℝ)+1) (by norm_num) (by positivity)
  refine ⟨D,hD,?_⟩
  intro q _ χ hχ T d hT hTq hd v hscale hv e w hw
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  have hq : (1 : ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 := zero_lt_one.trans_le hq
  have hH := TriplePhaseStationaryDyadic.heightScale_pos (primal v)
  have hHq := StationaryRemainderBlock.height_le hq (primal v) (by intro i;fin_cases i <;> exact hscale _)
  have hc := StationaryRemainderRange.modulus_pos q w
  have hX : 0<NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w) := div_pos hH hc
  have hamp := MinusFrequencyBands.amplitude_le hT hX (by norm_num : (0 : ℝ)≤1)
  have he := MinusRangePowers.envelope hq0 hH.le hHq (by linarith : 0≤T) hTq
  have hf := hDb q χ T d (StationaryRemainderRange.modulus q w) (primal v) hT hd hc
    (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))
  have hfreq := MinusFrequencyBands.frequency_le hT hX
  have hnorm := MinusFrequencyBands.actual_norm (by linarith : 0≤T) v hv e hw
  have hnorm' := (mul_le_mul_of_nonneg_right hfreq (Real.rpow_nonneg hq0.le κ)).trans hnorm
  have hF := AllMinusFourier.frequencyScale_pos hT hX
  have hdec := PlusFrequencyPowers.decay hq0 (show 0≤(N : ℝ)+1 by positivity)
    hF hnorm'
  rw [ActualMinusPhysicalSum.term,norm_mul,norm_mul]
  calc
    _ ≤ 1*1*‖𝓕 (NormalizedDyadicWeight.minus χ T d (StationaryRemainderRange.modulus q w) (primal v))
        (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))‖ := by
      gcongr
      · exact StationaryRemainderRange.norm_cutoff_le_one q (dual v) (modulus v) w
      · exact ActualMinusPhysicalSum.norm_arithmetic_le_one χ hχ _
    _ ≤ D*Real.sqrt (NormalizedMinusEstimate.volumeScale (primal v))*
        AllMinusFourier.amplitude (1/4) 1 T (NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w))*
        (1+‖DyadicRescale.scale (primal v)
          (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))‖/
          AllMinusFourier.frequencyScale T (NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w)))^(-((N : ℝ)+1)) := by
      simpa only [one_mul] using hf
    _ ≤ D*(q : ℝ)^(3*L+3)*(q : ℝ)^(-κ*((N : ℝ)+1)) := by
      apply mul_le_mul _ hdec (by positivity) (by positivity)
      calc
        _ ≤ D*Real.sqrt (NormalizedMinusEstimate.volumeScale (primal v))*T^3 := by gcongr
        _ ≤ _ := by
          refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he hD.le).trans_eq ?_)
          all_goals (try dsimp [TriplePhaseStationaryDyadic.heightScale]); (try ring)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hq0];congr 2;ring

/-- Full finite lattice and all eight octants, without arithmetic cancellation. -/
theorem exists_block_bound (N : ℕ) {L κ : ℝ} (hL : 0≤L) : ∃ D : ℝ,0<D ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ∀v : Index,
      (∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) → MinusFrequencyBands.high q T κ v →
      blockMass χ T d v≤D*(q : ℝ)^(7*L+3-κ*((N : ℝ)+1)) := by
  obtain ⟨D,hD,hDb⟩ := exists_term_bound N (κ := κ) hL
  refine ⟨128*D,by positivity,?_⟩
  intro q _ χ hχ T d hT hTq hd v hscale hv
  have hq0 : (0 : ℝ)<q := by exact_mod_cast NeZero.pos q
  have hs (e : Signs) :
      (∑w∈StationaryRemainderRange.band q (dual v) (modulus v),‖ActualMinusPhysicalSum.term χ T d v e w‖)≤
        16*D*(q : ℝ)^(7*L+3-κ*((N : ℝ)+1)) := by
    calc
      _ ≤ ∑_w∈StationaryRemainderRange.band q (dual v) (modulus v),D*(q : ℝ)^(3*L+3-κ*((N : ℝ)+1)) :=
        Finset.sum_le_sum (fun w hw => hDb χ hχ T d hT hTq hd v hscale hv e w hw)
      _ = ((StationaryRemainderRange.band q (dual v) (modulus v)).card : ℝ)*(D*(q : ℝ)^(3*L+3-κ*((N : ℝ)+1))) := by simp
      _ ≤ (16*(q : ℝ)^(4*L))*(D*(q : ℝ)^(3*L+3-κ*((N : ℝ)+1))) := by
        gcongr
        exact OffstationaryPhysicalBlock.card_band_power (fun _ => pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
          (fun i => hscale ⟨i.val+3,by omega⟩) (hscale 6)
      _ = _ := by
        calc
          _ = 16*D*((q : ℝ)^(4*L)*(q : ℝ)^(3*L+3-κ*((N : ℝ)+1))) := by ring
          _ = _ := by rw [← Real.rpow_add hq0];congr 2;ring
  unfold blockMass
  apply (Finset.sum_le_sum (fun e _ => hs e)).trans_eq
  simp [Signs]
  ring

/-- Arbitrary conductor saving with a fixed decay order chosen before all physical parameters. -/
theorem exists_conductor_saving {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ N : ℕ,∃K : ℝ,0<K ∧ 7*L+4+B≤κ*((N : ℝ)+1) ∧
      ∀ (q : ℕ) [NeZero q],2≤q → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ∀S : Finset Index,
      (∀v∈S,∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) → (∀v∈S,MinusFrequencyBands.high q T κ v) →
      mass χ T d S≤K*(q : ℝ)^(-B) ∧ ‖ActualMinusPhysicalSum.original χ T d S‖≤K*(q : ℝ)^(-B) := by
  obtain ⟨N,hN⟩ := MinusRangePowers.exists_order (L := L) (B := B) hκ
  obtain ⟨K,hK,hKb⟩ := exists_block_bound N (κ := κ) hL
  obtain ⟨D,hD,hDb⟩ := DyadicScaleCount.exists_card_bound 7 hL (by norm_num : (0 : ℝ)<1)
  refine ⟨N,D*K,mul_pos hD hK,hN,?_⟩
  intro q _ _hq χ hχ T d hT hTq hd S hscale hv
  have hq : (1 : ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hm : mass χ T d S≤D*K*(q : ℝ)^(-B) := by
    unfold mass
    calc
      _ ≤ ∑_v∈S,K*(q : ℝ)^(7*L+3-κ*((N : ℝ)+1)) :=
        Finset.sum_le_sum (fun v hv' => hKb χ hχ T d hT hTq hd v (hscale v hv') (hv v hv'))
      _ = (S.card : ℝ)*(K*(q : ℝ)^(7*L+3-κ*((N : ℝ)+1))) := by simp
      _ ≤ (D*(q : ℝ))*(K*(q : ℝ)^(7*L+3-κ*((N : ℝ)+1))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using hDb (q : ℝ) hq S hscale
      _ = D*K*((q : ℝ)*(q : ℝ)^(7*L+3-κ*((N : ℝ)+1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (MinusRangePowers.saving hq hN) (mul_nonneg hD.le hK.le)
  exact ⟨hm,(norm_original_le_mass χ T d S).trans hm⟩

end DirichletWeylBound.ActualMinusFrequencyTail
