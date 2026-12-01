module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusFrequencyBands
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusFrequencyPowers
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledPlusFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPlusPhysicalSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped FourierTransform
namespace DirichletWeylBound.ActualPlusFrequencyTail
open HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- Full positive mass of the literal original normalized-plus arithmetic sum. -/
def blockMass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) : ℝ :=
  ∑e : Signs,∑w∈StationaryRemainderRange.band q (dual v) (modulus v),‖ActualPlusPhysicalSum.originalTerm χ T d v e w‖

def mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) : ℝ :=
  ∑v∈S,blockMass χ T d v

lemma norm_original_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) :
    ‖ActualPlusPhysicalSum.original χ T d S‖≤mass χ T d S :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))))

/-- Actual Fourier decay at fixed legitimate interior shift delta=1/4, including completeSum/c. -/
theorem exists_term_bound (N : ℕ) {L κ : ℝ} (hL : 0≤L) : ∃ D : ℝ, 0<D ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ∀v : Index,
      (∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) → PlusFrequencyBands.high q T κ v →
      ∀e : Signs,∀w∈StationaryRemainderRange.band q (dual v) (modulus v),
      ‖ActualPlusPhysicalSum.originalTerm χ T d v e w‖≤D*(q : ℝ)^(6*L+2-κ*((N : ℝ)+1)) := by
  obtain ⟨D,hD,hDb⟩ := RescaledPlusFourier.exists_normalized_plus_fourier_bound
    (δ := 1/4) (by norm_num) (by norm_num) ((N : ℝ)+1) (by positivity)
  refine ⟨D,hD,?_⟩
  intro q _ χ hχ T d hT hTq hd v hscale hv e w hw
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  have hq : (1 : ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 := zero_lt_one.trans_le hq
  have hH := TriplePhaseStationaryDyadic.heightScale_pos (primal v)
  have hHq := StationaryRemainderBlock.height_le hq (primal v) (by intro i;fin_cases i <;> exact hscale _)
  have hc := StationaryRemainderRange.modulus_pos q w
  have hX : 0<NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w) := div_pos hH hc
  have hXH : NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w)≤
      TriplePhaseStationaryDyadic.heightScale (primal v) :=
    div_le_self hH.le (PlusFrequencyBands.one_le_modulus w)
  have he := PlusFrequencyPowers.envelope hq hL hH.le hHq hT hTq hX.le hXH
  have hf := hDb q χ T d (StationaryRemainderRange.modulus q w) (primal v) hT hd hc
    (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))
  norm_num only at hf
  have hdec := PlusFrequencyPowers.decay hq0 (show 0≤(N : ℝ)+1 by positivity)
    (show 0<T+NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w) by linarith)
    (PlusFrequencyBands.actual_norm (by linarith : 0≤T) v hv e hw)
  rw [ActualPlusPhysicalSum.originalTerm,norm_mul,norm_mul]
  calc
    _ ≤ 1*1*‖𝓕 (NormalizedDyadicWeight.plus χ T d (StationaryRemainderRange.modulus q w) (primal v))
        (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))‖ := by
      gcongr
      · exact StationaryRemainderRange.norm_cutoff_le_one q (dual v) (modulus v) w
      · exact StationaryRemainderArithmetic.norm_factor_le_one χ hχ _
    _ ≤ D*Real.sqrt (NormalizedMinusEstimate.volumeScale (primal v))*
        (NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w))^(1/2 : ℝ)*
        T^(3/2 : ℝ)*(1+‖DyadicRescale.scale (primal v)
          (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))‖/
          (T+NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w)))^(-((N : ℝ)+1)) := by
      simpa only [one_mul] using hf
    _ ≤ D*(q : ℝ)^(6*L+2)*(q : ℝ)^(-κ*((N : ℝ)+1)) := by
      apply mul_le_mul _ hdec (by positivity) (by positivity)
      convert mul_le_mul_of_nonneg_left he hD.le using 1
      dsimp [TriplePhaseStationaryDyadic.heightScale]
      ring
    _ = _ := by rw [mul_assoc,← Real.rpow_add hq0];congr 2;ring

/-- Full finite lattice and all eight octants, without arithmetic cancellation. -/
theorem exists_block_bound (N : ℕ) {L κ : ℝ} (hL : 0≤L) : ∃ D : ℝ,0<D ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ∀v : Index,
      (∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) → PlusFrequencyBands.high q T κ v →
      blockMass χ T d v≤D*(q : ℝ)^(10*L+2-κ*((N : ℝ)+1)) := by
  obtain ⟨D,hD,hDb⟩ := exists_term_bound N (κ := κ) hL
  refine ⟨128*D,by positivity,?_⟩
  intro q _ χ hχ T d hT hTq hd v hscale hv
  have hq0 : (0 : ℝ)<q := by exact_mod_cast NeZero.pos q
  have hs (e : Signs) :
      (∑w∈StationaryRemainderRange.band q (dual v) (modulus v),‖ActualPlusPhysicalSum.originalTerm χ T d v e w‖)≤
        16*D*(q : ℝ)^(10*L+2-κ*((N : ℝ)+1)) := by
    calc
      _ ≤ ∑_w∈StationaryRemainderRange.band q (dual v) (modulus v),D*(q : ℝ)^(6*L+2-κ*((N : ℝ)+1)) :=
        Finset.sum_le_sum (fun w hw => hDb χ hχ T d hT hTq hd v hscale hv e w hw)
      _ = ((StationaryRemainderRange.band q (dual v) (modulus v)).card : ℝ)*(D*(q : ℝ)^(6*L+2-κ*((N : ℝ)+1))) := by simp
      _ ≤ (16*(q : ℝ)^(4*L))*(D*(q : ℝ)^(6*L+2-κ*((N : ℝ)+1))) := by
        gcongr
        exact OffstationaryPhysicalBlock.card_band_power (fun _ => pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
          (fun i => hscale ⟨i.val+3,by omega⟩) (hscale 6)
      _ = _ := by
        calc
          _ = 16*D*((q : ℝ)^(4*L)*(q : ℝ)^(6*L+2-κ*((N : ℝ)+1))) := by ring
          _ = _ := by rw [← Real.rpow_add hq0];congr 2;ring
  unfold blockMass
  apply (Finset.sum_le_sum (fun e _ => hs e)).trans_eq
  simp [Signs]
  ring

/-- Arbitrary conductor saving with a fixed decay order chosen before all physical parameters. -/
theorem exists_conductor_saving {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ N : ℕ,∃K : ℝ,0<K ∧ 10*L+3+B≤κ*((N : ℝ)+1) ∧
      ∀ (q : ℕ) [NeZero q],2≤q → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀T d : ℝ,1≤T → T≤q → 0<d → ∀S : Finset Index,
      (∀v∈S,∀i,(2 : ℝ)^(v i)≤(q : ℝ)^L) → (∀v∈S,PlusFrequencyBands.high q T κ v) →
      mass χ T d S≤K*(q : ℝ)^(-B) ∧ ‖ActualPlusPhysicalSum.original χ T d S‖≤K*(q : ℝ)^(-B) := by
  obtain ⟨N,hN⟩ := PlusFrequencyPowers.exists_order (L := L) (B := B) hκ
  obtain ⟨K,hK,hKb⟩ := exists_block_bound N (κ := κ) hL
  obtain ⟨D,hD,hDb⟩ := DyadicScaleCount.exists_card_bound 7 hL (by norm_num : (0 : ℝ)<1)
  refine ⟨N,D*K,mul_pos hD hK,hN,?_⟩
  intro q _ _hq χ hχ T d hT hTq hd S hscale hv
  have hq : (1 : ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hm : mass χ T d S≤D*K*(q : ℝ)^(-B) := by
    unfold mass
    calc
      _ ≤ ∑_v∈S,K*(q : ℝ)^(10*L+2-κ*((N : ℝ)+1)) :=
        Finset.sum_le_sum (fun v hv' => hKb χ hχ T d hT hTq hd v (hscale v hv') (hv v hv'))
      _ = (S.card : ℝ)*(K*(q : ℝ)^(10*L+2-κ*((N : ℝ)+1))) := by simp
      _ ≤ (D*(q : ℝ))*(K*(q : ℝ)^(10*L+2-κ*((N : ℝ)+1))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using hDb (q : ℝ) hq S hscale
      _ = D*K*((q : ℝ)*(q : ℝ)^(10*L+2-κ*((N : ℝ)+1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (PlusFrequencyPowers.saving hq hN) (mul_nonneg hD.le hK.le)
  exact ⟨hm,(norm_original_le_mass χ T d S).trans hm⟩

end DirichletWeylBound.ActualPlusFrequencyTail
