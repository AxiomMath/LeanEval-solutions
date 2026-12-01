module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderBlock

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OffstationaryPhysicalBlock
open Complex Real MeasureTheory Set HOctantPoisson StationaryRemainderRange TriplePhaseStationaryDyadic

/-- Actual complete arithmetic, physical cutoff, bounded partition weight and offstationary Fourier term. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (a : Index → ℂ) (w : Index) : ℂ :=
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  a w*(cutoff q M C w : ℂ)*StationaryRemainderArithmetic.factor (r := w.2.2.val) χ
    (octant e (HActualMellin.frequency w))*OffstationaryLattice.term χ T d (modulus q w) s k
      (octant e (HActualMellin.frequency w))

def mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ) (a : Bool → Signs → Index → ℂ) : ℝ :=
  ∑ b : Bool, ∑ e : Signs, ∑ w ∈ band q M C,
    ‖term χ T d (SignedPoissonMellin.sign b) k e M C (a b e) w‖

theorem card_band {q : ℕ} [NeZero q] {M : Fin 3 → ℝ} {C : ℝ}
    (hM : ∀ i, 0<M i) (hC : 0<C) :
    ((band q M C).card : ℝ) ≤ 16*M 0*M 1*M 2*C/q := by
  classical
  have hL := RescaledFourierProfile.physicalScales_pos (q := q) hM hC
  have hcard : (band q M C).card ≤ (StationaryRemainderCount.box
      (fun i => 2*RescaledFourierProfile.physicalScales q M C i)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  apply (Nat.cast_le.mpr hcard).trans
  apply (StationaryRemainderCount.card_box (fun i => mul_nonneg (by norm_num) (hL i).le)).trans_eq
  simp only [RescaledFourierProfile.physicalScales]
  change (2*M 0)*(2*M 1)*(2*M 2)*(2*(C/q))=_
  ring

theorem card_band_power {q : ℕ} [NeZero q] {L : ℝ} {M : Fin 3 → ℝ} {C : ℝ}
    (hM : ∀ i, 0<M i) (hC : 0<C) (hMq : ∀ i, M i≤(q:ℝ)^L) (hCq : C≤(q:ℝ)^L) :
    ((band q M C).card : ℝ) ≤ 16*(q:ℝ)^(4*L) := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have h0 := hM 0
  have h1 := hM 1
  have h2 := hM 2
  calc
    _ ≤ 16*M 0*M 1*M 2*C/q := card_band hM hC
    _ ≤ 16*M 0*M 1*M 2*C := div_le_self (by positivity) hq
    _ ≤ 16*((q:ℝ)^L)^4 := by
      calc
        _ ≤ 16*(q:ℝ)^L*(q:ℝ)^L*(q:ℝ)^L*(q:ℝ)^L := by gcongr <;> exact hMq _
        _ = _ := by ring
    _ = _ := by rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ)≤q)];congr 2;ring

/-- A pointwise bound on the true offstationary Fourier term, with arbitrarily many powers of X. -/
theorem exists_fourier_bound (N : ℕ) : ∃ D : ℝ, 0<D ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
      (k : DyadicSeries.Scale) (m : Fin 3 → ℤ), 1≤T → 0<d → 0<c → s^2=1 →
      1≤NormalizedMinusEstimate.argumentScale k c →
      ‖OffstationaryLattice.term χ T d c s k m‖ ≤
        D*heightScale k*T^2*(NormalizedMinusEstimate.argumentScale k c)^(-2-(N:ℝ)) := by
  obtain ⟨D,hD,hb⟩ := ActualCoshOffstationary.exists_bound (N+2)
  refine ⟨D,hD,?_⟩
  intro q _ χ T d c s k m hT hd hc hs hX
  have hH := heightScale_pos k
  have hX0 : 0<NormalizedMinusEstimate.argumentScale k c := div_pos hH hc
  have hroot : 1≤Real.sqrt (NormalizedMinusEstimate.argumentScale k c) :=
    (Real.le_sqrt (by norm_num) hX0.le).mpr (by simpa using hX)
  have hp : (c/heightScale k)^(N+2) = (NormalizedMinusEstimate.argumentScale k c)^(-2-(N:ℝ)) := by
    rw [show (-2-(N:ℝ)) = -((N+2:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg hX0.le,Real.rpow_natCast,← inv_pow]
    change (c/heightScale k)^(N+2) = (heightScale k/c)⁻¹^(N+2)
    rw [inv_div]
  have hF : 0 < ActualCoshOffstationary.frequencyScale k (fun i => (m i:ℝ)) :=
    hH.trans_le (OffstationaryLattice.height_le_frequencyScale k _)
  unfold OffstationaryLattice.term
  split_ifs with hoff
  · apply (hb χ T d c s k _ hT hd hc hs hoff).trans
    calc
      _ ≤ (D*heightScale k*T^2)*(c/heightScale k)^(N+2) := by
        apply mul_le_mul (div_le_self (by positivity) hroot) _ (by positivity) (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div_of_nonneg_left hc.le hH (OffstationaryLattice.height_le_frequencyScale k _)
      _ = _ := by rw [hp]
  · simp only [norm_zero]
    positivity

/-- The actual finite arithmetic/frequency/modulus mass has arbitrary polynomial decay in X. -/
theorem exists_mass_bound (N : ℕ) (L κ : ℝ) (hκ : 0≤κ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (T d : ℝ) (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ), 1≤T → T≤q → 0<d →
      (∀ i, 0<M i) → 0<C → (∀ i, DyadicPoisson.scales k i≤(q:ℝ)^L) →
      (∀ i, M i≤(q:ℝ)^L) → C≤(q:ℝ)^L →
      (∀ w∈band q M C, (q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale k (modulus q w)) →
      ∀ a : Bool → Signs → Index → ℂ, (∀ b e, ∀ w∈band q M C, ‖a b e w‖≤1) →
      mass χ T d k M C a ≤ K*(q:ℝ)^(7*L+2-κ*((N:ℝ)+2)) := by
  obtain ⟨D,hD,hDb⟩ := exists_fourier_bound N
  refine ⟨256*D,by positivity,?_⟩
  intro q _ χ hχ T d k M C hT hTq hd hM hC hk hMq hCq hX a ha
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq
  have hH := heightScale_pos k
  have hHq := StationaryRemainderBlock.height_le hq k hk
  have ht (b : Bool) (e : Signs) (w : Index) (hw : w∈band q M C) :
      ‖term χ T d (SignedPoissonMellin.sign b) k e M C (a b e) w‖ ≤
        D*(q:ℝ)^(3*L+2-κ*((N:ℝ)+2)) := by
    let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
    have hs : (SignedPoissonMellin.sign b)^2=1 := by cases b <;> norm_num [SignedPoissonMellin.sign]
    have hc := modulus_pos q w
    have hX1 : 1≤NormalizedMinusEstimate.argumentScale k (modulus q w) :=
      (Real.one_le_rpow hq hκ).trans (hX w hw)
    have he := hDb χ T d (modulus q w) (SignedPoissonMellin.sign b) k (octant e (HActualMellin.frequency w)) hT hd hc hs hX1
    rw [term,norm_mul,norm_mul,norm_mul]
    calc
      _ ≤ 1*1*1*‖OffstationaryLattice.term χ T d (modulus q w) (SignedPoissonMellin.sign b) k
          (octant e (HActualMellin.frequency w))‖ := by
        gcongr
        · exact ha b e w hw
        · exact norm_cutoff_le_one q M C w
        · exact StationaryRemainderArithmetic.norm_factor_le_one χ hχ _
      _ ≤ D*heightScale k*T^2*(NormalizedMinusEstimate.argumentScale k (modulus q w))^(-2-(N:ℝ)) := by simpa using he
      _ ≤ _ := by
        have h := StationaryRemainderPowers.pointwise N hq hH.le hHq (by linarith) hTq (hX w hw)
        refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left h hD.le) (le_of_eq ?_)) <;> ring
  have hsum (b : Bool) (e : Signs) :
      (∑ w∈band q M C, ‖term χ T d (SignedPoissonMellin.sign b) k e M C (a b e) w‖) ≤
        16*D*(q:ℝ)^(7*L+2-κ*((N:ℝ)+2)) := by
    calc
      _ ≤ ∑ _w∈band q M C, D*(q:ℝ)^(3*L+2-κ*((N:ℝ)+2)) := Finset.sum_le_sum (fun w hw => ht b e w hw)
      _ = ((band q M C).card:ℝ)*(D*(q:ℝ)^(3*L+2-κ*((N:ℝ)+2))) := by simp
      _ ≤ (16*(q:ℝ)^(4*L))*(D*(q:ℝ)^(3*L+2-κ*((N:ℝ)+2))) := by
        gcongr
        exact card_band_power hM hC hMq hCq
      _ = _ := by
        calc
          _ = 16*D*((q:ℝ)^(4*L)*(q:ℝ)^(3*L+2-κ*((N:ℝ)+2))) := by ring
          _ = _ := by rw [← Real.rpow_add hq0];congr 2;ring
  unfold mass
  apply (Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun e _ => hsum b e))).trans_eq
  simp [Signs]
  ring

end DirichletWeylBound.OffstationaryPhysicalBlock
