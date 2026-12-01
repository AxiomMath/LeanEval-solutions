module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderRange
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped FourierTransform
namespace DirichletWeylBound.StationaryRemainderBlock
open HOctantPoisson StationaryRemainderRange TriplePhaseStationaryDyadic

/-- The literal spatial Fourier remainder; all coefficients of coshMain N are retained. -/
def remainder (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (k : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ := by
  classical
  exact if h : 1≤T ∧ 0<d ∧ 0<c ∧ frequencyParameters s k m∈TriplePhaseStationaryAmplitude.parameterBox then
    𝓕 (TriplePhaseFourier.oscillatoryMain s c (TriplePhaseCoshAmplitude.signedAmplitude χ T d c s k))
      (TriplePhaseFourier.frequency c m)-TripleStationaryDyadic.coshMain N χ T d c s k m h.1 h.2.1 h.2.2.1 h.2.2.2
    else 0

lemma remainder_eq (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (k : DyadicSeries.Scale) (m : Fin 3 → ℝ) (hT : 1≤T) (hd : 0<d) (hc : 0<c)
    (ha : frequencyParameters s k m∈TriplePhaseStationaryAmplitude.parameterBox) :
    remainder N χ T d c s k m=
      𝓕 (TriplePhaseFourier.oscillatoryMain s c (TriplePhaseCoshAmplitude.signedAmplitude χ T d c s k))
        (TriplePhaseFourier.frequency c m)-TripleStationaryDyadic.coshMain N χ T d c s k m hT hd hc ha := by
  have h : 1≤T ∧ 0<d ∧ 0<c ∧ frequencyParameters s k m∈TriplePhaseStationaryAmplitude.parameterBox := ⟨hT,hd,hc,ha⟩
  simp only [remainder,dite_eq_left h]

/-- The stationary Fourier argument is exactly the original signed Poisson lattice frequency. -/
lemma lattice_frequency (q : ℕ) (e : Signs) (w : Index) :
    TriplePhaseFourier.frequency (modulus q w) (frequencies e w)=
      MultidimensionalPoisson.latticePoint 3 (((q*w.2.2.val : ℕ) : ℝ)⁻¹) (octant e (HActualMellin.frequency w)) := by
  rw [modulus_eq]
  ext i
  simp [TriplePhaseFourier.frequency,frequencies,MultidimensionalPoisson.latticePoint,div_eq_mul_inv,mul_comm]

/-- Actual complete arithmetic factor times the true Fourier remainder, with external 1/(q*r). -/
def term (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (w : Index) : ℂ :=
  letI : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  (cutoff q M C w : ℂ)*StationaryRemainderArithmetic.factor (r := w.2.2.val) χ (octant e (HActualMellin.frequency w))*
    remainder N χ T d (modulus q w) s k (frequencies e w)

/-- Expanded genuine summand: the literal signed-cosh Fourier transform at the signed lattice point,
minus the full finite stationary expansion, multiplied by completeSum and the external 1/(q*r). -/
lemma term_eq_literal (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d s : ℝ) (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (w : Index)
    (hT : 1≤T) (hd : 0<d) (ha : frequencyParameters s k (frequencies e w)∈TriplePhaseStationaryAmplitude.parameterBox) :
    term N χ T d s k e M C w=
      let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
      (cutoff q M C w : ℂ)*CompleteCharacterSum.completeSum χ
        ((octant e (HActualMellin.frequency w)) 0 : ZMod (q*w.2.2.val))
        ((octant e (HActualMellin.frequency w)) 1) ((octant e (HActualMellin.frequency w)) 2)*
        (𝓕 (TriplePhaseFourier.oscillatoryMain s (modulus q w)
            (TriplePhaseCoshAmplitude.signedAmplitude χ T d (modulus q w) s k))
          (MultidimensionalPoisson.latticePoint 3 (((q*w.2.2.val : ℕ) : ℝ)⁻¹) (octant e (HActualMellin.frequency w)))-
          TripleStationaryDyadic.coshMain N χ T d (modulus q w) s k (frequencies e w) hT hd (modulus_pos q w) ha)/
        ((q*w.2.2.val : ℕ) : ℂ) := by
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  rw [term,remainder_eq N χ T d _ s k _ hT hd (modulus_pos q w) ha,lattice_frequency]
  unfold StationaryRemainderArithmetic.factor
  ring

/-- The literal inverse-square modulus H normalization is preserved in every summand. -/
lemma term_eq_H (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T d s : ℝ) (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (w : Index) :
    term N χ T d s k e M C w=
      (cutoff q M C w : ℂ)*χ (-1)*
        (if (HActualMellin.frequency w 0).val.Coprime w.2.2.val then
          CompleteCharacterSumH.H χ (HActualMellin.frequency w 0).val (HActualMellin.frequency w 1).val
            ((HActualMellin.frequency w 2).val*(signProduct q e : ZMod q)) w.2.2.val else 0)*
        ZMod.stdAddChar (((octant e (HActualMellin.frequency w)) 0*(octant e (HActualMellin.frequency w)) 1*
          (octant e (HActualMellin.frequency w)) 2 : ℤ) : ZMod (q*w.2.2.val))*
        remainder N χ T d (modulus q w) s k (frequencies e w)/((q : ℂ)*(modulus q w : ℂ)^2) := by
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  rw [term,StationaryRemainderArithmetic.factor_octant χ hχ,modulus_eq]
  push_cast
  ring

/-- The actual finite normalized error, including all eight octants and both cosh signs. -/
def block (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ) : ℂ :=
  ∑ b : Bool, ∑ e : Signs, ∑ w ∈ stationary q k (SignedPoissonMellin.sign b) e M C,
    term N χ T d (SignedPoissonMellin.sign b) k e M C w

/-- Absolute error mass uses the same genuine summands. -/
def mass (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ) : ℝ :=
  ∑ b : Bool, ∑ e : Signs, ∑ w ∈ stationary q k (SignedPoissonMellin.sign b) e M C,
    ‖term N χ T d (SignedPoissonMellin.sign b) k e M C w‖

lemma norm_block_le_mass (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ) : ‖block N χ T d k M C‖≤mass N χ T d k M C :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))))

lemma height_le {q L : ℝ} (hq : 1≤q) (k : DyadicSeries.Scale)
    (hk : ∀ i, DyadicPoisson.scales k i≤q^L) : heightScale k≤q^(3*L) := by
  have hs (i : Fin 3) : 1≤DyadicPoisson.scales k i := by
    fin_cases i <;> exact one_le_pow₀ (by norm_num)
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  have hV : 1≤NormalizedMinusEstimate.volumeScale k := by
    unfold NormalizedMinusEstimate.volumeScale
    nlinarith [hs 0,hs 1,hs 2,mul_le_mul (hs 0) (hs 1) (by norm_num) (by linarith [hs 0])]
  calc
    _ ≤ NormalizedMinusEstimate.volumeScale k := Real.sqrt_le_self_iff.mpr (Or.inr hV)
    _ ≤ (q^L)^3 := by unfold NormalizedMinusEstimate.volumeScale;calc
      _ ≤ q^L*q^L*q^L := by gcongr <;> exact hk _
      _ = _ := by ring
    _ = _ := by rw [← Real.rpow_mul_natCast (by linarith : 0≤q)];congr 1;ring

lemma card_le_power {q : ℕ} [NeZero q] {L : ℝ} {M : Fin 3 → ℝ} {C : ℝ}
    (hM : ∀ i, 0<M i) (hC : 0<C) (hMq : ∀ i, M i≤(q : ℝ)^L) (hCq : C≤(q : ℝ)^L)
    (k : DyadicSeries.Scale) (s : ℝ) (e : Signs) :
    ((stationary q k s e M C).card : ℝ)≤16*(q : ℝ)^(4*L) := by
  have hq : (1 : ℝ)≤q := by exact_mod_cast NeZero.pos q
  have h0 := hM 0
  have h1 := hM 1
  have h2 := hM 2
  calc
    _ ≤ 16*M 0*M 1*M 2*C/q := card_stationary hM hC k s e
    _ ≤ 16*M 0*M 1*M 2*C := div_le_self (by positivity) hq
    _ ≤ 16*((q : ℝ)^L)^4 := by
      calc
        _ ≤ 16*(q : ℝ)^L*(q : ℝ)^L*(q : ℝ)^L*(q : ℝ)^L := by gcongr <;> exact hMq _
        _ = _ := by ring
    _ = _ := by rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ)≤q)];congr 2;ring

/-- True stationary remainder mass over the literal lattice and modulus band, with only polynomial physical hypotheses. -/
theorem exists_mass_bound (N : ℕ) (L κ : ℝ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (T d : ℝ) (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ), 1≤T → T≤q → 0<d →
      (∀ i, 0<M i) → 0<C → (∀ i, DyadicPoisson.scales k i≤(q : ℝ)^L) →
      (∀ i, M i≤(q : ℝ)^L) → C≤(q : ℝ)^L →
      (∀ b : Bool, ∀ e : Signs, ∀ w∈stationary q k (SignedPoissonMellin.sign b) e M C,
        (q : ℝ)^κ≤NormalizedMinusEstimate.argumentScale k (modulus q w)) →
      mass N χ T d k M C≤K*(q : ℝ)^(7*L+2-κ*((N : ℝ)+2)) := by
  obtain ⟨D,hD,hDb⟩ := TripleStationaryDyadic.exists_cosh_bound N
  refine ⟨256*D,by positivity,?_⟩
  intro q _ χ hχ T d k M C hT hTq hd hM hC hk hMq hCq hX
  have hq : (1 : ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ)<q := lt_of_lt_of_le zero_lt_one hq
  have hH := heightScale_pos k
  have hHq := height_le hq k hk
  have hterm (b : Bool) (e : Signs) (w : Index) (hw : w∈stationary q k (SignedPoissonMellin.sign b) e M C) :
      ‖term N χ T d (SignedPoissonMellin.sign b) k e M C w‖≤D*(q : ℝ)^(3*L+2-κ*((N : ℝ)+2)) := by
    let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
    have hs : (SignedPoissonMellin.sign b)^2=1 := by cases b <;> norm_num [SignedPoissonMellin.sign]
    have ha := (mem_stationary.mp hw).2
    have hc := modulus_pos q w
    have hx := CoshSpatialPhysical.argumentScale_pos hc k
    have he := hDb χ T d (modulus q w) (SignedPoissonMellin.sign b) k (frequencies e w) hT hd hc hs ha
    rw [term,norm_mul,norm_mul]
    calc
      _ ≤ 1*1*‖remainder N χ T d (modulus q w) (SignedPoissonMellin.sign b) k (frequencies e w)‖ := by
        gcongr
        · exact norm_cutoff_le_one q M C w
        · exact StationaryRemainderArithmetic.norm_factor_le_one χ hχ _
      _ ≤ D*heightScale k*T^2*(NormalizedMinusEstimate.argumentScale k (modulus q w))^(-2-(N : ℝ)) := by
        simpa only [one_mul,remainder_eq N χ T d _ _ k _ hT hd hc ha] using he
      _ ≤ _ := by
        have h := StationaryRemainderPowers.pointwise N hq hH.le hHq (by linarith) hTq (hX b e w hw)
        exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h hD.le)
  have hsum (b : Bool) (e : Signs) :
      (∑ w∈stationary q k (SignedPoissonMellin.sign b) e M C, ‖term N χ T d (SignedPoissonMellin.sign b) k e M C w‖)≤
        16*D*(q : ℝ)^(7*L+2-κ*((N : ℝ)+2)) := by
    calc
      _ ≤ ∑ _w∈stationary q k (SignedPoissonMellin.sign b) e M C, D*(q : ℝ)^(3*L+2-κ*((N : ℝ)+2)) :=
        Finset.sum_le_sum (fun w hw => hterm b e w hw)
      _ = ((stationary q k (SignedPoissonMellin.sign b) e M C).card : ℝ)*(D*(q : ℝ)^(3*L+2-κ*((N : ℝ)+2))) := by simp
      _ ≤ (16*(q : ℝ)^(4*L))*(D*(q : ℝ)^(3*L+2-κ*((N : ℝ)+2))) := by
        gcongr
        exact card_le_power hM hC hMq hCq k _ e
      _ = _ := by
        calc
          _ = 16*D*((q : ℝ)^(4*L)*(q : ℝ)^(3*L+2-κ*((N : ℝ)+2))) := by ring
          _ = _ := by rw [← Real.rpow_add hq0];congr 2;ring
  unfold mass
  apply (Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun e _ => hsum b e))).trans_eq
  simp [Signs]
  ring

end DirichletWeylBound.StationaryRemainderBlock
