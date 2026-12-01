module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralSpatialPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryPhysicalBlock

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
namespace DirichletWeylBound.SpectralSpatialErrorBlock
open HOctantPoisson StationaryRemainderRange TriplePhaseStationaryDyadic

/-- Literal completeSum/c times the physical window and one of the two genuine spatial errors. -/
def term (inside : Bool) (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (w : Index) : ℂ :=
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  (cutoff q M C w : ℂ)*StationaryRemainderArithmetic.factor (r := w.2.2.val) χ
    (octant e (HActualMellin.frequency w))*SpectralSpatialPartition.kernel inside R P χ T d (modulus q w) s k (frequencies e w)

def mass (inside : Bool) (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ) : ℝ :=
  ∑b : Bool,∑e : Signs,∑w∈band q M C,‖term inside R P χ T d (SignedPoissonMellin.sign b) k e M C w‖

def block (inside : Bool) (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ) : ℂ :=
  ∑b : Bool,∑e : Signs,∑w∈band q M C,term inside R P χ T d (SignedPoissonMellin.sign b) k e M C w

lemma norm_block_le_mass (inside : Bool) (R P : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ) : ‖block inside R P χ T d k M C‖≤mass inside R P χ T d k M C :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))))

/-- The actual complete-arithmetic full-band mass, for both localized and complementary errors. -/
theorem exists_mass_bound (R P : ℕ) (L κ : ℝ) (hκ : 0≤κ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (T d : ℝ) (k : DyadicSeries.Scale) (M : Fin 3 → ℝ) (C : ℝ), 1≤T → T≤q → 0<d →
      (∀ i, 0<M i) → 0<C → (∀ i, DyadicPoisson.scales k i≤(q:ℝ)^L) →
      (∀ i, M i≤(q:ℝ)^L) → C≤(q:ℝ)^L →
      (∀ w∈band q M C, T^2*(q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale k (modulus q w)) →
      ∀ inside : Bool, mass inside R P χ T d k M C≤K*(q:ℝ)^(7*L+2-κ*((P:ℝ)+2)) := by
  obtain ⟨D,hD,hDb⟩ := SpectralSpatialPartition.exists_kernel_bound R P
  refine ⟨256*D,by positivity,?_⟩
  intro q _ χ hχ T d k M C hT hTq hd hM hC hk hMq hCq hX inside
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ)<q := zero_lt_one.trans_le hq
  have hH := heightScale_pos k
  have hHq := StationaryRemainderBlock.height_le hq k hk
  have ht (b : Bool) (e : Signs) (w : Index) (hw : w∈band q M C) :
      ‖term inside R P χ T d (SignedPoissonMellin.sign b) k e M C w‖≤
        D*(q:ℝ)^(3*L+2-κ*((P:ℝ)+2)) := by
    let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
    have hs : (SignedPoissonMellin.sign b)^2=1 := by cases b <;> norm_num [SignedPoissonMellin.sign]
    have hc := modulus_pos q w
    have hTX : T^2≤NormalizedMinusEstimate.argumentScale k (modulus q w) :=
      (le_mul_of_one_le_right (sq_nonneg T) (Real.one_le_rpow hq hκ)).trans (hX w hw)
    have hqX : (q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale k (modulus q w) :=
      (le_mul_of_one_le_left (Real.rpow_nonneg hq0.le κ) (one_le_pow₀ hT)).trans (hX w hw)
    have he := hDb χ T d (modulus q w) (SignedPoissonMellin.sign b) k (frequencies e w) hT hd hc hs hTX inside
    rw [term,norm_mul,norm_mul]
    calc
      _ ≤ 1*1*‖SpectralSpatialPartition.kernel inside R P χ T d (modulus q w) (SignedPoissonMellin.sign b) k (frequencies e w)‖ := by
        gcongr
        · exact norm_cutoff_le_one q M C w
        · exact StationaryRemainderArithmetic.norm_factor_le_one χ hχ _
      _ ≤ D*heightScale k*T^2*(NormalizedMinusEstimate.argumentScale k (modulus q w))^(-2-(P:ℝ)) := by simpa using he
      _ ≤ _ := by
        have h := StationaryRemainderPowers.pointwise P hq hH.le hHq (by linarith) hTq hqX
        exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h hD.le)
  have hsum (b : Bool) (e : Signs) :
      (∑w∈band q M C,‖term inside R P χ T d (SignedPoissonMellin.sign b) k e M C w‖)≤
        16*D*(q:ℝ)^(7*L+2-κ*((P:ℝ)+2)) := by
    calc
      _ ≤ ∑_w∈band q M C,D*(q:ℝ)^(3*L+2-κ*((P:ℝ)+2)) := Finset.sum_le_sum (fun w hw => ht b e w hw)
      _ = ((band q M C).card:ℝ)*(D*(q:ℝ)^(3*L+2-κ*((P:ℝ)+2))) := by simp
      _ ≤ (16*(q:ℝ)^(4*L))*(D*(q:ℝ)^(3*L+2-κ*((P:ℝ)+2))) := by
        gcongr
        exact OffstationaryPhysicalBlock.card_band_power hM hC hMq hCq
      _ = _ := by
        calc
          _ = 16*D*((q:ℝ)^(4*L)*(q:ℝ)^(3*L+2-κ*((P:ℝ)+2))) := by ring
          _ = _ := by rw [← Real.rpow_add hq0];congr 2;ring
  unfold mass
  apply (Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun e _ => hsum b e))).trans_eq
  simp [Signs]
  ring

end DirichletWeylBound.SpectralSpatialErrorBlock
