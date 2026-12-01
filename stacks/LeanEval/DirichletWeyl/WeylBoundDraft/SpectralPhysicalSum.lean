module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSpectralFourierError
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryPhysicalBlock
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryPhysicalSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SpectralPhysicalSum
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)
open scoped FourierTransform

/-- The actual spectral large-oscillation condition on the complete physical band. -/
def largeOscillation (q : ℕ) (T κ : ℝ) (v : Index) : Prop :=
  ∀ w∈StationaryRemainderRange.band q (dual v) (modulus v),
    T^2*(q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w)

/-- Genuine completeSum/c times the Fourier transform of the full-order spectral residual. -/
def term (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : Index) (e : Signs) (w : GlobalHSeries.Index) : ℂ :=
  let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
  (StationaryRemainderRange.cutoff q (dual v) (modulus v) w : ℂ)*
    StationaryRemainderArithmetic.factor (r := w.2.2.val) χ (octant e (HActualMellin.frequency w))*
    𝓕 (ActualSpectralPhysical.remainder R χ T d (StationaryRemainderRange.modulus q w) (primal v))
      (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))

def mass (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) : ℝ :=
  ∑ v∈S, ∑ e : Signs, ∑ w∈StationaryRemainderRange.band q (dual v) (modulus v), ‖term R χ T d v e w‖

def error (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Index) : ℂ :=
  ∑ v∈S, ∑ e : Signs, ∑ w∈StationaryRemainderRange.band q (dual v) (modulus v), term R χ T d v e w

theorem norm_error_le_mass (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (S : Finset Index) : ‖error R χ T d S‖≤mass R χ T d S :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _v _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _e _ => norm_sum_le _ _))))

/-- Every physical index and elementary arithmetic factor is accounted for in the spectral error.
No finite-field premise is required; R is chosen before q, chi, T, d and the dyadic set. -/
theorem exists_conductor_saving {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ R : ℕ, ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q], 2≤q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1≤T → T≤q → 0<d →
      ∀ S : Finset Index, (∀ v∈S, ∀ i, (2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀ v∈S, largeOscillation q T κ v) →
      mass R χ T d S≤K*(q:ℝ)^(-B) ∧ ‖error R χ T d S‖≤K*(q:ℝ)^(-B) := by
  obtain ⟨R,K,hK,hb⟩ := ActualSpectralFourierError.exists_bound (B := 7*L+5+B) hκ
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 7 hL (by norm_num : (0:ℝ)<1)
  refine ⟨R,128*D*K,by positivity,?_⟩
  intro q _ hq2 χ hχ T d hT hTq hd S hscale hX
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := zero_lt_one.trans_le hq1
  have ht (v : Index) (hv : v∈S) (e : Signs) (w : GlobalHSeries.Index)
      (hw : w∈StationaryRemainderRange.band q (dual v) (modulus v)) :
      ‖term R χ T d v e w‖≤K*(q:ℝ)^(3*L+4-(7*L+5+B)) := by
    let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
    have hH := StationaryRemainderBlock.height_le hq1 (primal v) (fun i => by fin_cases i <;> exact hscale v hv _)
    have hh := hb χ T d (StationaryRemainderRange.modulus q w) (primal v) hT hd
      (StationaryRemainderRange.modulus_pos q w) (hX v hv w hw)
      (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))
    rw [term,norm_mul,norm_mul]
    calc
      _ ≤ 1*1*‖𝓕 (ActualSpectralPhysical.remainder R χ T d (StationaryRemainderRange.modulus q w) (primal v))
          (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))‖ := by
        gcongr
        · exact StationaryRemainderRange.norm_cutoff_le_one _ _ _ _
        · exact StationaryRemainderArithmetic.norm_factor_le_one χ hχ _
      _ ≤ K*Real.sqrt (NormalizedMinusEstimate.volumeScale (primal v))*T^4*(q:ℝ)^(-(7*L+5+B)) := by simpa using hh
      _ ≤ K*(q:ℝ)^(3*L)*(q:ℝ)^4*(q:ℝ)^(-(7*L+5+B)) := by
        gcongr
        exact hH
      _ = _ := by
        rw [← Real.rpow_natCast (q:ℝ) 4,mul_assoc K,← Real.rpow_add hq0,mul_assoc K,← Real.rpow_add hq0]
        simp only [Nat.cast_ofNat,sub_eq_add_neg]
  have hblock (v : Index) (hv : v∈S) :
      (∑ e : Signs, ∑ w∈StationaryRemainderRange.band q (dual v) (modulus v), ‖term R χ T d v e w‖)≤
        128*K*(q:ℝ)^(-1-B) := by
    have hc := OffstationaryPhysicalBlock.card_band_power (q := q) (M := dual v) (C := modulus v)
      (fun i => pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      (fun i => hscale v hv _) (hscale v hv 6)
    calc
      _ ≤ ∑ _e : Signs, ∑ _w∈StationaryRemainderRange.band q (dual v) (modulus v), K*(q:ℝ)^(3*L+4-(7*L+5+B)) :=
        Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun w hw => ht v hv e w hw))
      _ = 8*((StationaryRemainderRange.band q (dual v) (modulus v)).card:ℝ)*(K*(q:ℝ)^(3*L+4-(7*L+5+B))) := by simp [Signs]; ring
      _ ≤ 8*(16*(q:ℝ)^(4*L))*(K*(q:ℝ)^(3*L+4-(7*L+5+B))) := by gcongr
      _ = _ := by
        calc
          _ = 128*K*((q:ℝ)^(4*L)*(q:ℝ)^(3*L+4-(7*L+5+B))) := by ring
          _ = _ := by rw [← Real.rpow_add hq0]; congr 2; ring
  have hm : mass R χ T d S≤128*D*K*(q:ℝ)^(-B) := by
    calc
      _ ≤ ∑ _v∈S, 128*K*(q:ℝ)^(-1-B) := Finset.sum_le_sum hblock
      _ = (S.card:ℝ)*(128*K*(q:ℝ)^(-1-B)) := by simp
      _ ≤ (D*(q:ℝ))*(128*K*(q:ℝ)^(-1-B)) := by
        apply mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using hcount (q:ℝ) hq1 S hscale
      _ = _ := by
        have hp : (q:ℝ)*(q:ℝ)^(-1-B)=(q:ℝ)^(-B) := by
          nth_rw 1 [← Real.rpow_one (q:ℝ)]
          rw [← Real.rpow_add hq0]
          congr 1
          ring
        calc
          _ = (128*D*K)*((q:ℝ)*(q:ℝ)^(-1-B)) := by ring
          _ = _ := by rw [hp]
  exact ⟨hm,(norm_error_le_mass R χ T d S).trans hm⟩

end DirichletWeylBound.SpectralPhysicalSum
