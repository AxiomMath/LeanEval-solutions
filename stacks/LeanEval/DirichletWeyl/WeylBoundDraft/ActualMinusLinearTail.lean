module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusPhysicalSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.LargePhaseBands
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusFrequencyPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualMinusLinearTail
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)
open ActualMinusPhysicalSum (mass original term norm_original_le_mass)
open scoped FourierTransform

/-- The genuine linear-in-height argument threshold on every actual modulus window. -/
def large (q : ℕ) (T κ : ℝ) (v : Index) : Prop :=
  ∀w∈StationaryRemainderRange.band q (dual v) (modulus v),
    T*(q : ℝ)^κ≤NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w)

lemma large_of_center {q : ℕ} [NeZero q] {T κ : ℝ} (v : Index)
    (hv : 2*T*(q : ℝ)^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v)) : large q T κ v := by
  intro w hw
  have hh := (LargePhaseBands.argument_comparison (primal v) (fun _ => pow_pos (by norm_num) _) (pow_pos (by norm_num) _) hw).1
  change NormalizedMinusEstimate.argumentScale (primal v) (modulus v)/2≤_ at hh
  linarith

/-- Full minus mass has arbitrary conductor saving on actual bands X>=T*q^kappa.
The decay order is chosen before q, chi, T, d and the dyadic set; no cancellation premise. -/
theorem exists_conductor_saving {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q], 2≤q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1≤T → T≤q → 0<d →
      ∀ S : Finset Index, (∀ v∈S, ∀ i, (2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀ v∈S, large q T κ v) →
      mass χ T d S≤K*(q:ℝ)^(-B) ∧ ‖original χ T d S‖≤K*(q:ℝ)^(-B) := by
  let A : ℝ := (7*L+5+|B|)/κ
  have hA : 0<A := div_pos (by positivity) hκ
  have horder : 7*L+4+B≤κ*A := by
    dsimp [A]
    rw [mul_div_cancel₀ _ hκ.ne']
    linarith [le_abs_self B]
  obtain ⟨K,hK,hb⟩ := NormalizedMinusFourier.exists_fourier_minus_bound A hA
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 7 hL (by norm_num : (0:ℝ)<1)
  refine ⟨128*D*K,by positivity,?_⟩
  intro q _ hq2 χ hχ T d hT hTq hd S hscale hX
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := zero_lt_one.trans_le hq1
  have ht (v : Index) (hv : v∈S) (e : Signs) (w : GlobalHSeries.Index)
      (hw : w∈StationaryRemainderRange.band q (dual v) (modulus v)) :
      ‖term χ T d v e w‖≤K*(q:ℝ)^(3*L+3-(7*L+4+B)) := by
    let : NeZero w.2.2.val := ⟨w.2.2.ne_zero⟩
    have hH := StationaryRemainderBlock.height_le hq1 (primal v) (fun i => by fin_cases i <;> exact hscale v hv _)
    have hXv := hX v hv w hw
    have hx1 : 1≤NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w) :=
      (one_le_mul_of_one_le_of_one_le hT (Real.one_le_rpow hq1 hκ.le)).trans hXv
    have hdec := PlusFrequencyPowers.decay hq0 hA.le (zero_lt_one.trans_le hT) hXv
    have hh := hb q χ T d (StationaryRemainderRange.modulus q w) (primal v) hT hd
      (StationaryRemainderRange.modulus_pos q w) hx1
      (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))
    rw [term,norm_mul,norm_mul]
    calc
      _ ≤ 1*1*‖𝓕 (NormalizedDyadicWeight.minus χ T d (StationaryRemainderRange.modulus q w) (primal v))
          (TriplePhaseFourier.frequency (StationaryRemainderRange.modulus q w) (StationaryRemainderRange.frequencies e w))‖ := by
        gcongr
        · exact StationaryRemainderRange.norm_cutoff_le_one _ _ _ _
        · exact ActualMinusPhysicalSum.norm_arithmetic_le_one χ hχ _
      _ ≤ K*Real.sqrt (NormalizedMinusEstimate.volumeScale (primal v))*T^3*
          (1+NormalizedMinusEstimate.argumentScale (primal v) (StationaryRemainderRange.modulus q w)/T)^(-A) := by simpa using hh
      _ ≤ K*Real.sqrt (NormalizedMinusEstimate.volumeScale (primal v))*T^3*(q:ℝ)^(-(7*L+4+B)) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hdec.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      _ ≤ K*(q:ℝ)^(3*L)*(q:ℝ)^3*(q:ℝ)^(-(7*L+4+B)) := by
        gcongr
        exact hH
      _ = _ := by
        rw [← Real.rpow_natCast (q:ℝ) 3,mul_assoc K,← Real.rpow_add hq0,mul_assoc K,← Real.rpow_add hq0]
        simp only [Nat.cast_ofNat,sub_eq_add_neg]
  have hblock (v : Index) (hv : v∈S) :
      (∑ e : Signs, ∑ w∈StationaryRemainderRange.band q (dual v) (modulus v), ‖term χ T d v e w‖)≤
        128*K*(q:ℝ)^(-1-B) := by
    have hc := OffstationaryPhysicalBlock.card_band_power (q := q) (M := dual v) (C := modulus v)
      (fun i => pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      (fun i => hscale v hv _) (hscale v hv 6)
    calc
      _ ≤ ∑ _e : Signs, ∑ _w∈StationaryRemainderRange.band q (dual v) (modulus v), K*(q:ℝ)^(3*L+3-(7*L+4+B)) :=
        Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun w hw => ht v hv e w hw))
      _ = 8*((StationaryRemainderRange.band q (dual v) (modulus v)).card:ℝ)*(K*(q:ℝ)^(3*L+3-(7*L+4+B))) := by simp [Signs]; ring
      _ ≤ 8*(16*(q:ℝ)^(4*L))*(K*(q:ℝ)^(3*L+3-(7*L+4+B))) := by gcongr
      _ = _ := by
        calc
          _ = 128*K*((q:ℝ)^(4*L)*(q:ℝ)^(3*L+3-(7*L+4+B))) := by ring
          _ = _ := by rw [← Real.rpow_add hq0]; congr 2; ring
  have hm : mass χ T d S≤128*D*K*(q:ℝ)^(-B) := by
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
  exact ⟨hm,(norm_original_le_mass χ T d S).trans hm⟩

end DirichletWeylBound.ActualMinusLinearTail
