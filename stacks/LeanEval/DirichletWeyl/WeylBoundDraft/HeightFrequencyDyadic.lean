module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyResidual
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryDyadicAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeightFrequencyDyadic
open Complex Real Set HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus mass)
open RescaledFourierProfile DyadicFourierCutoff
open ActualNonoscillatoryBound (plusResidual)
open ActualMinusNonoscillatoryBound (minusResidual)

/-- The genuine low-center-frequency range retains its fixed height factor. -/
def admissible (q T η : ℝ) (v : Index) : Prop :=
  NormalizedMinusEstimate.argumentScale (primal v) (modulus v)≤T^2*q^η ∧
  ∀ i, frequencyScale (primal v) (dual v) (modulus v) i≤16*T^2*q^η

/-- Actual dyadic nonoscillatory residuals, summed over all seven scale indices
and all eight signs, cost only an arbitrary conductor power.
Principal terms and complementary ranges are still separate obligations. -/
theorem exists_sum_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ S : Finset Index, (∀ v ∈ S, ∀ i, (2:ℝ)^(v i) ≤ (q:ℝ)^L) →
      (∀ v ∈ S, admissible q T η v) →
      (∑ v ∈ S, ∑ e : Signs, mass χ T d v e) ≤ K*T^38*(q:ℝ)^ε := by
  obtain ⟨ηp,Kp,hηp,hηp1,hKp,hp⟩ := HeightFrequencyResidual.exists_plus_bound hA hprime L hL (half_pos hε)
  obtain ⟨ηm,Km,hηm,hηm1,hKm,hm⟩ := HeightFrequencyResidual.exists_minus_bound hA hprime L hL (half_pos hε)
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 7 hL (half_pos hε)
  obtain ⟨J,hJ,hjets⟩ := DyadicFourierCutoff.exists_modulus_jet_bound 7
  let η := min ηp ηm
  refine ⟨η,8*(Kp+Km)*J*D,lt_min hηp hηm,(min_le_left _ _).trans hηp1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd S hscale hadm
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hTp : T^29 ≤ T^38 := pow_le_pow_right₀ hT (by norm_num)
  have hpoint (v : Index) (hv : v ∈ S) (e : Signs) :
      mass χ T d v e ≤ (Kp+Km)*J*T^38*(q:ℝ)^(ε/2) := by
    have hM : ∀ i, 0 < dual v i := fun i => pow_pos (by norm_num) _
    have hC : 0 < modulus v := pow_pos (by norm_num) _
    have hCp : modulus v ≤ (q:ℝ)^L := hscale v hv 6
    have ha := hadm v hv
    have hep : (q:ℝ)^η ≤ (q:ℝ)^ηp := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _)
    have hem : (q:ℝ)^η ≤ (q:ℝ)^ηm := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_right _ _)
    have hp' := hp q hq2 hq χ hχ T d hT hTq hd (primal v) e (dual v) (modulus v) hM hC hCp (fun i => hscale v hv _)
      (ha.1.trans (mul_le_mul_of_nonneg_left hep (sq_nonneg T))) (fun i => (ha.2 i).trans (mul_le_mul_of_nonneg_left hep (by positivity)))
      modulusWindow contDiff_modulusWindow support_modulusWindow J hJ.le hjets
    have hm' := hm q hq2 hq χ hχ T d hT hTq hd (primal v) e (dual v) (modulus v) hM hC hCp (fun i => hscale v hv _)
      (ha.1.trans (mul_le_mul_of_nonneg_left hem (sq_nonneg T))) (fun i => (ha.2 i).trans (mul_le_mul_of_nonneg_left hem (by positivity)))
      modulusWindow contDiff_modulusWindow support_modulusWindow J hJ.le hjets
    calc
      _ = ‖plusResidual χ T d (primal v) e (dual v) (modulus v) modulusWindow‖ / ((q:ℝ)*(modulus v)^2) +
        ‖minusResidual χ T d (primal v) e (dual v) (modulus v) modulusWindow‖ / ((q:ℝ)*(modulus v)^2) := by
          rw [mass,add_div]
      _ ≤ Kp*J*T^29*(q:ℝ)^(ε/2)+Km*J*T^38*(q:ℝ)^(ε/2) := add_le_add hp' hm'
      _ ≤ Kp*J*T^38*(q:ℝ)^(ε/2)+Km*J*T^38*(q:ℝ)^(ε/2) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ S, ∑ _e : Signs, (Kp+Km)*J*T^38*(q:ℝ)^(ε/2) := by
      apply Finset.sum_le_sum
      intro v hv
      exact Finset.sum_le_sum (fun e _ => hpoint v hv e)
    _ = (S.card:ℝ)*8*((Kp+Km)*J*T^38*(q:ℝ)^(ε/2)) := by simp [Signs]; ring
    _ ≤ (D*(q:ℝ)^(ε/2))*8*((Kp+Km)*J*T^38*(q:ℝ)^(ε/2)) := by
      gcongr
      exact hcount q hq1 S hscale
    _ = _ := by
      have he : (q:ℝ)^(ε/2)*(q:ℝ)^(ε/2) = (q:ℝ)^ε := by rw [← Real.rpow_add hq0]; congr 1; ring
      calc
        _ = (8*(Kp+Km)*J*D)*T^38*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.HeightFrequencyDyadic
