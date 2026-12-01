module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualLargePhaseSeparated
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalSmallPhaseParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.SeparatedResidueParameters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSeparatedResidueLoss
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualPrincipalNonoscillatory ActualLargePhasePrincipal
open LargePhasePrincipalResidues PrincipalResidueStrata
open scoped ContDiff

/-- The sixteen residue scale products are controlled by actual normalized frequency bounds. -/
theorem envelope_bound {q : ℕ} {L C η c : ℝ} {k : DyadicSeries.Scale} {M : Fin 3 → ℝ}
    (hq : 1 ≤ (q:ℝ)) (hL : 0 ≤ L) (hC : 0 < C) (hCQ : C ≤ (q:ℝ)^L)
    (hM : ∀ i, 0 < M i) (hη : η ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hμ : ∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) :
    scaleEnvelope (physicalScales q M C) c ≤ 16*(q:ℝ)^(4*L+4) := by
  have hq0 : (0:ℝ) < q := by linarith
  have hqp : (q:ℝ)^η ≤ q := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq hη
  have hscale : ∀ i, physicalScales q M C i ≤ (q:ℝ)^(L+1) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change C/(q:ℝ) ≤ _
      exact (div_le_self hC.le hq).trans (hCQ.trans
        (Real.rpow_le_rpow_of_exponent_le hq (by linarith)))
    · simp only [physicalScales, Fin.lastCases_castSucc]
      have hN : 1 ≤ DyadicPoisson.scales k j := by
        unfold DyadicPoisson.scales
        exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      have hprod : DyadicPoisson.scales k j*M j ≤ (q:ℝ)*C :=
        (div_le_iff₀ hC).mp ((hμ j).trans hqp)
      calc
        _ ≤ DyadicPoisson.scales k j*M j := le_mul_of_one_le_left (hM j).le hN
        _ ≤ (q:ℝ)*C := hprod
        _ ≤ (q:ℝ)*(q:ℝ)^L := mul_le_mul_of_nonneg_left hCQ hq0.le
        _ = _ := by rw [Real.rpow_add hq0,Real.rpow_one]; ring
  have hpos : ∀ i, 0 < physicalScales q M C i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact div_pos hC hq0
    · simpa only [physicalScales, Fin.lastCases_castSucc] using hM j
  have hbase : 1 ≤ (q:ℝ)^(L+1) := Real.one_le_rpow hq (by linarith)
  have hterm (S : Finset (Fin 4)) (i : Fin 4) :
      (physicalScales q M C i)^(realParts S (fun _ => 1-c) i) ≤ (q:ℝ)^(L+1) := by
    apply SeparatedResidueParameters.fractional_power (hpos i).le hbase (hscale i)
    · unfold realParts; split <;> linarith
    · unfold realParts; split <;> linarith
  calc
    _ ≤ ∑ _S : Finset (Fin 4), ((q:ℝ)^(L+1))^4 := by
      apply Finset.sum_le_sum
      intro S _
      calc
        _ ≤ ∏ _i : Fin 4, (q:ℝ)^(L+1) :=
          Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hpos i).le _) (fun i _ => hterm S i)
        _ = _ := by simp
    _ = 16*((q:ℝ)^(L+1))^4 := by simp
    _ = _ := by rw [← Real.rpow_mul_natCast hq0.le]; congr 2; push_cast; ring

/-- In the conductor-separated range, all fifteen nonempty residues have a uniform normalized bound.
The actual shifted integral is retained explicitly on the left. -/
theorem exists_bound (L : ℝ) (hL : 0 ≤ L) {κ c : ℝ} (hκ : 0 < κ)
    (hc : 0 < c) (hc1 : c < 1/2) :
    ∃ A : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C η : ℝ),
      (∀ i, 0 < M i) → (q:ℝ)/2 ≤ C → C ≤ (q:ℝ)^L → 0 ≤ η → η ≤ 1 →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) →
      NormalizedMinusEstimate.volumeScale k ≤ (q:ℝ)^3*T^3*(q:ℝ)^η →
      (q:ℝ)^κ ≤ 2*π*((∏ i, M i)/C) →
      (RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C)
        (frequencyScale k M C))^2 ≤ 2*π*((∏ i, M i)/C) →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ j ≤ 2*A+15, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖plusPrincipal χ T d k e M C Ψ - plusShifted χ T d k e M C c Ψ‖/((q:ℝ)*C^2) ≤ K*J ∧
      ‖minusPrincipal χ T d k e M C Ψ - minusShifted χ T d k e M C c Ψ‖/((q:ℝ)*C^2) ≤ K*J := by
  obtain ⟨A,hA⟩ := SeparatedResidueParameters.exists_order L hκ
  obtain ⟨D,hD,hb⟩ := ActualLargePhaseSeparated.exists_separated_bound A
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<1/2) hc hc1 (by norm_num : (0:ℝ)<1)
  refine ⟨A,D*(16*6^15),by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C η hM hClo hCQ hη hη1 hXup hμ hVup hphase hsep Ψ hΨ hs J hJ hΨJ
  have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have hC1 : 1 ≤ C := by linarith
  have hC : 0 < C := by linarith
  have hT0 : 0 < T := by linarith
  have hpow : (q:ℝ)^η ≤ q := by simpa using Real.rpow_le_rpow_of_exponent_le hq1 hη1
  let X := NormalizedMinusEstimate.argumentScale k C
  let W := Real.sqrt (NormalizedMinusEstimate.volumeScale k)
  let H := RescaledMinusFourierProfileJets.height T X (frequencyScale k M C)
  let E := scaleEnvelope (physicalScales q M C) c
  let R := 2*π*((∏ i, M i)/C)
  have hX : 0 < X := div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hWup : W ≤ (q:ℝ)^5 := by
    calc
      _ ≤ (q:ℝ)^2*T^2*(q:ℝ)^η := PrincipalSmallPhaseParameters.sqrt_volume_le hq1 hT hη hVup
      _ ≤ (q:ℝ)^2*(q:ℝ)^2*(q:ℝ) := by gcongr
      _ = _ := by ring
  have hXW : X ≤ W := div_le_self hW hC1
  have hXpoly : X ≤ (q:ℝ)^5 := hXW.trans hWup
  have hμabs : ∀ i, |frequencyScale k M C i| ≤ (q:ℝ)^η := by
    intro i
    have hpos : 0 < frequencyScale k M C i := div_pos (mul_pos (DyadicPoisson.scales_pos k i) (hM i)) hC
    rw [abs_of_pos hpos]
    exact hμ i
  have hXT : X*T ≤ T^3*(q:ℝ)^η := by
    calc
      _ ≤ (T^2*(q:ℝ)^η)*T := mul_le_mul_of_nonneg_right hXup hT0.le
      _ = _ := by ring
  have hH : 0 ≤ H := by
    have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [H,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]
    positivity
  have hHup : H ≤ 6*(q:ℝ)^4 := by
    have hh : H ≤ 6*T^3*(q:ℝ)^η := by
      simpa [H,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale,add_assoc] using
        PrincipalSmallPhaseParameters.height_le hq1 hT hη hXT hμabs
    calc
      _ ≤ 6*T^3*(q:ℝ)^η := hh
      _ ≤ 6*(q:ℝ)^3*(q:ℝ) := by gcongr
      _ = _ := by ring
  have hE : 0 ≤ E := (scaleEnvelope_pos (physicalScales_pos hM hC) c).le
  have hEup : E ≤ 16*(q:ℝ)^(4*L+4) := envelope_bound hq1 hL hC hCQ hM hη1 hc.le (by linarith) hμ
  have hcoef := SeparatedResidueParameters.coefficient_bound hq1 hW hX.le hT0.le hH hE
    hWup hXpoly hTq hHup hEup (by linarith : c ≤ 1)
  have hR1 : 1 ≤ R := (Real.one_le_rpow hq1 hκ.le).trans hphase
  have hR : 0 < R := by linarith
  have hden : 1 ≤ (q:ℝ)*C^2 := one_le_mul_of_one_le_of_one_le hq1 (one_le_pow₀ hC1)
  obtain ⟨hp,hm⟩ := hb q hq χ hχ T d hT hd k e M C hM hC hR1 hsep Ψ hΨ hs J hJ hΨJ
  have hcommon (z : ℝ) (hz : 0 ≤ z)
      (hbz : R^A*z ≤ D*J*W*X^(1-2*(1/4:ℝ))*T^3*H^15*E*(q:ℝ)^(c+1)) :
      z/((q:ℝ)*C^2) ≤ D*(16*6^15)*J := by
    have hbz' : R^A*z ≤ D*J*(16*6^15*(q:ℝ)^(4*L+79)) := by
      calc
        _ ≤ D*J*W*X^(1/2:ℝ)*T^3*H^15*E*(q:ℝ)^(c+1) := by convert hbz using 1; norm_num
        _ = D*J*(W*X^(1/2:ℝ)*T^3*H^15*E*(q:ℝ)^(c+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcoef (mul_nonneg hD.le hJ)
    convert SeparatedResidueParameters.normalized_bound A hq1 hR hD.le hJ hz hden hphase hA hbz' using 1; ring
  exact ⟨hcommon _ (norm_nonneg _) hp, hcommon _ (norm_nonneg _) hm⟩

end DirichletWeylBound.ActualSeparatedResidueLoss
