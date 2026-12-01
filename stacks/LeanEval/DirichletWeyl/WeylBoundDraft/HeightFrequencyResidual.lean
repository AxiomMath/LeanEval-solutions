module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualNonoscillatoryBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusNearBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusNonoscillatoryLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyRange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeightFrequencyResidual
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile RescaledFourierProfileJets ActualNonoscillatoryBound
open ActualMinusNonoscillatoryBound (minusResidual)
open ActualMinusNonoscillatoryLoss (height_le coefficient_le)
open scoped ContDiff

/-- On the genuine nonoscillatory physical range, the normalized sampled residual
has an arbitrary conductor loss and the fixed height exponent twenty-nine.
The exact principal contribution is retained in plusResidual. -/
theorem exists_plus_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L → (∀ i,M i≤(q:ℝ)^L) →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η) →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 7, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖plusResidual χ T d k e M C Ψ‖/((q:ℝ)*C^2) ≤ K*J*T^29*(q:ℝ)^ε := by
  obtain ⟨δ,η₀,ε₀,hδ,hδ1,hη₀,hε₀,hε₀1,hbudget⟩ :=
    HeightFrequencyNormalization.exists_parameters L (6*L+1) hL (by positivity) 7 hε
  obtain ⟨D,hD,hb⟩ := exists_normalized_bound hA hprime hδ hδ1 hε₀ hε₀1
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  refine ⟨η,D*(2*4096^2*54^7),hη,min_le_right _ _,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hMq hXup hμ Ψ hΨ hs J hJ hΨJ
  have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  let X := NormalizedMinusEstimate.argumentScale k C
  let P := (∏ i, M i)/C
  let S := C*(∏ i, M i)
  let H := height T X (frequencyScale k M C)
  have hX : 0 < X := div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hP : 0 < P := div_pos (Finset.prod_pos (fun i _ => hM i)) hC
  have hS : 0 < S := mul_pos hC (Finset.prod_pos (fun i _ => hM i))
  have hN : ∀ i, 1 ≤ DyadicPoisson.scales k i := by
    intro i
    unfold DyadicPoisson.scales
    exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hV : 1 ≤ NormalizedMinusEstimate.volumeScale k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hN 0) (hN 1)) (hN 2)
  have hXlow : (q:ℝ)^(-L) ≤ X := by
    have hsqrt : 1 ≤ Real.sqrt (NormalizedMinusEstimate.volumeScale k) := by
      simpa using Real.sqrt_le_sqrt hV
    rw [Real.rpow_neg hq0.le]
    calc
      _ ≤ C⁻¹ := inv_anti₀ hC hCQ
      _ ≤ X := by
        dsimp [X,NormalizedMinusEstimate.argumentScale]
        rw [le_div_iff₀ hC]
        simpa only [inv_mul_cancel₀ hC.ne'] using hsqrt
  have hμpos : ∀ i, 0 < frequencyScale k M C i := fun i =>
    div_pos (mul_pos (DyadicPoisson.scales_pos k i) (hM i)) hC
  have hηle : (q:ℝ)^η ≤ (q:ℝ)^η₀ := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _)
  have hμ₀ : ∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η₀ := fun i =>
    (hμ i).trans (mul_le_mul_of_nonneg_left hηle (by positivity))
  have hXup₀ : X ≤ T^2*(q:ℝ)^η₀ := hXup.trans (mul_le_mul_of_nonneg_left hηle (sq_nonneg T))
  have hprod : X^2*P ≤ 4096*T^6*(q:ℝ)^(3*η₀) := by
    rw [show X^2*P = ∏ i, frequencyScale k M C i from PhysicalPhaseParameters.frequency_product k M hC.ne']
    exact HeightFrequencyRange.product_frequency_le hq0 (fun i => (hμpos i).le) hμ₀
  have hH : 0 ≤ H := by
    have hs : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [H,height]
    linarith
  have hHup : H ≤ 54*T^2*(q:ℝ)^η₀ := HeightFrequencyRange.height_le hq1 hT hη₀.le hXup₀
    (fun i => by rw [abs_of_pos (hμpos i)]; exact hμ₀ i)
  have hSup : S*(1+P) ≤ (q:ℝ)^(6*L+1) :=
    HeightFrequencyRange.scale_product_le hq2r hC hL hCQ (fun i => (hM i).le) hMq
  have hnum := hbudget (q:ℝ) T X P H S hq1 hT hTq hX hP.le hH hS.le hXlow hXup₀ hprod hHup hSup
  have h := hb q hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ
  apply h.trans
  have hh := mul_le_mul_of_nonneg_left hnum (mul_nonneg hD.le hJ)
  convert hh using 1
  ring

/-- On the genuine nonoscillatory physical range, the normalized sampled residual
has an arbitrary conductor loss and the fixed height exponent thirty-eight.
The exact principal contribution is retained in minusResidual. -/
theorem exists_minus_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L → (∀ i,M i≤(q:ℝ)^L) →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η) →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 7, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖minusResidual χ T d k e M C Ψ‖/((q:ℝ)*C^2) ≤ K*J*T^38*(q:ℝ)^ε := by
  obtain ⟨δ,η₀,ε₀,hδ,hδ1,hη₀,hε₀,hε₀1,hbudget⟩ :=
    HeightFrequencyNormalization.exists_parameters L (6*L+1) hL (by positivity) 7 hε
  obtain ⟨D,hD,hb⟩ := ActualMinusNearBound.exists_normalized_bound hA hprime hδ hδ1 (Adec := 1) (by norm_num) hε₀ hε₀1
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  refine ⟨η,D*(2*4096^2*54^7),hη,min_le_right _ _,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hMq hXup hμ Ψ hΨ hs J hJ hΨJ
  have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  let X := NormalizedMinusEstimate.argumentScale k C
  let P := (∏ i, M i)/C
  let S := C*(∏ i, M i)
  let H := 1+T+X+∑ i : Fin 3, |frequencyScale k M C i|
  have hX : 0 < X := div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hP : 0 < P := div_pos (Finset.prod_pos (fun i _ => hM i)) hC
  have hS : 0 < S := mul_pos hC (Finset.prod_pos (fun i _ => hM i))
  have hN : ∀ i, 1 ≤ DyadicPoisson.scales k i := by
    intro i
    unfold DyadicPoisson.scales
    exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hV : 1 ≤ NormalizedMinusEstimate.volumeScale k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hN 0) (hN 1)) (hN 2)
  have hXlow : (q:ℝ)^(-L) ≤ X := by
    have hsqrt : 1 ≤ Real.sqrt (NormalizedMinusEstimate.volumeScale k) := by
      simpa using Real.sqrt_le_sqrt hV
    rw [Real.rpow_neg hq0.le]
    calc
      _ ≤ C⁻¹ := inv_anti₀ hC hCQ
      _ ≤ X := by
        dsimp [X,NormalizedMinusEstimate.argumentScale]
        rw [le_div_iff₀ hC]
        simpa only [inv_mul_cancel₀ hC.ne'] using hsqrt
  have hμpos : ∀ i, 0 < frequencyScale k M C i := fun i =>
    div_pos (mul_pos (DyadicPoisson.scales_pos k i) (hM i)) hC
  have hηle : (q:ℝ)^η ≤ (q:ℝ)^η₀ := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _)
  have hμ₀ : ∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η₀ := fun i =>
    (hμ i).trans (mul_le_mul_of_nonneg_left hηle (by positivity))
  have hXup₀ : X ≤ T^2*(q:ℝ)^η₀ := hXup.trans (mul_le_mul_of_nonneg_left hηle (sq_nonneg T))
  have hprod : X^2*P ≤ 4096*T^6*(q:ℝ)^(3*η₀) := by
    rw [show X^2*P = ∏ i, frequencyScale k M C i from PhysicalPhaseParameters.frequency_product k M hC.ne']
    exact HeightFrequencyRange.product_frequency_le hq0 (fun i => (hμpos i).le) hμ₀
  have hH : 0 ≤ H := by
    have hs : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [H]
    linarith
  have hHup : H ≤ 54*T^2*(q:ℝ)^η₀ := HeightFrequencyRange.height_le hq1 hT hη₀.le hXup₀
    (fun i => by rw [abs_of_pos (hμpos i)]; exact hμ₀ i)
  have hSup : S*(1+P) ≤ (q:ℝ)^(6*L+1) :=
    HeightFrequencyRange.scale_product_le hq2r hC hL hCQ (fun i => (hM i).le) hMq
  have hnum := hbudget (q:ℝ) T X P H S hq1 hT hTq hX hP.le hH hS.le hXlow hXup₀ hprod hHup hSup
  have h := hb q hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ
  have hm0 : 0 ≤ RescaledMinusFourierProfileJets.height T X (frequencyScale k M C) := by
    have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]
    positivity
  have hcoef := coefficient_le (e := ε₀) hT hX hP.le hS.le hH hm0 hδ.le
    (height_le hT (frequencyScale k M C))
  calc
    _ ≤ D*J*(T^3*X^(2-2*δ)*FourierProfileMinusKernel.decay 1 T X*Real.sqrt P*Real.sqrt (1+P)*
      (RescaledMinusFourierProfileJets.height T X (frequencyScale k M C))^7*S^ε₀*(1+P)^ε₀) := h
    _ ≤ D*J*(T^9*(T^(1+2*δ)*X^(2-2*δ)*Real.sqrt P*Real.sqrt (1+P)*H^7*S^ε₀*(1+P)^ε₀)) :=
      mul_le_mul_of_nonneg_left hcoef (mul_nonneg hD.le hJ)
    _ ≤ D*J*(T^9*(2*4096^2*54^7*T^(15+2*7)*(q:ℝ)^ε)) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.HeightFrequencyResidual
