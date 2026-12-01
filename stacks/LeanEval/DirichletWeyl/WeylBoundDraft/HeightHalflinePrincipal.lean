module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualHalflinePrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightHalflineParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightOverlapParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyRange
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalSmallPhaseParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryRange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeightHalflinePrincipal
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualHalflinePrincipal ActualLargePhasePrincipal
open scoped ContDiff

/-- Both actual shifted principal coefficients have arbitrary conductor loss throughout
the polynomial modulus range, with seven true jets and a fixed height exponent 30.
The half-line shift and every small loss are chosen before the conductor. -/
theorem exists_bound (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ c η K : ℝ, 0 < c ∧ c < 1/2 ∧ 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → (∀ i, M i ≤ (q:ℝ)^L) → (q:ℝ)/2 ≤ C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η) →
      1 ≤ (∏ i, M i)/C →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 7, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖plusShifted χ T d k e M C c Ψ‖/((q:ℝ)*C^2) ≤ K*J*T^30*(q:ℝ)^ε ∧
      ‖minusShifted χ T d k e M C c Ψ‖/((q:ℝ)*C^2) ≤ K*J*T^30*(q:ℝ)^ε := by
  let L' := 2*L
  have hL' : 0 ≤ L' := by dsimp [L'];positivity
  obtain ⟨δ,α,η,ρ,hδ,hδ1,hα,hα2,hη,hη1,hρ,hρ1,hbudget⟩ :=
    HalflinePrincipalParameters.exists_parameters hL' hε 7
  let c := (1/2:ℝ)-α
  have hc : 0 < c := by dsimp [c]; linarith
  have hc2 : c < 1/2 := by dsimp [c]; linarith
  obtain ⟨Dp,hDp,hplus⟩ := exists_plus_bound hδ hδ1 hc hc2 hρ hρ1
  obtain ⟨Dm,hDm,hminus⟩ := exists_minus_bound hδ hδ1 hc hc2 hρ hρ1
  refine ⟨c,η,(Dp+Dm)*(4096*54^7*(1+2*π)^(1/2+ρ)),hc,hc2,hη,hη1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hMQ hClo hCQ hXup hμ hPone Ψ hΨ hs J hJ hΨJ
  have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have hT0 : 0 < T := by linarith
  have hC1 : 1 ≤ C := by linarith
  have hC : 0 < C := by linarith
  have hCQ' : C ≤ (q:ℝ)^L' := hCQ.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by dsimp [L'];linarith))
  let X := NormalizedMinusEstimate.argumentScale k C
  let P := (∏ i, M i)/C
  let S := C*(∏ i, M i)
  let W := Real.sqrt (NormalizedMinusEstimate.volumeScale k)
  let Hp := RescaledFourierProfileJets.height T X (frequencyScale k M C)
  let Hm := RescaledMinusFourierProfileJets.height T X (frequencyScale k M C)
  have hX : 0 < X := div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hP : 0 < P := div_pos (Finset.prod_pos (fun i _ => hM i)) hC
  have hS : 0 < S := mul_pos hC (Finset.prod_pos (fun i _ => hM i))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hN : ∀ i, 1 ≤ DyadicPoisson.scales k i := by
    intro i
    unfold DyadicPoisson.scales
    exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hV : 1 ≤ NormalizedMinusEstimate.volumeScale k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hN 0) (hN 1)) (hN 2)
  have hXlow : (q:ℝ)^(-L') ≤ X := by
    have hsqrt : 1 ≤ W := by simpa [W] using Real.sqrt_le_sqrt hV
    rw [Real.rpow_neg hq0.le]
    calc
      _ ≤ C⁻¹ := inv_anti₀ hC hCQ'
      _ ≤ X := by
        dsimp [X,NormalizedMinusEstimate.argumentScale]
        rw [le_div_iff₀ hC]
        simpa only [inv_mul_cancel₀ hC.ne'] using hsqrt
  have hμpos : ∀ i, 0 < frequencyScale k M C i := fun i =>
    div_pos (mul_pos (DyadicPoisson.scales_pos k i) (hM i)) hC
  have hμabs : ∀ i, |frequencyScale k M C i| ≤ 16*T^2*(q:ℝ)^η := by
    intro i
    rw [abs_of_pos (hμpos i)]
    exact hμ i
  have hprod : X^2*P ≤ 4096*T^6*(q:ℝ)^(3*η) := by
    rw [show X^2*P = ∏ i, frequencyScale k M C i from PhysicalPhaseParameters.frequency_product k M hC.ne']
    exact HeightFrequencyRange.product_frequency_le hq0 (fun i => (hμpos i).le) hμ
  have hWlow : 1 ≤ W := by simpa [W] using Real.sqrt_le_sqrt hV
  have hCX : C*X = W := by dsimp [X,W,NormalizedMinusEstimate.argumentScale]; field_simp
  have hS_eq : S = C^2*P := by dsimp [S,P]; field_simp
  have hPup : P ≤ (q:ℝ)^(2*L'+3) := by
    have hp : (∏ i, M i) ≤ (q:ℝ)^(3*L) :=
      NonoscillatoryRange.product_frequency_le hq0 (fun i => (hM i).le) hMQ
    calc
      _ ≤ ∏ i, M i := div_le_self (Finset.prod_nonneg (fun i _ => (hM i).le)) hC1
      _ ≤ (q:ℝ)^(3*L) := hp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by dsimp [L'];linarith)
  have hT23 : T^2 ≤ T^3 := by
    calc
      _ ≤ T^2*T := le_mul_of_one_le_right (sq_nonneg T) hT
      _ = _ := by ring
  have hX3 : X ≤ T^3*(q:ℝ)^η := hXup.trans (mul_le_mul_of_nonneg_right hT23 (by positivity))
  have hXT3 : X*T ≤ T^3*(q:ℝ)^η := by
    calc
      _ ≤ (T^2*(q:ℝ)^η)*T := mul_le_mul_of_nonneg_right hXup hT0.le
      _ = _ := by ring
  have hHp : 0 ≤ Hp := by
    have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [Hp,RescaledFourierProfileJets.height]
    linarith
  have hHm : 0 ≤ Hm := by
    have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [Hm,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]
    positivity
  have hHpup : Hp ≤ 54*T^3*(q:ℝ)^η := HeightOverlapParameters.height_le hq1 hT hη.le hX3 hμabs
  have hHmup : Hm ≤ 54*T^3*(q:ℝ)^η := by
    simpa [Hm,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale,add_assoc] using
      HeightOverlapParameters.height_le hq1 hT hη.le hXT3 hμabs
  have hscalar (D R U H : ℝ) (hD : 0 ≤ D) (hDK : D ≤ Dp+Dm) (hU : U ≤ T^3)
      (hH : 0 ≤ H) (hHup : H ≤ 54*T^3*(q:ℝ)^η)
      (hb : R ≤ D*J*W*X^(1-2*δ)*U*H^7*(S/(q:ℝ))^(1-c)*(q:ℝ)^(c+ρ)*(1+2*π*P)^(1/2+ρ:ℝ)) :
      R/((q:ℝ)*C^2) ≤ ((Dp+Dm)*(4096*54^7*(1+2*π)^(1/2+ρ)))*J*T^30*(q:ℝ)^ε := by
    have hnum := HeightHalflineParameters.normalized_bound 7 (P := P) hq1 hT hC hX hPone hH hδ.le hα.le hρ.le
      hXlow hCQ' hprod hPup hHup
    have hpow : (q:ℝ)^(2*L'*δ+((7:ℝ)+3)*η+(4*L'+3)*α+(2*L'+4)*ρ) ≤ (q:ℝ)^ε :=
      Real.rpow_le_rpow_of_exponent_le hq1 hbudget
    calc
      _ ≤ (D*J*W*X^(1-2*δ)*U*H^7*(S/(q:ℝ))^(1-c)*(q:ℝ)^(c+ρ)*(1+2*π*P)^(1/2+ρ:ℝ))/((q:ℝ)*C^2) :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ ≤ (D*J*W*X^(1-2*δ)*T^3*H^7*(S/(q:ℝ))^(1-c)*(q:ℝ)^(c+ρ)*(1+2*π*P)^(1/2+ρ:ℝ))/((q:ℝ)*C^2) := by gcongr
      _ = D*J*((W*X^(1-2*δ)*T^3*H^7*(S/(q:ℝ))^(1-c)*(q:ℝ)^(c+ρ)*(1+2*π*P)^(1/2+ρ:ℝ))/((q:ℝ)*C^2)) := by ring
      _ ≤ D*J*(4096*54^7*(1+2*π)^(1/2+ρ)*T^30*(q:ℝ)^(2*L'*δ+((7:ℝ)+3)*η+(4*L'+3)*α+(2*L'+4)*ρ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [hCX,← hS_eq,show 9+3*7=30 by norm_num,Nat.cast_ofNat,c] using hnum) (mul_nonneg hD hJ)
      _ ≤ (Dp+Dm)*J*(4096*54^7*(1+2*π)^(1/2+ρ)*T^30*(q:ℝ)^ε) := by gcongr
      _ = _ := by ring
  constructor
  · refine hscalar Dp _ (T^(1+2*δ)) Hp hDp.le (by linarith) ?_ hHp hHpup ?_
    · calc
        _ ≤ T^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
        _ = _ := Real.rpow_natCast T 3
    · exact hplus q hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ
  · refine hscalar Dm _ (T^3*FourierProfileMinusKernel.decay 1 T X) Hm hDm.le (by linarith) ?_ hHm hHmup ?_
    · have hdec : FourierProfileMinusKernel.decay 1 T X ≤ 1 := by
        change (1+X/(2*T))^(-(1:ℝ)) ≤ 1
        apply Real.rpow_le_one_of_one_le_of_nonpos
        · have hx : 0 ≤ X/(2*T) := by positivity
          linarith
        · norm_num
      simpa using mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ T^3)
    · convert hminus q hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ using 1
      dsimp [X,P,S,W,Hm]
      ring

end DirichletWeylBound.HeightHalflinePrincipal
