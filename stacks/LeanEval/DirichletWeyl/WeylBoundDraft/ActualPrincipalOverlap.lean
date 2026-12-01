module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalSmallPhaseParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPrincipalNonoscillatory
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalOverlapParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryRange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPrincipalOverlap
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualPrincipalNonoscillatory
open scoped ContDiff

/-- Both original principal coefficients on the enlarged nonseparated phase range.
The height exponent depends only on B, and all small parameters precede physical data. -/
theorem exists_bound (L : ℝ) (hL : 0 ≤ L) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) →
      (∏ i, M i)/C ≤ 36*T^B*(q:ℝ)^η →
      NormalizedMinusEstimate.volumeScale k ≤ (q:ℝ)^3*T^3*(q:ℝ)^η →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 5, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖plusPrincipal χ T d k e M C Ψ‖/((q:ℝ)*C^2) ≤ K*J*T^(20+2*B)*(q:ℝ)^ε ∧
      ‖minusPrincipal χ T d k e M C Ψ‖/((q:ℝ)*C^2) ≤ K*J*T^(20+2*B)*(q:ℝ)^ε := by
  let L' : ℝ := L+(B:ℝ)/2+3
  have hL' : 0 ≤ L' := by dsimp [L']; positivity
  obtain ⟨δ,η,ρ,hδ,hδ1,hη,hη1,hρ,hρ1,hbudget⟩ :=
    PrincipalSmallPhaseParameters.exists_parameters hL' hε 5
  obtain ⟨Dp,hDp,hplus⟩ := exists_plus_bound hδ hδ1 hρ
  obtain ⟨Dm,hDm,hminus⟩ := exists_minus_bound hδ hδ1 hρ
  refine ⟨η,(Dp+Dm)*(1296*(6^5*(1+2*π))),hη,hη1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hXup hμ hPup hVup Ψ hΨ hs J hJ hΨJ
  have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have hT0 : 0 < T := by linarith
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
  have hCQ' : C ≤ (q:ℝ)^L' := hCQ.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by dsimp [L']; have := Nat.cast_nonneg (α := ℝ) B; linarith))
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
  have hμabs : ∀ i, |frequencyScale k M C i| ≤ (q:ℝ)^η := by
    intro i
    rw [abs_of_pos (hμpos i)]
    exact hμ i
  have hprod : X^2*P ≤ (q:ℝ)^(3*η) := by
    rw [show X^2*P = ∏ i, frequencyScale k M C i from PhysicalPhaseParameters.frequency_product k M hC.ne']
    exact NonoscillatoryRange.product_frequency_le hq0 (fun i => (hμpos i).le) hμ
  have hWup : W ≤ (q:ℝ)^2*T^2*(q:ℝ)^η :=
    PrincipalSmallPhaseParameters.sqrt_volume_le hq1 hT hη.le hVup
  have hS_eq : S = C^2*P := by dsimp [S,P]; field_simp
  have hR : 1 ≤ 36*T^B := by
    have hTB : 1 ≤ T^B := one_le_pow₀ hT
    linarith
  have hSup : S ≤ (q:ℝ)^(2*L'+1) := by
    have h36 : (36:ℝ) ≤ (q:ℝ)^6 :=
      (by norm_num : (36:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) hq2r 6)
    have hTBq : T^B ≤ (q:ℝ)^B := pow_le_pow_left₀ hT0.le hTq B
    calc
      _ = C^2*P := hS_eq
      _ ≤ ((q:ℝ)^L)^2*(36*T^B*(q:ℝ)^η) := by gcongr
      _ ≤ ((q:ℝ)^L)^2*((q:ℝ)^6*(q:ℝ)^B*(q:ℝ)^η) := by gcongr
      _ = (q:ℝ)^(2*L+6+(B:ℝ)+η) := by
        rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast (q:ℝ) 6,
          ← Real.rpow_natCast (q:ℝ) B, ← Real.rpow_add hq0,
          ← Real.rpow_add hq0, ← Real.rpow_add hq0]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by dsimp [L']; linarith)
  have hT23 : T^2 ≤ T^3 := pow_le_pow_right₀ hT (by norm_num)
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
  have hHpup : Hp ≤ 6*T^3*(q:ℝ)^η := PrincipalSmallPhaseParameters.height_le hq1 hT hη.le hX3 hμabs
  have hHmup : Hm ≤ 6*T^3*(q:ℝ)^η := by
    simpa [Hm,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale,add_assoc] using
      PrincipalSmallPhaseParameters.height_le hq1 hT hη.le hXT3 hμabs
  have hscalar (D R U H : ℝ) (hD : 0 ≤ D) (hDK : D ≤ Dp+Dm) (hU : U ≤ T^3)
      (hH : 0 ≤ H) (hHup : H ≤ 6*T^3*(q:ℝ)^η)
      (hb : R ≤ D*J*W*X^(1-2*δ)*U*H^5*(S/(q:ℝ))^(1+ρ)*(q:ℝ)^ρ*(1+2*π*P)^(1/2:ℝ)) :
      R/((q:ℝ)*C^2) ≤ ((Dp+Dm)*(1296*(6^5*(1+2*π))))*J*T^(20+2*B)*(q:ℝ)^ε := by
    have hnum := PrincipalOverlapParameters.bound 5 hq1 hT hX hP.le hH hS.le hW hδ.le hη.le hρ.le
      hR hXlow hprod hPup hWup hHup hSup
    have hpow : (q:ℝ)^(2*L'*δ+((5:ℝ)+4)*η+(2*L'+1)*ρ) ≤ (q:ℝ)^ε :=
      Real.rpow_le_rpow_of_exponent_le hq1 hbudget
    calc
      _ ≤ (D*J*W*X^(1-2*δ)*U*H^5*(S/(q:ℝ))^(1+ρ)*(q:ℝ)^ρ*(1+2*π*P)^(1/2:ℝ))/((q:ℝ)*C^2) :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ = D*J*(W*X^(1-2*δ)*U*H^5*P*S^ρ*(1+2*π*P)^(1/2:ℝ)/(q:ℝ)^2) := by
        rw [hS_eq]
        exact PrincipalSmallPhaseParameters.normalized_identity hq0 hC hP W X U H D J δ ρ 5
      _ ≤ D*J*(W*X^(1-2*δ)*T^3*H^5*P*S^ρ*(1+2*π*P)^(1/2:ℝ)/(q:ℝ)^2) := by gcongr
      _ ≤ D*J*((36*T^B)^2*(6^5*(1+2*π)*T^20*(q:ℝ)^(2*L'*δ+((5:ℝ)+4)*η+(2*L'+1)*ρ))) :=
        mul_le_mul_of_nonneg_left hnum (mul_nonneg hD hJ)
      _ = D*J*(1296*(6^5*(1+2*π))*T^(20+2*B)*(q:ℝ)^(2*L'*δ+((5:ℝ)+4)*η+(2*L'+1)*ρ)) := by
        rw [show 20+2*B = 20+B*2 by omega, pow_add, pow_mul, mul_pow]
        ring
      _ ≤ (Dp+Dm)*J*(1296*(6^5*(1+2*π))*T^(20+2*B)*(q:ℝ)^ε) := by gcongr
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

end DirichletWeylBound.ActualPrincipalOverlap
