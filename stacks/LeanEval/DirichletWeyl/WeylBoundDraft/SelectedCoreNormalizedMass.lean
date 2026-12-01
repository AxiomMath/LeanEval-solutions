module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreHalfCancellation
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreScaleBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreNormalizedMass
open Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized

def parameterProduct (σ : ℝ) (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs)
    (k : Index 4) : ℝ :=
  stationary σ v.2 e (scales k) 0*stationary σ v.2 e (scales k) 1*
    stationary σ v.2 e (scales k) 2

/-- Exact cancellation of conductor and original spatial volume at the half-contour. -/
lemma half_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ σ : ℝ}
    (hT : 0<T) (hΔ : 0≤Δ) (hσ : σ^2=1) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : Index 4)
    (ha : ∀i,0<stationary σ v.2 e (scales k) i) :
    ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
      (center q v.2 (scales k))^(-3/2:ℝ)/T*Real.sqrt (∏i,scales k i)*(q:ℝ)^(3/2:ℝ)=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10/Real.pi*
        Real.sqrt (parameterProduct σ v e k) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hX := center_pos q v.2 (scales k) (scales_pos k)
  have hp : 0≤parameterProduct σ v e k := mul_nonneg (mul_nonneg (ha 0).le (ha 1).le) (ha 2).le
  have hc := SelectedCoreHalfCancellation.scalar hq hX (scales_pos k 3) hp
    (SelectedCoreAmplitude.center_mul (q:=q) v.2 (scales k) (scales_pos k 3)).symm
    (SelectedCoreStationary.product_eq (q:=q) hσ v.2 e (scales k) (scales_pos k) ha)
  rw [SelectedCoreAmplitude.amplitude_norm χ hT.le hΔ v (scales k) (scales_pos k 3)]
  calc
    _ = (‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10/Real.pi)*
      (TriplePhaseStationaryDyadic.heightScale v.2/((q:ℝ)^3*(scales k 3)^2)*
        Real.sqrt (∏i,scales k i)*(center q v.2 (scales k))^(-3/2:ℝ)*(q:ℝ)^(3/2:ℝ)) := by
      field_simp [hT.ne',hq.ne',(scales_pos k 3).ne',Real.pi_ne_zero]
    _ = _ := by rw [hc]

/-- Exact full scalar normalization on a genuinely shifted real contour. Only the small
power of P*q*U remains, besides Delta^10 U and the literal harmonic coefficient. -/
lemma shifted_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ σ : ℝ}
    (hT : 0<T) (hΔ : 0≤Δ) (hσ : σ^2=1) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : Index 4)
    (ha : ∀i,0<stationary σ v.2 e (scales k) i) (η : ℝ) :
    ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
      (center q v.2 (scales k))^(-3/2:ℝ)/T*(∏i,scales k i^(1/2+η))*
        (q:ℝ)^(3/2+η)*(T^2/center q v.2 (scales k))^(1+η)=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^10/Real.pi*
        Real.sqrt (parameterProduct σ v e k)*(T^2/center q v.2 (scales k))*
        ((∏i,scales k i)*(q:ℝ)*(T^2/center q v.2 (scales k)))^η := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hP : 0<(∏i,scales k i) := Finset.prod_pos (fun i _=>scales_pos k i)
  have hU : 0<T^2/center q v.2 (scales k) := div_pos (sq_pos_of_pos hT) (center_pos q v.2 _ (scales_pos k))
  rw [SelectedCoreHalfCancellation.product_shift (scales k) (scales_pos k),
    Real.rpow_add hq,Real.rpow_add hU,Real.rpow_one]
  calc
    _ = (‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*Δ^9*
      (center q v.2 (scales k))^(-3/2:ℝ)/T*Real.sqrt (∏i,scales k i)*(q:ℝ)^(3/2:ℝ))*
      (T^2/center q v.2 (scales k))*
      ((∏i,scales k i)*(q:ℝ)*(T^2/center q v.2 (scales k)))^η := by
      rw [Real.mul_rpow (mul_pos hP hq).le hU.le,Real.mul_rpow hP.le hq.le]
      ring
    _ = _ := by rw [half_mass χ hT hΔ hσ v e k ha]

end DirichletWeylBound.SelectedCoreNormalizedMass
