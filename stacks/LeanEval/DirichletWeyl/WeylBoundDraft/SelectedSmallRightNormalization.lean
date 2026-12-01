module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallRightScalar
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreNormalizedMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallRightNormalization
open Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized SelectedCoreNormalizedMass

/-- Actual amplitude on the original right line, with its physical modulus and outer coefficient. -/
lemma right_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ σ : ℝ}
    (hT : 0<T) (hΔ : 0≤Δ) (hσ : σ^2=1) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : Index 4) (c : ℝ)
    (ha : ∀i,0<stationary σ v.2 e (scales k) i) :
    Δ^20*(∏i,scales k i^(1+c))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*
      (center q v.2 (scales k))^(-3/2:ℝ)/T=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^21/Real.pi*
        parameterProduct σ v e k*Real.sqrt (TriplePhaseStationaryDyadic.heightScale v.2*scales k 3)/
        (q:ℝ)^(3/2:ℝ)*(∏i,scales k i)^c := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hX := center_pos q v.2 (scales k) (scales_pos k)
  have hP : (∏i,scales k i)=parameterProduct σ v e k*
      TriplePhaseStationaryDyadic.heightScale v.2*scales k 3 := by
    have hs := SelectedCoreStationary.spatial_product hσ v.2 e (scales k) (scales_pos k) ha
    calc
      _ = (scales k 0*scales k 1*scales k 2)*scales k 3 := by simp [Fin.prod_univ_succ];ring
      _ = _ := by rw [hs];rfl
  have hc := SelectedSmallRightScalar.scalar hq hX (scales_pos k 3)
    (SelectedCoreAmplitude.center_mul (q:=q) v.2 (scales k) (scales_pos k 3)).symm hP
  rw [SelectedSmallRightScalar.product_right (scales k) (scales_pos k),
    SelectedCoreAmplitude.amplitude_norm χ hT.le hΔ v (scales k) (scales_pos k 3)]
  calc
    _ = (‖AdmissibleShortHFullFamily.coefficient q v‖*Δ^21/Real.pi)*
      (TriplePhaseStationaryDyadic.heightScale v.2/((q:ℝ)^3*(scales k 3)^2)*
        (∏i,scales k i)*(center q v.2 (scales k))^(-3/2:ℝ))*(∏i,scales k i)^c := by
      field_simp [hT.ne',hq.ne',(scales_pos k 3).ne',Real.pi_ne_zero]
    _ = _ := by rw [hc];ring

end DirichletWeylBound.SelectedSmallRightNormalization
