module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHGaussianNormalized
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhShellIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhTransverseRetained
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhHGeometry
open ProductMellin HOctantPoisson AdmissibleShortHGaussianGeometry

/-- The original Boolean MINUS cubic phase is the positive cubic compensation. -/
lemma phase_eq {σ : ℝ}(hσ : σ^2=1)(q : ℕ)(n : DyadicSeries.Scale)(e : Signs)(x : Space 4) :
    JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign true e) x=
      TriplePhaseStationaryIntegral.cubicFactor σ (height q n x) (parameters σ n e x) := by
  rw [height,parameters,TriplePhaseStationaryPhysical.cubicFactor_eq hσ]
  unfold JointModulusMellin.cubicPhase AdmissibleShortHProfile.phaseSign HActualMellin.phaseSign AdmissibleShortHGaussianGeometry.frequency
  simp only [ite_true]
  congr 1
  push_cast
  ring

lemma theta_shell {σ X r w : ℝ}(hσ : σ^2=1)(hX : 0<X)(hr : 0<r)(hw : 1/2≤w)(a : Fin 3→ℝ) :
    AdmissibleShortSinhPartition.theta σ X (fun i=>σ*X*(r*a i)) (r*w)=
      (StationaryFrequencyCutoff.theta (AdmissibleShortSinhResidualPhase.moving (fun i=>r*a i) (r*w)):ℂ) := by
  unfold AdmissibleShortSinhPartition.theta
  congr 2
  funext i
  change σ*(σ*X*(r*a i))/(X*Real.sinh (r*w))=r*a i/Real.sinh (r*w)
  have hv : 0<r*w := mul_pos hr (by linarith only [hw])
  field_simp [(Real.sinh_pos_iff.mpr hv).ne']
  rw [hσ,one_mul]

/-- The unchanged original nearzero cutoff becomes exactly the moving shell cutoff. -/
lemma cutoff_shell (X r R w : ℝ) :
    SinhShellCutoff.window w*(1-AdmissibleShortSinhPartition.nearCutoff X R (r*w))=
      SinhShellCutoff.cutoff (R/(X*r)) w := by
  unfold SinhShellCutoff.cutoff AdmissibleShortSinhPartition.nearCutoff
  congr 2
  congr 1
  simp only [div_eq_mul_inv,inv_inv,mul_inv_rev]
  ring

/-- A literal positive dyadic shell of the original retained MINUS term equals both corrected
Gaussian carriers, with its original nearzero cutoff and positive cubic compensation. -/
theorem retained_shell {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X r σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(hr : 0<r)(hσ : σ^2=1)
    (R : ℝ)(a : Fin 3→ℝ)(w : ℝ) :
    SinhShellCutoff.window w*(TriplePhaseStationaryIntegral.cubicFactor σ X (fun i=>r*a i)*
      AdmissibleShortSinhPartition.retained χ T Δ Y₁ Y₂ σ X R (fun i=>σ*X*(r*a i)) (r*w))=
      SinhResidualPhase.factor (X*σ*((r*a 0)*(r*a 1)*(r*a 2))) (r*w)*
        (ShortPacketIdentity.centerPhase (-1) T (r*w)*
          AdmissibleShortSinhRetainedJets.retained χ 0 0 0 σ (-1) T Δ T Y₁ Y₂ (X*r) r (R/(X*r)) a w+
         ShortPacketIdentity.centerPhase (-1) (-T) (r*w)*
          AdmissibleShortSinhRetainedJets.retained χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂ (X*r) r (R/(X*r)) a w) := by
  by_cases hw : w∈Icc (1/2:ℝ) 2
  · have he := AdmissibleShortSinhShellIdentity.compensated_two_packets χ hΔ hDT hY₁ hY₂ hX hr hw.1 σ a
    rw [AdmissibleShortSinhPartition.retained,theta_shell hσ hX hr hw.1]
    unfold AdmissibleShortSinhPartition.original
    unfold AdmissibleShortSinhRetainedJets.retained
    rw [AdmissibleShortSinhShellPhysical.physical_eq χ 0 0 0 σ (-1) T Δ T Y₁ Y₂ X r w a hr.ne' hw.1,
      AdmissibleShortSinhShellPhysical.physical_eq χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂ X r w a hr.ne' hw.1,
      ←cutoff_shell]
    linear_combination SinhShellCutoff.window w*(1-AdmissibleShortSinhPartition.nearCutoff X R (r*w))*he
  · have hz : SinhShellCutoff.window w=0 := by
      by_contra hn
      exact hw (SinhShellCutoff.support_window hn)
    simp only [hz,zero_mul,AdmissibleShortSinhRetainedJets.retained,SinhShellCutoff.cutoff,mul_zero,add_zero]

end DirichletWeylBound.AdmissibleShortSinhHGeometry
