module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhHChart
open ProductMellin HOctantPoisson AdmissibleShortHGaussianGeometry AdmissibleShortHGaussianNormalized

def shellParameters (σ : ℝ)(n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ)(r : ℝ) : Fin 3→ℝ :=
  fun i=>stationary σ n e L i/r

def phaseScale (q : ℕ)(n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ)(σ : ℝ) : ℝ :=
  center q n L*(stationary σ n e L 0*stationary σ n e L 1*stationary σ n e L 2)

lemma parameters_shell (σ : ℝ)(n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ)
    {r : ℝ}(hr : r≠0)(z : Space 4) :
    parameters σ n e (BroadLogCutoffFamily.point L z)=
      (fun i=>r*GaussianTransverseChart.scaled (shellParameters σ n e L r) z i) := by
  rw [parameters_point]
  funext i
  simp only [GaussianTransverseChart.scaled,shellParameters,expPoint]
  field_simp

lemma height_shell (q : ℕ)[NeZero q](n : DyadicSeries.Scale)(L : Fin 4→ℝ)(hL : ∀i,0<L i)
    {r : ℝ}(hr : 0<r)(z : Space 4) :
    height q n (BroadLogCutoffFamily.point L z)*r=Real.exp (Real.log (center q n L*r)+z 3) := by
  rw [height_point,Real.exp_add,Real.exp_log (mul_pos (center_pos q n L hL) hr)]
  simp only [expPoint,Real.exp_neg]
  field_simp

/-- The genuine original compensated H shell at the physical logarithmic point is exactly
its two original transverse shell carriers. The radius and original R cutoff are unchanged. -/
theorem retained_point {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ σ r R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hσ : σ^2=1)(hr : 0<r)(hR : 0<R)
    (n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ)(hL : ∀i,0<L i)(z : Space 4)(w : ℝ) :
    SinhShellCutoff.window w*(JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign true e)
      (BroadLogCutoffFamily.point L z)*AdmissibleShortSinhPartition.retained χ T Δ Y₁ Y₂ σ
        (height q n (BroadLogCutoffFamily.point L z)) R
        (fun i=>AdmissibleShortHGaussianGeometry.frequency e (BroadLogCutoffFamily.point L z) i*
          DyadicPoisson.scales n i/((q:ℝ)*BroadLogCutoffFamily.point L z 3)) (r*w))=
      SinhResidualPhase.factor (σ*phaseScale q n e L σ*CubicPhaseMellin.ratio (expPoint z)) (r*w)*
        (ShortPacketIdentity.centerPhase (-1) T (r*w)*
          AdmissibleShortSinhTransverseRetained.retained χ 0 0 0 σ (-1) T Δ T Y₁ Y₂
            (Real.log (center q n L*r)) r R (shellParameters σ n e L r) (z,w)+
         ShortPacketIdentity.centerPhase (-1) (-T) (r*w)*
          AdmissibleShortSinhTransverseRetained.retained χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂
            (Real.log (center q n L*r)) r R (shellParameters σ n e L r) (z,w)) := by
  let x := BroadLogCutoffFamily.point L z
  have hx : x∈positive := point_positive L hL z
  have hp := parameters_shell σ n e L hr.ne' z
  have hf := scaled_frequency hσ q n e hx
  rw [hp] at hf
  rw [AdmissibleShortSinhHGeometry.phase_eq hσ,←hf,hp]
  rw [AdmissibleShortSinhHGeometry.retained_shell χ hΔ hDT hY₁ hY₂ (AdmissibleShortHGaussianGeometry.height_pos q n hx) hr hσ]
  have hphase : height q n x*σ*
      ((r*GaussianTransverseChart.scaled (shellParameters σ n e L r) z 0)*
       (r*GaussianTransverseChart.scaled (shellParameters σ n e L r) z 1)*
       (r*GaussianTransverseChart.scaled (shellParameters σ n e L r) z 2))=
        σ*phaseScale q n e L σ*CubicPhaseMellin.ratio (expPoint z) := by
    rw [←congrFun hp 0,←congrFun hp 1,←congrFun hp 2]
    exact (residual_point q n e L σ z).trans (by unfold phaseScale;ring)
  rw [hphase,AdmissibleShortSinhTransverseRetained.original χ 0 0 0 σ (-1) T Δ T Y₁ Y₂ _ r hR,
    AdmissibleShortSinhTransverseRetained.original χ 0 0 0 σ (-1) T Δ (-T) Y₁ Y₂ _ r hR,←height_shell q n L hL hr]

end DirichletWeylBound.AdmissibleShortSinhHChart
