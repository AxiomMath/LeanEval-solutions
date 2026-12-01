module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHGaussianNormalized
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadUniformLogProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRemainder
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialComplementPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHProfile
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson DyadicRescale
open scoped ContDiff
open AdmissibleShortHGaussianGeometry AdmissibleShortHGaussianNormalized

/-- Exact original prefactor, including d-coprimality, character sign, spatial Jacobian,
modulus square, and both short-height factors. -/
def amplitude {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(v : DyadicTailSummation.Index)
    (L : Fin 4→ℝ) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*AdmissibleShortHProfile.normalization χ false (base L)*
    (Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*((Δ*T/Real.pi:ℝ):ℂ)

def phaseScale (q : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ) : ℝ :=
  center q v.2 (PhysicalProfileDyadic.scales k)*
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k) 0*
      stationary σ v.2 e (PhysicalProfileDyadic.scales k) 1*stationary σ v.2 e (PhysicalProfileDyadic.scales k) 2)

/-- A literal continuous H profile with the actual stationary spatial integrand and a physical v cutoff. -/
def profile {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ)(κ : ℝ→ℂ)(x : Space 4) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*
    ((PhysicalProfileDyadic.weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x:ℝ):ℂ)*
    AdmissibleShortHProfile.normalization χ false x*(Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*
    ((Δ*T/Real.pi:ℝ):ℂ)*JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign false e) x*
    ∫w : ℝ,κ w*AdmissibleShortSpatialComplementIdentity.retained χ T Δ (firstScale q v.2)
      (secondScale q ((v.1+1:ℕ):ℝ) v.2) σ (height q v.2 x)
      (fun i=>AdmissibleShortHGaussianGeometry.frequency e x i*DyadicPoisson.scales v.2 i/((q:ℝ)*x 3)) w

/-- Exact normalized actual H profile equals the two original compensated Gaussian carriers.
The cutoff family is literally the verified uniformly bounded broad family. -/
theorem normalized {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)
    (z : Space 4) :
    profile χ T Δ M v e k σ κ (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)=
      amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
        (CarrierTransverseRemainder.original χ 0 0 0
          (BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k)) κ
          σ T Δ T (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)))
          (Real.log (firstScale q v.2)) (Real.log (secondScale q ((v.1+1:ℕ):ℝ) v.2))
          (phaseScale q v e k σ) (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) z+
         CarrierTransverseRemainder.original χ 0 0 0
          (BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k)) κ
          σ T Δ (-T) (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)))
          (Real.log (firstScale q v.2)) (Real.log (secondScale q ((v.1+1:ℕ):ℝ) v.2))
          (phaseScale q v e k σ) (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) z) := by
  let L := PhysicalProfileDyadic.scales k
  have hL := PhysicalProfileDyadic.scales_pos k
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q v.2 := div_pos (DyadicPoisson.scales_pos _ _) hq
  have hY₂ : 0<secondScale q ((v.1+1:ℕ):ℝ) v.2 := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos (by positivity)) (DyadicPoisson.scales_pos _ _))
      (DyadicPoisson.scales_pos _ _)) (sq_pos_of_pos hq)
  have hT : 0≤T := by linarith
  have hi (b : ℝ)(hb : |b|≤T) := CarrierTransverseRemainder.integrable_integrand χ 0 0 0 hκ hκc σ hΔ hDT hb
    (Real.log (center q v.2 L)) (Real.log (firstScale q v.2))
    (Real.log (secondScale q ((v.1+1:ℕ):ℝ) v.2)) (phaseScale q v e k σ) (stationary σ v.2 e L) z
  have hp := hi T (by simpa only [abs_of_nonneg hT] using le_refl T)
  have hm := hi (-T) (by simpa only [abs_neg,abs_of_nonneg hT] using le_refl T)
  have he : JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign false e)
      (BroadLogCutoffFamily.point L z)*
      (∫w : ℝ,κ w*AdmissibleShortSpatialComplementIdentity.retained χ T Δ (firstScale q v.2)
        (secondScale q ((v.1+1:ℕ):ℝ) v.2) σ (height q v.2 (BroadLogCutoffFamily.point L z))
        (fun i=>AdmissibleShortHGaussianGeometry.frequency e (BroadLogCutoffFamily.point L z) i*
          DyadicPoisson.scales v.2 i/((q:ℝ)*BroadLogCutoffFamily.point L z 3)) w)=
      (∫w : ℝ,CarrierTransverseRemainder.integrand χ 0 0 0 κ σ T Δ T (Real.log (center q v.2 L))
        (Real.log (firstScale q v.2)) (Real.log (secondScale q ((v.1+1:ℕ):ℝ) v.2))
        (phaseScale q v e k σ) (stationary σ v.2 e L) z w)+
      (∫w : ℝ,CarrierTransverseRemainder.integrand χ 0 0 0 κ σ T Δ (-T) (Real.log (center q v.2 L))
        (Real.log (firstScale q v.2)) (Real.log (secondScale q ((v.1+1:ℕ):ℝ) v.2))
        (phaseScale q v e k σ) (stationary σ v.2 e L) z w) := by
    rw [←integral_const_mul,←integral_add hp hm]
    apply integral_congr_ae
    filter_upwards [] with w
    rw [mul_left_comm _ (κ w),actual_retained χ hΔ hDT hY₁ hY₂ hσ v.2 e (point_positive L hL z),
      residual_point,physical_point χ v.2 e L hL,physical_point χ v.2 e L hL]
    unfold CarrierTransverseRemainder.integrand phaseScale
    dsimp only [L]
    simp only [mul_add,mul_assoc,mul_comm]
  unfold profile
  change _=amplitude χ T Δ v L*_
  rw [←BroadUniformLogProfile.value_eq,normalization_point χ false L hL]
  simp_rw [CarrierTransverseRemainder.original_eq]
  unfold amplitude
  dsimp only [L] at he ⊢
  linear_combination (AdmissibleShortHFullFamily.coefficient q v*
    BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k) z*
    AdmissibleShortHProfile.normalization χ false (base (PhysicalProfileDyadic.scales k))*
    (Real.exp (2*z 3):ℂ)*(Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*((Δ*T/Real.pi:ℝ):ℂ))*he

end DirichletWeylBound.AdmissibleShortRetainedHProfile
