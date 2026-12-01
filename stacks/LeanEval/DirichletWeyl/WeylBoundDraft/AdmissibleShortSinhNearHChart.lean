module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearRadius
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHGaussianNormalized
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadUniformLogProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearLogPhaseIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearHChart
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortSinhNearHProfile AdmissibleShortHGaussianNormalized

lemma normalized_frequency (q : ℕ) (n : DyadicSeries.Scale) (e : Signs) (L : Fin 4→ℝ) (z : Space 4) :
    normalizedFrequency q n e (BroadLogCutoffFamily.point L z)=
      SinhNearLogPhaseIdentity.frequency (normalizedFrequency q n e (base L)) z := by
  funext i
  simp only [normalizedFrequency,realFrequency,BroadLogCutoffFamily.point,base,
    SinhNearLogPhaseIdentity.frequency,Real.exp_add,Real.exp_neg]
  field_simp

lemma argument_point (q : ℕ) (n : DyadicSeries.Scale) (L : Fin 4→ℝ) (z : Space 4) :
    NormalizedMinusEstimate.argumentScale n ((q:ℝ)*BroadLogCutoffFamily.point L z 3)=
      center q n L*Real.exp (z 3) := by
  simp only [NormalizedMinusEstimate.argumentScale,AdmissibleShortHGaussianNormalized.center,AdmissibleShortHGaussianGeometry.height,
    TriplePhaseStationaryDyadic.heightScale,base,BroadLogCutoffFamily.point,Real.exp_neg]
  field_simp

/-- Every physical, arithmetic and Lebesgue prefactor of the original near H profile. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ R : ℝ) (v : DyadicTailSummation.Index)
    (L : Fin 4→ℝ) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*AdmissibleShortHProfile.normalization χ true (base L)*
    (Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*((Δ*T*R/(2*Real.pi*center q v.2 L):ℝ):ℂ)

/-- Exact logarithmic normalization of the smooth low H profile. The original nonlinear
spatial integral, both cosine signs and both Gaussian centers remain unchanged; the
physical R/X Jacobian leaves exactly exp(z_3) after H normalization. -/
theorem normalized {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ L₀ : ℝ)
    {R : ℝ} (hR : 0<R) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs)
    (k : PhysicalProfileDyadic.Index 4) (z : Space 4) :
    low χ T Δ R L₀ M v e k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)=
      amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)*
        BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k) z*
        SinhNearFrequencyMask.mask L₀ (SinhNearLogPhaseIdentity.frequency
          (normalizedFrequency q v.2 e (base (PhysicalProfileDyadic.scales k))) z)*
        (Real.exp (z 3):ℂ)*
        JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign true e)
          (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*
        ∫w : ℝ,AdmissibleShortSinhNearRadius.fixedIntegrand χ T Δ
          (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2)
          (center q v.2 (PhysicalProfileDyadic.scales k)*Real.exp (z 3)) R
          (SinhNearLogPhaseIdentity.frequency (normalizedFrequency q v.2 e (base (PhysicalProfileDyadic.scales k))) z) w := by
  let L := PhysicalProfileDyadic.scales k
  have hX : 0<center q v.2 L := center_pos q v.2 L (PhysicalProfileDyadic.scales_pos k)
  unfold low piece AdmissibleShortSinhPhysical.fourierPiece
  simp only [AdmissibleShortSinhPhysical.unitPiece,Matrix.cons_val_zero]
  change SinhNearFrequencyMask.mask L₀ (normalizedFrequency q v.2 e (BroadLogCutoffFamily.point L z))*
    (AdmissibleShortHFullFamily.coefficient q v*_*_*_*
      ((Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*
        AdmissibleShortSinhPartition.unitNear χ T Δ _ _ _ R
          (normalizedFrequency q v.2 e (BroadLogCutoffFamily.point L z))))=_
  rw [argument_point,AdmissibleShortSinhNearRadius.unitNear_eq_fixed χ T Δ _ _
    (mul_pos hX (Real.exp_pos _)) hR,
    normalization_point χ true L (PhysicalProfileDyadic.scales_pos k),
    ←BroadUniformLogProfile.value_eq,normalized_frequency]
  unfold amplitude
  have he : Real.exp (2*z 3)=Real.exp (z 3)*Real.exp (z 3) := by rw [two_mul,Real.exp_add]
  rw [he]
  dsimp only [L] at *
  push_cast
  field_simp
end DirichletWeylBound.AdmissibleShortSinhNearHChart
