module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHChart
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOriginalSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadUniformLogProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhHProfile
open ProductMellin HOctantPoisson DyadicRescale AdmissibleShortHGaussianGeometry
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhHChart

lemma integral_rescale (f : ℝ→ℂ){r : ℝ}(hr : 0<r) :
    (∫v : ℝ,f v)=(r:ℂ)*∫w : ℝ,f (r*w) := by
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr),Complex.real_smul,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

/-- The genuine residual carrier is integrable through its original compact shell amplitude. -/
lemma integrable_carrier {q : ℕ}(χ : DirichletCharacter ℂ q)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u r R x : ℝ)(a : Fin 3→ℝ)(z : Space 4) :
    Integrable (fun w : ℝ=>SinhResidualPhase.factor (σ*x*CubicPhaseMellin.ratio (expPoint z)) (r*w)*
      (ShortPacketIdentity.centerPhase (-1) b (r*w)*
        AdmissibleShortSinhTransverseRetained.retained χ 0 0 0 σ s T Δ b Y₁ Y₂ u r R a (z,w))) := by
  let D := fun w : ℝ=>AdmissibleShortSinhTransverseRetained.retained χ 0 0 0 σ s T Δ b Y₁ Y₂ u r R a (z,w)
  have hD : Continuous D := ((AdmissibleShortSinhTransverseRetained.smooth χ 0 0 0 σ hs hΔ hDT hb
    Y₁ Y₂ u r R a).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hc : HasCompactSupport D := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro w hw
    exact (AdmissibleShortSinhTransverseRetained.support χ 0 0 0 σ s T Δ b Y₁ Y₂ u r R a (subset_closure hw)).2
  have hm : Measurable (fun w : ℝ=>SinhResidualPhase.factor (σ*x*CubicPhaseMellin.ratio (expPoint z)) (r*w)*
      (ShortPacketIdentity.centerPhase (-1) b (r*w)*D w)) := by
    apply Measurable.mul
    · unfold SinhResidualPhase.factor SinhResidualPhase.shape
      fun_prop
    · apply Measurable.mul
      · unfold ShortPacketIdentity.centerPhase
        fun_prop
      · exact hD.measurable
  apply (hD.integrable_of_hasCompactSupport hc).norm.mono' hm.aestronglyMeasurable
  filter_upwards [] with w
  simp only [norm_mul,SinhResidualPhase.norm_factor,one_mul]
  have he : ‖ShortPacketIdentity.centerPhase (-1) b (r*w)‖=1 := by
    simp [ShortPacketIdentity.centerPhase,Complex.norm_exp]
  rw [he,one_mul]

/-- Every literal original Boolean MINUS arithmetic and physical prefactor. -/
def amplitude {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(v : DyadicTailSummation.Index)
    (L : Fin 4→ℝ) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*AdmissibleShortHProfile.normalization χ true (base L)*
    (Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*((Δ*T/Real.pi:ℝ):ℂ)

/-- Original broad H profile for one positive physical shell and one original cosine sign. -/
def profile {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R r : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ)(x : Space 4) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*
    ((PhysicalProfileDyadic.weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x:ℝ):ℂ)*
    AdmissibleShortHProfile.normalization χ true x*(Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*
    ((Δ*T/Real.pi:ℝ):ℂ)*JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign true e) x*
    ∫w : ℝ,SinhShellCutoff.window (w/r)*AdmissibleShortSinhPartition.retained χ T Δ (firstScale q v.2)
      (secondScale q ((v.1+1:ℕ):ℝ) v.2) σ (height q v.2 x) R
      (fun i=>AdmissibleShortHGaussianGeometry.frequency e x i*DyadicPoisson.scales v.2 i/((q:ℝ)*x 3)) w

/-- Exact broad original MINUS shell normalization, including both corrected T carriers,
the actual arithmetic amplitude, the unchanged nearzero R, and physical dv=r dw. -/
theorem normalized {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ r R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hr : 0<r)(hR : 0<R)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(z : Space 4) :
    profile χ T Δ R r M v e k σ (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)=
      amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
        (SinhShellOriginalSeparation.original BroadUniformLogProfile.family
          (AdmissibleShortHFullFamily.cutoffs q T M,k) χ 0 0 0 σ (-1) T Δ T
          (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
          (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)) r R
          (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ)
          (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r) z+
         SinhShellOriginalSeparation.original BroadUniformLogProfile.family
          (AdmissibleShortHFullFamily.cutoffs q T M,k) χ 0 0 0 σ (-1) T Δ (-T)
          (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
          (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)) r R
          (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ)
          (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r) z) := by
  let L := PhysicalProfileDyadic.scales k
  let x := BroadLogCutoffFamily.point L z
  let Y₁ := firstScale q v.2
  let Y₂ := secondScale q ((v.1+1:ℕ):ℝ) v.2
  let u := Real.log (center q v.2 L*r)
  let a := shellParameters σ v.2 e L r
  let x₀ := phaseScale q v.2 e L σ
  let f := fun w : ℝ=>AdmissibleShortSinhPartition.retained χ T Δ Y₁ Y₂ σ (height q v.2 x) R
    (fun i=>AdmissibleShortHGaussianGeometry.frequency e x i*DyadicPoisson.scales v.2 i/((q:ℝ)*x 3)) w
  let G := fun b w : ℝ=>SinhResidualPhase.factor (σ*x₀*CubicPhaseMellin.ratio (expPoint z)) (r*w)*
    (ShortPacketIdentity.centerPhase (-1) b (r*w)*
      AdmissibleShortSinhTransverseRetained.retained χ 0 0 0 σ (-1) T Δ b Y₁ Y₂ u r R a (z,w))
  have hL := PhysicalProfileDyadic.scales_pos k
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<Y₁ := div_pos (DyadicPoisson.scales_pos _ _) hq
  have hY₂ : 0<Y₂ := by
    dsimp [Y₂,secondScale]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos (by positivity)) (DyadicPoisson.scales_pos _ _))
      (DyadicPoisson.scales_pos _ _)) (sq_pos_of_pos hq)
  have hT : 0≤T := by linarith only [hΔ,hDT]
  have hi (b : ℝ)(hb : |b|≤T) : Integrable (G b) :=
    integrable_carrier χ σ (by norm_num) hΔ hDT hb Y₁ Y₂ u r R x₀ a z
  have hp := hi T (by simpa only [abs_of_nonneg hT] using le_refl T)
  have hm := hi (-T) (by simpa only [abs_neg,abs_of_nonneg hT] using le_refl T)
  have hchange : (∫w : ℝ,SinhShellCutoff.window (w/r)*f w)=
      (r:ℂ)*∫w : ℝ,SinhShellCutoff.window w*f (r*w) := by
    rw [integral_rescale (fun w=>SinhShellCutoff.window (w/r)*f w) hr]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with w
    simp [hr.ne']
  have he : JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign true e) x*
      (∫w : ℝ,SinhShellCutoff.window (w/r)*f w)=
        (r:ℂ)*((∫w : ℝ,G T w)+(∫w : ℝ,G (-T) w)) := by
    rw [hchange,mul_left_comm,←integral_const_mul,←integral_add hp hm]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with w
    rw [mul_left_comm _ (SinhShellCutoff.window w)]
    have hh := retained_point χ hΔ hDT hY₁ hY₂ hσ hr hR v.2 e L hL z w
    exact hh.trans (by dsimp [G,u,a,x₀];ring)
  unfold profile
  change _=amplitude χ T Δ v L*_
  rw [←BroadUniformLogProfile.value_eq,normalization_point χ true L hL]
  unfold SinhShellOriginalSeparation.original amplitude
  dsimp only [L,x,Y₁,Y₂,u,a,x₀,f,G] at he ⊢
  linear_combination (AdmissibleShortHFullFamily.coefficient q v*
    BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k) z*
    AdmissibleShortHProfile.normalization χ true (base (PhysicalProfileDyadic.scales k))*
    (Real.exp (2*z 3):ℂ)*(Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*((Δ*T/Real.pi:ℝ):ℂ))*he

end DirichletWeylBound.AdmissibleShortSinhHProfile
