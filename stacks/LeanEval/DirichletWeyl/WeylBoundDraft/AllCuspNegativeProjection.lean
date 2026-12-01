module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCrossedMatrixGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspNegativeProjection
open Classical Complex MeasureTheory AllCuspLogPackets SchwartzAngularEnergy
open AllCuspNegativeSchwartz AllCuspScatteringL2Coefficients AllCuspPositiveL2Projection
open AllCuspPositiveL2Isometry
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

lemma sqrt_angular_identity : (Real.sqrt (2*Real.pi):ℂ)*((2*Real.pi:ℝ)⁻¹:ℝ)=
    (Real.sqrt (2*Real.pi):ℂ)⁻¹ := by
  have hs : (Real.sqrt (2*Real.pi):ℂ)^2=(2*Real.pi:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2*Real.pi by positivity)
  have hn : (Real.sqrt (2*Real.pi):ℂ)≠0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  push_cast
  rw [←hs]
  field_simp

lemma inner_restriction_right (F : CompactQuotientL2.DomainL2 q) (G : AllCuspPositiveL2Data.H χ) :
    inner ℂ G (restriction χ hχ F)=inner ℂ (isometry χ hχ G) F := by
  have he := congrArg (starRingEnd ℂ) (inner_restriction χ hχ F G)
  simpa only [inner_conj_symm] using he

/-- The actual positive-range adjoint of an original negative Schwartz wave. -/
lemma restriction_wave (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    restriction χ hχ (AllCuspSchwartzSynthesis.wave χ h)=
      (Real.sqrt (2*Real.pi):ℂ)⁻¹ • data χ h hh := by
  apply ext_inner_left ℂ
  intro G
  refine (AllCuspPositiveSchwartzData.denseRange_data χ).induction_on
    (p:=fun G=>inner ℂ G (restriction χ hχ (AllCuspSchwartzSynthesis.wave χ h))=
      inner ℂ G ((Real.sqrt (2*Real.pi):ℂ)⁻¹ • data χ h hh)) G
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro g
  rw [inner_restriction_right,isometry_schwartz,inner_smul_left,
    AllCuspCrossedMatrixGram.wave_gram χ hχ g h hh]
  rw [inner_smul_right (AllCuspPositiveSchwartzData.data χ g) (data χ h hh)
    ((Real.sqrt (2*Real.pi):ℂ)⁻¹)]
  simp only [conj_ofReal,Complex.real_smul]
  rw [←mul_assoc,sqrt_angular_identity]

lemma projection_wave (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    projection χ hχ (AllCuspSchwartzSynthesis.wave χ h)=
      (Real.sqrt (2*Real.pi):ℂ)⁻¹ • isometry χ hχ (data χ h hh) := by
  rw [projection_apply,restriction_wave χ hχ h hh,map_smul]

/-- The actual residual in original quotient L2; no vanishing is built into its definition. -/
def residual (h : SingularCusp χ→SchwartzMap ℝ ℂ) : CompactQuotientL2.DomainL2 q :=
  AllCuspSchwartzSynthesis.wave χ h-projection χ hχ (AllCuspSchwartzSynthesis.wave χ h)

lemma residual_mem_orthogonal (h : SingularCusp χ→SchwartzMap ℝ ℂ) :
    residual χ hχ h∈(range χ hχ)ᗮ := sub_projection_mem_orthogonal χ hχ _

lemma residual_norm_identity (F : CompactQuotientL2.DomainL2 q) :
    ‖F-projection χ hχ F‖^2=‖F‖^2-‖restriction χ hχ F‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ)]
  have he : inner ℂ F (projection χ hχ F)=inner ℂ (restriction χ hχ F) (restriction χ hχ F) :=
    IsometricChannelProjection.inner_projection (isometry χ hχ) F F
  have hn : ‖projection χ hχ F‖=‖restriction χ hχ F‖ := (isometry χ hχ).norm_map _
  rw [he,hn,←norm_sq_eq_re_inner (𝕜:=ℂ)]
  ring

lemma norm_inverse_sqrt_sq : ‖(Real.sqrt (2*Real.pi):ℂ)⁻¹‖^2=(2*Real.pi)⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt (by positivity)]

/-- Exact defect norm of the original negative wave; its nonnegativity yields contraction only. -/
lemma residual_norm_sq (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    ‖residual χ hχ h‖^2=(∑ j,‖(h j).toLp 2 volume‖^2)-(2*Real.pi)⁻¹*‖data χ h hh‖^2 := by
  rw [residual,residual_norm_identity,wave_norm_sq χ hχ h hh,restriction_wave χ hχ h hh,
    norm_smul,mul_pow,norm_inverse_sqrt_sq]

include hχ in
lemma matrixData_norm_sq_le (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    ‖data χ h hh‖^2≤(2*Real.pi)*∑ j,‖(h j).toLp 2 volume‖^2 := by
  have H := sq_nonneg ‖residual χ hχ h‖
  rw [residual_norm_sq χ hχ h hh] at H
  have hp : (0:ℝ)<2*Real.pi := by positivity
  have H' : (2*Real.pi)⁻¹*‖data χ h hh‖^2≤∑ j,‖(h j).toLp 2 volume‖^2 := by linarith
  have := mul_le_mul_of_nonneg_left H' hp.le
  simpa only [←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] using this

lemma residual_zero_iff (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    residual χ hχ h=0 ↔
      ‖data χ h hh‖^2=(2*Real.pi)*∑ j,‖(h j).toLp 2 volume‖^2 := by
  rw [←norm_eq_zero,←sq_eq_zero_iff,residual_norm_sq χ hχ h hh]
  have hp : (2*Real.pi:ℝ)≠0 := by positivity
  constructor
  · intro he
    have := congrArg (fun x : ℝ=>(2*Real.pi)*x) he
    simp only [mul_sub,←mul_assoc,mul_inv_cancel₀ hp,one_mul,mul_zero] at this
    linarith
  · intro he
    rw [he,←mul_assoc,inv_mul_cancel₀ hp,one_mul,sub_self]

end DirichletWeylBound.AllCuspNegativeProjection
