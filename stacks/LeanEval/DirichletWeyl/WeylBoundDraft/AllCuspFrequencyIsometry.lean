module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactFrequency
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFrequencyIsometry
open Classical Complex MeasureTheory CompactSmoothL2Tests AllCuspLogPackets
open AllCuspCompactFrequency
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

abbrev H := PiLp 2 (fun _ : SingularCusp χ=>CompactSmoothL2Tests.H)

/-- Original compact positive amplitudes as actual full-index Lebesgue L2 classes. -/
def data : (SingularCusp χ→positiveSpace)→ₗ[ℂ] H χ where
  toFun g := WithLp.toLp 2 (fun i=>toLp (g i).val)
  map_add' g h := by apply (WithLp.ofLp_injective 2); funext i; exact toLp.map_add (g i).val (h i).val
  map_smul' c g := by apply (WithLp.ofLp_injective 2); funext i; exact toLp.map_smul c (g i).val

lemma toLp_injective : Function.Injective (toLp : space→CompactSmoothL2Tests.H) := by
  intro g h he
  rw [toLp_eq_schwartz,toLp_eq_schwartz] at he
  have hs := SchwartzMap.injective_toLp 2 volume he
  apply Subtype.ext
  exact congrArg (fun f : SchwartzMap ℝ ℂ=>(f : ℝ→ℂ)) hs

lemma data_injective : Function.Injective (data χ) := by
  intro g h he
  funext i
  apply Subtype.ext
  apply toLp_injective
  exact congrArg (fun f : H χ=>f i) he

/-- The actual L2 subspace represented by smooth compact positive frequency amplitudes. -/
def compactRange : Submodule ℂ (H χ) := LinearMap.range (data χ)

def dataEquiv : (SingularCusp χ→positiveSpace)≃ₗ[ℂ] compactRange χ :=
  LinearEquiv.ofInjective (data χ) (data_injective χ)

/-- Rescaling by sqrt(2pi) converts the exact angular measure to unweighted Lebesgue L2. -/
def normalized (hχ : χ^2≠1) : (SingularCusp χ→positiveSpace)→ₗ[ℂ] CompactQuotientL2.DomainL2 q :=
  (Real.sqrt (2*Real.pi):ℂ) • AllCuspCompactFrequency.linear χ hχ

lemma norm_normalized_sq (hχ : χ^2≠1) (g : SingularCusp χ→positiveSpace) :
    ‖normalized χ hχ g‖^2=‖data χ g‖^2 := by
  change ‖(Real.sqrt (2*Real.pi):ℂ) • wave χ g‖^2=_
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
    norm_sq χ hχ,PiLp.norm_sq_eq_of_L2]
  change (2*Real.pi)*((2*Real.pi)⁻¹ * ∑ i,‖toLp (g i).val‖^2)=∑ i,‖toLp (g i).val‖^2
  rw [←mul_assoc,mul_inv_cancel₀ (by positivity : (2*Real.pi:ℝ)≠0),one_mul]

lemma norm_normalized (hχ : χ^2≠1) (g : SingularCusp χ→positiveSpace) :
    ‖normalized χ hχ g‖=‖data χ g‖ := by
  nlinarith [norm_normalized_sq χ hχ g,norm_nonneg (normalized χ hχ g),norm_nonneg (data χ g)]

/-- A genuine linear isometry of actual compact positive L2 amplitudes into the original quotient Hilbert space. -/
def isometry (hχ : χ^2≠1) : compactRange χ→ₗᵢ[ℂ] CompactQuotientL2.DomainL2 q where
  toLinearMap := (normalized χ hχ).comp (dataEquiv χ).symm.toLinearMap
  norm_map' z := by
    change ‖normalized χ hχ ((dataEquiv χ).symm z)‖=‖z‖
    rw [norm_normalized]
    have he := congrArg Subtype.val ((dataEquiv χ).apply_symm_apply z)
    change data χ ((dataEquiv χ).symm z)=z.val at he
    rw [he]
    rfl

lemma isometry_data (hχ : χ^2≠1) (g : SingularCusp χ→positiveSpace) :
    isometry χ hχ (dataEquiv χ g)=(Real.sqrt (2*Real.pi):ℂ) • wave χ g := by
  change normalized χ hχ ((dataEquiv χ).symm (dataEquiv χ g))=_
  rw [(dataEquiv χ).symm_apply_apply]
  rfl

end DirichletWeylBound.AllCuspFrequencyIsometry
