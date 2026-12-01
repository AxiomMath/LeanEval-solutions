module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticPositiveFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveSchwartzData
public import Mathlib.Analysis.Normed.Operator.Extend

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticPositiveIsometry
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspPositiveSchwartzData
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

/-- Genuine constant-subtracted quadratic Schwartz waves with exact Lebesgue normalization. -/
def normalized : seeds χ→ₗ[ℂ] CompactQuotientL2.DomainL2 q :=
  (Real.sqrt (2*Real.pi):ℂ) • ((AllCuspQuadraticSchwartzExtension.linear χ hχ).comp (seeds χ).subtype)

lemma normalized_apply (g : seeds χ) : normalized χ hχ g=
    (Real.sqrt (2*Real.pi):ℂ) • AllCuspQuadraticSchwartzSynthesis.wave χ g.val := rfl

lemma norm_normalized (g : seeds χ) : ‖normalized χ hχ g‖=‖data χ g‖ := by
  have hs : ‖normalized χ hχ g‖^2=‖data χ g‖^2 := by
    rw [normalized_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
      AllCuspQuadraticPositiveFrequency.wave_norm_sq χ hχ g.val g.property,norm_data_sq]
  nlinarith [norm_nonneg (normalized χ hχ g),norm_nonneg (data χ g)]

/-- The actual quadratic all-cusp positive L2 isometry, from original constant-subtracted approximants. -/
def isometry : AllCuspPositiveL2Data.H χ→ₗᵢ[ℂ] CompactQuotientL2.DomainL2 q :=
  (normalized χ hχ).extendOfIsometry (denseRange_data χ) (norm_normalized χ hχ)

lemma isometry_schwartz (g : seeds χ) : isometry χ hχ (data χ g)=
    (Real.sqrt (2*Real.pi):ℂ) • AllCuspQuadraticSchwartzSynthesis.wave χ g.val :=
  LinearMap.extendOfIsometry_eq (normalized χ hχ) (denseRange_data χ) (norm_normalized χ hχ) g

lemma isometry_compact (g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) :
    isometry χ hχ (AllCuspPositiveL2Data.data χ g)=
      (Real.sqrt (2*Real.pi):ℂ) • AllCuspQuadraticSchwartzSynthesis.wave χ
        (fun i=>AllCuspCompactFrequency.seed (g i).val) := by
  rw [←data_compactSeeds χ g,isometry_schwartz]
  rfl

lemma inner_map (F G : AllCuspPositiveL2Data.H χ) :
    inner ℂ (isometry χ hχ F) (isometry χ hχ G)=inner ℂ F G :=
  LinearIsometry.inner_map_map (𝕜:=ℂ) (isometry χ hχ) F G

lemma norm_map (F : AllCuspPositiveL2Data.H χ) : ‖isometry χ hχ F‖=‖F‖ :=
  (isometry χ hχ).norm_map F

end DirichletWeylBound.AllCuspQuadraticPositiveIsometry
