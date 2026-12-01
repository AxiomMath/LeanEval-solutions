module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveFrequency

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompactFrequency
open Classical Complex MeasureTheory CompactSmoothL2Tests AllCuspLogPackets
open AllCuspWeightedCompactGram AllCuspSchwartzSynthesis AllCuspPositiveFrequency
open scoped FourierTransform ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Smooth compact angular frequency amplitudes vanishing on the nonpositive half-line. -/
def positiveSpace : Submodule ℂ space where
  carrier := {g | ∀ t : ℝ,t≤0 → g.val t=0}
  zero_mem' := by intro t _; rfl
  add_mem' := by intro g h hg hh t ht; change g.val t+h.val t=0; rw [hg t ht,hh t ht,zero_add]
  smul_mem' := by intro c g hg t ht; change c*g.val t=0; rw [hg t ht,mul_zero]

def dilation : ℝ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=ℝ) (Units.mk0 (2*Real.pi) (by positivity))

/-- The actual Schwartz inverse angular Fourier seed of an original compact frequency amplitude. -/
def seed (g : space) : SchwartzMap ℝ ℂ :=
  𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dilation (schwartz g))

lemma transform_seed (g : space) (t : ℝ) : SchwartzAngularEnergy.transform (seed g) t=g.val t := by
  rw [SchwartzAngularEnergy.transform,seed,FourierTransform.fourier_fourierInv_eq]
  change g.val ((2*Real.pi)*(t/(2*Real.pi)))=g.val t
  field_simp

lemma seed_add (g h : space) : seed (g+h)=seed g+seed h := by
  have he : schwartz (g+h)=schwartz g+schwartz h := by ext t; rfl
  simp only [seed,he,map_add,FourierTransform.fourierInv_add]

lemma seed_smul (c : ℂ) (g : space) : seed (c•g)=c•seed g := by
  have he : schwartz (c•g)=c•schwartz g := by ext t; rfl
  simp only [seed,he,map_smul,FourierTransform.fourierInv_smul]

def seedLinear : space→ₗ[ℂ] SchwartzMap ℝ ℂ where
  toFun := seed
  map_add' := seed_add
  map_smul' := seed_smul

lemma positive_seed (g : positiveSpace) : Positive (seed g.val) := by
  intro t ht
  rw [transform_seed]
  exact g.property t ht

/-- Genuine Poincare synthesis of compact positive frequency data via Schwartz logarithmic seeds. -/
def wave (g : SingularCusp χ→positiveSpace) : CompactQuotientL2.DomainL2 q :=
  AllCuspSchwartzSynthesis.wave χ (fun i=>seed (g i).val)

lemma gram (hχ : χ^2≠1) (g h : SingularCusp χ→positiveSpace) :
    inner ℂ (wave χ g) (wave χ h)=
      (2*Real.pi)⁻¹ • ∑ i,inner ℂ (toLp (g i).val) (toLp (h i).val) := by
  rw [wave,wave,wave_gram_positive χ hχ _ _ (fun i=>positive_seed (g i)) (fun i=>positive_seed (h i))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [transform_seed]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toLp_ae (g i).val,toLp_ae (h i).val] with t hg hh
  simp only [RCLike.inner_apply,hg,hh]

lemma norm_sq (hχ : χ^2≠1) (g : SingularCusp χ→positiveSpace) :
    ‖wave χ g‖^2=(2*Real.pi)⁻¹ * ∑ i,‖toLp (g i).val‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),gram χ hχ g g]
  change ((2*Real.pi)⁻¹ • ∑ i,inner ℂ (toLp (g i).val) (toLp (g i).val) : ℂ).re=_
  rw [Complex.real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  congr 1
  change Complex.reCLM (∑ i,inner ℂ (toLp (g i).val) (toLp (g i).val))=_
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _=>(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

def linear (hχ : χ^2≠1) : (SingularCusp χ→positiveSpace)→ₗ[ℂ] CompactQuotientL2.DomainL2 q where
  toFun := wave χ
  map_add' g h := by
    have he : (fun i=>seed ((g+h) i).val)=(fun i=>seed (g i).val)+(fun i=>seed (h i).val) := by
      funext i
      exact seed_add (g i).val (h i).val
    change AllCuspSchwartzSynthesis.wave χ (fun i=>seed ((g+h) i).val)=_
    rw [he,AllCuspSchwartzExtension.wave_add χ hχ]
    rfl
  map_smul' c g := by
    have he : (fun i=>seed ((c•g) i).val)=c•(fun i=>seed (g i).val) := by
      funext i
      exact seed_smul c (g i).val
    change AllCuspSchwartzSynthesis.wave χ (fun i=>seed ((c•g) i).val)=_
    rw [he,AllCuspSchwartzExtension.wave_smul χ hχ]
    rfl

end DirichletWeylBound.AllCuspCompactFrequency
