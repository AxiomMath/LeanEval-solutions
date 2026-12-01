module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OddQuadraticDensityDomination
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidualHalfLineFold

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OddQuadraticResidualCriterion
open Classical Complex MeasureTheory Set BoundaryFixedScalarExpansion
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Original full-real quadratic LOW subtraction; the selected term is uncut. -/
def lowDensity (T t : ℝ) : ℂ := AllCuspInfiniteAFEDensity.low χ T t-
  (4*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t

/-- Original full-real quadratic SHORT subtraction; the selected term is uncut. -/
def shortDensity (T Δ t : ℝ) : ℂ := AllCuspInfiniteAFEDensity.short χ T Δ t-
  (4*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t

def lowFold (T t : ℝ) : ℂ := AllCuspInfiniteAFEDensity.low χ T t-
  (4*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
    InfiniteWeightedAFESpectral.sixth T χ (-t))

def shortFold (T Δ t : ℝ) : ℂ := AllCuspInfiniteAFEDensity.short χ T Δ t-
  (4*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
    InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))

/-- The needed full and selected integrability are explicit, with no appeal to nonquadratic trace. -/
lemma low_integral (T : ℝ) (hF : Integrable (AllCuspInfiniteAFEDensity.low χ T))
    (hG : Integrable (InfiniteWeightedAFESpectral.sixth T χ)) :
    (∫ t : ℝ,lowDensity χ T t)=∫ t in Ioi (0:ℝ),lowFold χ T t :=
  PositiveHalfLineFold.residual_fold _ _ _ hF hG
    (AllCuspResidualHalfLineFold.low_zero_nonpositive χ T)

lemma short_integral (T Δ : ℝ) (hF : Integrable (AllCuspInfiniteAFEDensity.short χ T Δ))
    (hG : Integrable (InfiniteWeightedShortAFESpectral.sixth T Δ χ)) :
    (∫ t : ℝ,shortDensity χ T Δ t)=∫ t in Ioi (0:ℝ),shortFold χ T Δ t :=
  PositiveHalfLineFold.residual_fold _ _ _ hF hG
    (AllCuspResidualHalfLineFold.short_zero_nonpositive χ T Δ)

variable (hq : q.IsCubeFree') (ho : Odd q) (hprim : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}]
include hq ho hprim hne

lemma low_real (T t : ℝ) : (lowDensity χ T t).im=0 := by
  have hr : ((4*Real.pi:ℂ)⁻¹).im=0 := by simp
  simp only [lowDensity,sub_im,mul_im,hr,QuadraticSelectedDensityEven.low_im,
    OddAtomDensityReal.low χ hq ho hprim (OddQuadraticDensityDomination.level_ne_one χ hne),
    mul_zero,zero_mul,add_zero,sub_zero]

lemma short_real (T Δ t : ℝ) : (shortDensity χ T Δ t).im=0 := by
  have hr : ((4*Real.pi:ℂ)⁻¹).im=0 := by simp
  simp only [shortDensity,sub_im,mul_im,hr,QuadraticSelectedDensityEven.short_im,
    OddAtomDensityReal.short χ hq ho hprim (OddQuadraticDensityDomination.level_ne_one χ hne),
    mul_zero,zero_mul,add_zero,sub_zero]

lemma low_fold_real (T t : ℝ) : (lowFold χ T t).im=0 := by
  have hr : ((4*Real.pi:ℂ)⁻¹).im=0 := by simp
  simp only [lowFold,sub_im,mul_im,add_im,hr,QuadraticSelectedDensityEven.low_im,
    OddAtomDensityReal.low χ hq ho hprim (OddQuadraticDensityDomination.level_ne_one χ hne),
    mul_zero,zero_mul,add_zero,sub_zero]

lemma short_fold_real (T Δ t : ℝ) : (shortFold χ T Δ t).im=0 := by
  have hr : ((4*Real.pi:ℂ)⁻¹).im=0 := by simp
  simp only [shortFold,sub_im,mul_im,add_im,hr,QuadraticSelectedDensityEven.short_im,
    OddAtomDensityReal.short χ hq ho hprim (OddQuadraticDensityDomination.level_ne_one χ hne),
    mul_zero,zero_mul,add_zero,sub_zero]

include hχ in
lemma low_nonneg (T t : ℝ) (ht : 0<t) : 0≤(lowFold χ T t).re := by
  rw [lowFold,sub_re]
  exact sub_nonneg.mpr (OddQuadraticDensityDomination.low χ hq ho hprim hχ hne T t ht)

include hχ in
lemma short_nonneg (T Δ t : ℝ) (ht : 0<t) : 0≤(shortFold χ T Δ t).re := by
  rw [shortFold,sub_re]
  exact sub_nonneg.mpr (OddQuadraticDensityDomination.short χ hq ho hprim hχ hne T Δ t ht)

include hχ in
/-- Genuine integral criterion for the literal original quadratic LOW density. Its
integrability hypotheses remain separate from the pointwise arithmetic domination. -/
lemma low (T : ℝ) (hF : Integrable (AllCuspInfiniteAFEDensity.low χ T))
    (hG : Integrable (InfiniteWeightedAFESpectral.sixth T χ)) :
    0≤(∫ t : ℝ,lowDensity χ T t).re := by
  rw [low_integral χ T hF hG]
  have hi : Integrable (lowFold χ T) := hF.sub ((hG.add hG.comp_neg).const_mul _)
  have he : (∫ t in Ioi (0:ℝ),lowFold χ T t).re=
      ∫ t in Ioi (0:ℝ),(lowFold χ T t).re :=
    (integral_re (hi.integrableOn (s:=Ioi (0:ℝ)))).symm
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact low_nonneg χ hq ho hprim hχ hne T t ht

include hχ in
lemma short (T Δ : ℝ) (hF : Integrable (AllCuspInfiniteAFEDensity.short χ T Δ))
    (hG : Integrable (InfiniteWeightedShortAFESpectral.sixth T Δ χ)) :
    0≤(∫ t : ℝ,shortDensity χ T Δ t).re := by
  rw [short_integral χ T Δ hF hG]
  have hi : Integrable (shortFold χ T Δ) := hF.sub ((hG.add hG.comp_neg).const_mul _)
  have he : (∫ t in Ioi (0:ℝ),shortFold χ T Δ t).re=
      ∫ t in Ioi (0:ℝ),(shortFold χ T Δ t).re :=
    (integral_re (hi.integrableOn (s:=Ioi (0:ℝ)))).symm
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact short_nonneg χ hq ho hprim hχ hne T Δ t ht

end DirichletWeylBound.OddQuadraticResidualCriterion
