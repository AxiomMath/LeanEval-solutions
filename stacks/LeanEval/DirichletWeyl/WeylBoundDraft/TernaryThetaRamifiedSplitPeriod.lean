module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedSplitGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSplitCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedSplitPeriod
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryThetaRamifiedSplitGeometry
open TernaryThetaRamifiedOddCoefficient TernaryThetaRamifiedOddOrbitPeriods OriginalSplitCoordinates
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The actual unoriented source period along a slanted ray through the split cusp. -/
def rayPeriod (F : ℍ→ℂ) (s : ℝ) : ℂ := ∫ y : ℝ in Ioi 0,(y:ℂ)⁻¹*F (ray s y)

/-- The exact signed archimedean Gaussian weight of the diagonal norm-one vector. -/
def weight (v s : ℝ) : ℝ := 2*s*Real.exp (-(2*Real.pi*v)*(1+2*s^2))

lemma ray_re (s : ℝ) {y : ℝ} (hy : 0<y) : (ray s y).re=s*y := by
  simp only [ray,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨s*y,y⟩:ℂ)) hy]
  rfl

lemma ray_im (s : ℝ) {y : ℝ} (hy : 0<y) : (ray s y).im=y := by
  simp only [ray,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨s*y,y⟩:ℂ)) hy]
  rfl

lemma gaussian_ray (χ : DirichletCharacter ℂ q) (v s : ℝ) {y : ℝ} (hy : 0<y) :
    gaussian χ v (diagonal (q:=q)) (ray s y)=(weight v s:ℂ) := by
  rw [gaussian_diagonal,ray_re s hy,ray_im s hy]
  have he : s*y/y=s := mul_div_cancel_right₀ s hy.ne'
  simp only [he,weight]
  congr 1
  congr 1
  field_simp

lemma inner_integral (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (v s : ℝ) :
    (∫ y : ℝ in Ioi 0, OriginalSplitCoordinates.integrand (fun z=>star (F z)*gaussian χ v (diagonal (q:=q)) z) (s,y))=
      (weight v s:ℂ)*star (rayPeriod F s) := by
  have he : (∫ y : ℝ in Ioi 0, OriginalSplitCoordinates.integrand (fun z=>star (F z)*gaussian χ v (diagonal (q:=q)) z) (s,y))=
      ∫ y : ℝ in Ioi 0,(weight v s:ℂ)*star ((y:ℂ)⁻¹*F (ray s y)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change (y:ℂ)⁻¹*(star (F (ray s y))*gaussian χ v (diagonal (q:=q)) (ray s y))=_
    rw [gaussian_ray χ v s hy]
    have hyreal : star (y:ℂ)=(y:ℂ) := by
      rw [RCLike.star_def]
      exact Complex.conj_ofReal y
    simp only [star_mul,star_inv₀,hyreal]
    ring
  rw [he,integral_const_mul]
  change _*(∫ y : ℝ in Ioi 0,conj ((y:ℂ)⁻¹*F (ray s y)))=_
  rw [integral_conj]
  rfl

/-- Actual source integral of the diagonal orbit equals a genuinely integrable signed ray-period transform. -/
lemma orbit_eq (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀ (g : group (q*q)) (z : ℍ),F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    Integrable (fun s : ℝ=>(weight v s:ℂ)*star (rayPeriod F s)) ∧
    orbitPeriod χ 1 F v (diagonal (q:=q))=
      ∫ s : ℝ,(weight v s:ℂ)*star (rayPeriod F s) := by
  let f : ℍ→ℂ := fun z=>star (F z)*gaussian χ v (diagonal (q:=q)) z
  have hi : Integrable f := by
    have h := (diagonal_period χ F hF hd hI v hv).1
    simpa only [f,gaussian_diagonal] using h
  have hm : Measurable f := hF.star.measurable.mul (continuous_gaussian χ v hv _).measurable
  have hs := OriginalSplitCoordinates.integrable hm hi
  have hinner : (fun s : ℝ=>∫ y in Ioi (0:ℝ),OriginalSplitCoordinates.integrand f (s,y))=
      fun s : ℝ=>(weight v s:ℂ)*star (rayPeriod F s) := funext (inner_integral χ F v)
  constructor
  · simpa only [hinner] using hs.integral_prod_left
  · have he : orbitPeriod χ 1 F v (diagonal (q:=q))=∫ z : ℍ,f z := by
      simpa only [f,gaussian_diagonal] using (diagonal_period χ F hF hd hI v hv).2
    rw [he,OriginalSplitCoordinates.integral hm hi]
    exact integral_congr_ae (ae_of_all _ (inner_integral χ F v))

end DirichletWeylBound.TernaryThetaRamifiedSplitPeriod
