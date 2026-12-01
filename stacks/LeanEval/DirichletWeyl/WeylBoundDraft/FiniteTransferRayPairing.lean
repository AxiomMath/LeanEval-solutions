module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSplitCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedSplitPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteTransferRayPairing
open UpperHalfPlane Complex MeasureTheory Set OriginalSplitCoordinates
open TernaryThetaRamifiedSplitPeriod (rayPeriod)
open scoped ComplexConjugate

/-- Fubini on the actual hyperbolic measure for a kernel constant along each split ray. -/
lemma inner (F K : ℍ→ℂ) (w : ℝ→ℂ)
    (hK : ∀s y : ℝ,0<y → K (ray s y)=w s) (s : ℝ) :
    (∫y : ℝ in Ioi 0,integrand (fun z=>star (F z)*K z) (s,y))=
      w s*star (rayPeriod F s) := by
  have h : (∫y : ℝ in Ioi 0,integrand (fun z=>star (F z)*K z) (s,y))=
      ∫y : ℝ in Ioi 0,w s*star ((y:ℂ)⁻¹*F (ray s y)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change (y:ℂ)⁻¹*(star (F (ray s y))*K (ray s y))=_
    rw [hK s y hy]
    have hyreal : star (y:ℂ)=(y:ℂ) := by
      rw [RCLike.star_def]
      exact Complex.conj_ofReal y
    simp only [star_mul,star_inv₀,hyreal]
    ring
  rw [h,integral_const_mul]
  change _*(∫y : ℝ in Ioi 0,conj ((y:ℂ)⁻¹*F (ray s y)))=_
  rw [integral_conj]
  rfl

/-- Joint absolute integrability proves both the outer ray transform and its exact value. -/
lemma pairing (F K : ℍ→ℂ) (w : ℝ→ℂ) (hF : Measurable F) (hKm : Measurable K)
    (hK : ∀s y : ℝ,0<y → K (ray s y)=w s)
    (hi : Integrable (fun z : ℍ=>star (F z)*K z)) :
    Integrable (fun s : ℝ=>w s*star (rayPeriod F s)) ∧
      (∫z : ℍ,star (F z)*K z)=∫s : ℝ,w s*star (rayPeriod F s) := by
  have hm : Measurable (fun z : ℍ=>star (F z)*K z) :=
    (continuous_star.measurable.comp hF).mul hKm
  have hs := OriginalSplitCoordinates.integrable hm hi
  have hinner : (fun s : ℝ=>∫y in Ioi (0:ℝ),integrand (fun z=>star (F z)*K z) (s,y))=
      fun s : ℝ=>w s*star (rayPeriod F s) := funext (inner F K w hK)
  constructor
  · simpa only [hinner] using hs.integral_prod_left
  · rw [OriginalSplitCoordinates.integral hm hi]
    exact integral_congr_ae (ae_of_all _ (inner F K w hK))

end DirichletWeylBound.FiniteTransferRayPairing
