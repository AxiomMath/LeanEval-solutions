module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicContourRectangle

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalRectangle
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin AnisotropicContourRectangle

/-- The literal moving-coordinate principal Mellin integrand retains q^-iy and every dyadic factor. -/
def coordinate {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (s : Fin 4 → ℂ) (j : Fin 4) (y : ℝ) (z : ℂ) : ℂ :=
  F (Function.update s j z) y*(q:ℂ)^(-(y:ℂ)*I)*MellinScaling.factor L (Function.update s j z)*
    DualAllPrimes.principal χ (CubicPhaseMellin.shift (Function.update s j z) y)

/-- Actual strip holomorphy suffices on a finite rectangle when its height is below |y|. -/
theorem differentiableOn_coordinate {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ)
    (F : Amplitude) (s : Fin 4 → ℂ) (j : Fin 4) {a b R y : ℝ}
    (ha : 1/2<a) (hab : a≤b) (hR : 0≤R) (hy : R < |y|)
    (hs : ∀i,i≠j → 1/2<(s i).re) (him : ∀i,i≠j → |(s i).im|≤R)
    (hF : ∀z∈rectangle a b R,DifferentiableAt ℂ (fun w => F (Function.update s j w) y) z) :
    DifferentiableOn ℂ (coordinate χ L F s j y) (rectangle a b R) := by
  intro z hz
  have hre : a≤z.re ∧ z.re≤b := by simpa [rectangle,uIcc_of_le hab] using hz.1
  have himz : |z.im|≤R := by
    apply abs_le.mpr
    simpa [rectangle,uIcc_of_le (show -R≤R by linarith)] using hz.2
  have hsu : ∀i,1/2<(Function.update s j z i).re := by
    intro i
    by_cases hij : i=j
    · subst i;simpa only [Function.update_self] using ha.trans_le hre.1
    · simpa only [Function.update_of_ne hij] using hs i hij
  have hiu : ∀i,|(Function.update s j z i).im|≤R := by
    intro i
    by_cases hij : i=j
    · subst i;simpa only [Function.update_self] using himz
    · simpa only [Function.update_of_ne hij] using him i hij
  have hcoord (i : Fin 4) : DifferentiableAt ℂ (fun w : ℂ => Function.update s j w i) z := by
    by_cases hij : i=j
    · subst i;simp only [Function.update_self];exact differentiableAt_id
    · simp only [Function.update_of_ne hij];exact differentiableAt_const _
  have hshift : DifferentiableAt ℂ (fun w : ℂ => CubicPhaseMellin.shift (Function.update s j w) y) z := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact (hcoord 0).sub_const _
    · exact (hcoord 1).sub_const _
    · exact (hcoord 2).sub_const _
    · exact (hcoord 3).add_const _
  have hfactor : DifferentiableAt ℂ (fun w : ℂ => MellinScaling.factor L (Function.update s j w)) z := by
    unfold MellinScaling.factor
    exact Complex.differentiableAt_exp.comp z (DifferentiableAt.fun_sum (fun i _ => (hcoord i).mul_const _))
  have hp := (AnisotropicPoleDomain.differentiableAt_principal hq χ hχ _ hsu hiu hy).comp z hshift
  exact ((((hF z hz).mul_const _).mul hfactor).mul hp).differentiableWithinAt

/-- The exact principal-coordinate shift has only the displayed finite horizontal edges. -/
theorem coordinate_shift {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ)
    (F : Amplitude) (s : Fin 4 → ℂ) (j : Fin 4) {a b R y : ℝ}
    (ha : 1/2<a) (hab : a≤b) (hR : 0≤R) (hy : R < |y|)
    (hs : ∀i,i≠j → 1/2<(s i).re) (him : ∀i,i≠j → |(s i).im|≤R)
    (hF : ∀z∈rectangle a b R,DifferentiableAt ℂ (fun w => F (Function.update s j w) y) z) :
    vertical (coordinate χ L F s j y) b R=vertical (coordinate χ L F s j y) a R+
      I*(VerticalContour.horizontalIntegral (coordinate χ L F s j y) a b (-R)-
        VerticalContour.horizontalIntegral (coordinate χ L F s j y) a b R) :=
  vertical_eq_add_edges _ a b R (differentiableOn_coordinate hq χ hχ L F s j ha hab hR hy hs him hF)

end DirichletWeylBound.AnisotropicPrincipalRectangle
