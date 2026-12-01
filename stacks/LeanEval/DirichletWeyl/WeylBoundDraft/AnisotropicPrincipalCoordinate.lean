module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicContourTails

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalCoordinate
open Complex MeasureTheory Set ProductMellin AnisotropicHMellin
open AnisotropicPrincipalRectangle AnisotropicContourTails VerticalContour

/-- The actual principal integrand at fixed extra-y frequency. -/
def integrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (y : ℝ) (σ : Fin 4 → ℝ) (t : Space) : ℂ :=
  kernel q L F σ t y*DualAllPrimes.principal χ (shift σ t y)

def fixed (σ : Fin 4 → ℝ) (j : Fin 4) (u : Fin 3 → ℝ) : Fin 4 → ℂ :=
  verticalLine σ (CoordinateIntegral.insert j 0 u)

lemma line_insert (σ : Fin 4 → ℝ) (j : Fin 4) (u : Fin 3 → ℝ) (a t : ℝ) :
    verticalLine (Function.update σ j a) (CoordinateIntegral.insert j t u)=
      Function.update (fixed σ j u) j ((a:ℂ)+(t:ℂ)*I) := by
  apply funext
  rw [j.forall_iff_succAbove]
  constructor
  · simp [verticalLine,CoordinateIntegral.insert,fixed]
  · intro i
    simp [verticalLine,CoordinateIntegral.insert,fixed,Fin.succAbove_ne]

lemma integrand_insert {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (L : Fin 4 → ℝ) (F : Amplitude) (y : ℝ) (σ : Fin 4 → ℝ)
    (j : Fin 4) (u : Fin 3 → ℝ) (a t : ℝ) :
    integrand χ L F y (Function.update σ j a) (CoordinateIntegral.insert j t u)=
      coordinate χ L F (fixed σ j u) j y ((a:ℂ)+(t:ℂ)*I) := by
  simp only [integrand,kernel,shift,coordinate,line_insert]

/-- Good transverse coordinates lie inside the pole-free finite box. -/
def good (u : Fin 3 → ℝ) (R : ℝ) : Prop := ∀i,|u i|≤R

/-- Explicit one-coordinate error. Inside the transverse box it consists of two horizontal
edges and two vertical tails. Outside it retains the actual full contour difference. -/
def error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (y : ℝ) (σ : Fin 4 → ℝ) (j : Fin 4) (a b R : ℝ) (u : Fin 3 → ℝ) : ℂ := by
  classical
  let G := coordinate χ L F (fixed σ j u) j y
  exact if good u R then
    I*(horizontalIntegral G a b (-R)-horizontalIntegral G a b R)+tail G b R-tail G a R
  else verticalIntegral G b-verticalIntegral G a

lemma fixed_re (σ : Fin 4 → ℝ) (j i : Fin 4) (u : Fin 3 → ℝ) :
    (fixed σ j u i).re=σ i := by simp [fixed,verticalLine]

lemma fixed_im {σ : Fin 4 → ℝ} {j : Fin 4} {u : Fin 3 → ℝ} {R : ℝ}
    (hu : good u R) (i : Fin 4) (hij : i≠j) : |(fixed σ j u i).im|≤R := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
  simpa [fixed,verticalLine,CoordinateIntegral.insert] using hu k

/-- Exact full four-dimensional coordinate shift. Measurability and integrability of the
error follow from the actual integrable contour functions, not from a residual-bound premise. -/
theorem integral_shift {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ)
    (F : Amplitude) (y : ℝ) (σ : Fin 4 → ℝ) (j : Fin 4) {a b R : ℝ}
    (ha : 1/2<a) (hab : a≤b) (hR : 0≤R) (hy : R < |y|)
    (hσ : ∀i,i≠j → 1/2<σ i)
    (hF : ∀u,good u R → ∀z∈AnisotropicContourRectangle.rectangle a b R,
      DifferentiableAt ℂ (fun w=>F (Function.update (fixed σ j u) j w) y) z)
    (hia : Integrable (integrand χ L F y (Function.update σ j a)))
    (hib : Integrable (integrand χ L F y (Function.update σ j b))) :
    Integrable (error χ L F y σ j a b R) ∧
    (∫t : Space,integrand χ L F y (Function.update σ j b) t)=
      (∫t : Space,integrand χ L F y (Function.update σ j a) t)+
        ∫u : Fin 3 → ℝ,error χ L F y σ j a b R u := by
  have hia' := CoordinateIntegral.integrable_insert hia j
  have hib' := CoordinateIntegral.integrable_insert hib j
  have hinner : Integrable (fun u : Fin 3 → ℝ=>
      (∫t : ℝ,integrand χ L F y (Function.update σ j b) (CoordinateIntegral.insert j t u))-
      (∫t : ℝ,integrand χ L F y (Function.update σ j a) (CoordinateIntegral.insert j t u))) :=
    hib'.integral_prod_right.sub hia'.integral_prod_right
  have heq : (fun u : Fin 3 → ℝ=>
      (∫t : ℝ,integrand χ L F y (Function.update σ j b) (CoordinateIntegral.insert j t u))-
      (∫t : ℝ,integrand χ L F y (Function.update σ j a) (CoordinateIntegral.insert j t u)))=ᵐ[volume]
        error χ L F y σ j a b R := by
    filter_upwards [hia'.prod_left_ae,hib'.prod_left_ae] with u hua hub
    simp only [integrand_insert] at hua hub ⊢
    by_cases hu : good u R
    · have h := principal_coordinate_shift hq χ hχ L F (fixed σ j u) j ha hab hR hy
        (fun i hi=>by rw [fixed_re];exact hσ i hi) (fixed_im hu) (hF u hu) hua hub
      change verticalIntegral _ b-verticalIntegral _ a=_
      rw [h]
      simp only [error,hu,ite_true]
      ring
    · simp only [error,hu,ite_false,verticalIntegral]
  refine ⟨hinner.congr heq,?_⟩
  rw [CoordinateIntegral.integral_eq_insert hib j,CoordinateIntegral.integral_eq_insert hia j,
    ←integral_congr_ae heq,integral_sub hib'.integral_prod_right hia'.integral_prod_right]
  ring

end DirichletWeylBound.AnisotropicPrincipalCoordinate
