module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinIntegration
open Complex MeasureTheory PoincareSeries PoincareFourier NonholomorphicEisenstein
variable {q : ℕ} [NeZero q]
local instance instCountableLeftCoset : Countable (LeftCoset q) := Function.Injective.countable (row_injective q)

/-- The genuine Eisenstein function viewed from cusp zero, initially in the convergent half-plane. -/
def value (χ : DirichletCharacter ℂ q) (s : ℂ) (z : UpperHalfPlane) : ℂ :=
  eisenstein (χ⁻¹) s (FrickeMatrix.W q • z)

/-- Literal signed horizontal Fourier integral of the actual transformed function. -/
def coefficient (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ) (y : ℝ) (hy : 0<y) : ℂ :=
  ∫ x : ℝ in 0..1, value χ s (point x y hy)*phase (-(n:ℝ)*x)

def integrand (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ) (y : ℝ) (hy : 0<y)
    (u : LeftCoset q) (x : ℝ) : ℂ :=
  summand (χ⁻¹) s u (FrickeMatrix.W q • point x y hy)*phase (-(n:ℝ)*x)

def summandIntegral (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ) (y : ℝ) (hy : 0<y)
    (u : LeftCoset q) : ℂ := ∫ x : ℝ in 0..1, integrand χ s n y hy u x

lemma continuous_integrand (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ)
    (y : ℝ) (hy : 0<y) (u : LeftCoset q) : Continuous (integrand χ s n y hy u) := by
  have hc : Continuous (fun x : ℝ => (FrickeMatrix.W q • point x y hy,s)) :=
    ((continuous_const_smul (FrickeMatrix.W q)).comp (continuous_point y hy)).prodMk continuous_const
  exact ((continuous_summand (χ⁻¹) u).comp hc).mul (by unfold phase; fun_prop)

lemma interval_majorant (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re)
    (n : ℤ) (y : ℝ) (hy : 0<y) :
    ∃ M : LeftCoset q → ℝ, Summable M ∧
      ∀ u x, x∈Set.Icc (0:ℝ) 1 → ‖integrand χ s n y hy u x‖≤M u := by
  let f : ℝ → UpperHalfPlane × ℂ := fun x => (FrickeMatrix.W q • point x y hy,s)
  have hf : Continuous f :=
    ((continuous_const_smul (FrickeMatrix.W q)).comp (continuous_point y hy)).prodMk continuous_const
  obtain ⟨M,hM,hb⟩ := compact_majorant (χ⁻¹) (isCompact_Icc.image hf)
    (show ∀ p ∈ f '' Set.Icc (0:ℝ) 1, 1<p.2.re from by rintro p ⟨x,hx,rfl⟩; exact hs)
  refine ⟨M,hM,?_⟩
  intro u x hx
  simpa only [integrand,norm_mul,norm_phase,mul_one] using hb u (f x) ⟨x,hx,rfl⟩

lemma summable_norm_integrals (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re)
    (n : ℤ) (y : ℝ) (hy : 0<y) :
    Summable (fun u : LeftCoset q => ∫ x : ℝ in 0..1, ‖integrand χ s n y hy u x‖) := by
  obtain ⟨M,hM,hb⟩ := interval_majorant χ hs n y hy
  apply hM.of_norm_bounded
  intro u
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun x => ‖integrand χ s n y hy u x‖) (C := M u) (by
      intro x hx
      simpa only [norm_norm] using hb u x
        (Set.Ioc_subset_Icc_self (by simpa only [Set.uIoc_of_le zero_le_one] using hx)))
  simpa using h

lemma summable_summandIntegral (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re)
    (n : ℤ) (y : ℝ) (hy : 0<y) : Summable (summandIntegral χ s n y hy) := by
  obtain ⟨M,hM,hb⟩ := interval_majorant χ hs n y hy
  apply hM.of_norm_bounded
  intro u
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := integrand χ s n y hy u) (C := M u) (by
      intro x hx
      exact hb u x (Set.Ioc_subset_Icc_self (by simpa only [Set.uIoc_of_le zero_le_one] using hx)))
  simpa [summandIntegral] using h

/-- Absolute majorants justify every signed Fourier integral of the original Fricke series. -/
theorem coefficient_eq_tsum (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re)
    (n : ℤ) (y : ℝ) (hy : 0<y) : coefficient χ s n y hy = ∑' u, summandIntegral χ s n y hy u := by
  have hi (u : LeftCoset q) : IntegrableOn (integrand χ s n y hy u) (Set.Ioc (0:ℝ) 1) :=
    ((continuous_integrand χ s n y hy u).intervalIntegrable 0 1).1
  have hn : Summable (fun u : LeftCoset q => ∫ x in Set.Ioc (0:ℝ) 1, ‖integrand χ s n y hy u x‖) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using summable_norm_integrals χ hs n y hy
  have h := integral_tsum_of_summable_integral_norm hi hn
  simpa only [coefficient,value,summandIntegral,integrand,intervalIntegral.integral_of_le zero_le_one,
    tsum_mul_right,eisenstein_eq_tsum] using h.symm

end DirichletWeylBound.FrickeEisensteinIntegration
