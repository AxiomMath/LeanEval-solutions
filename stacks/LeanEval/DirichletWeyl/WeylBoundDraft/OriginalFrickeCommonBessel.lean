module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareBesselScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeFiniteBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualFrickeDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickeCommonBessel
open Complex MeasureTheory Set OriginalPoincareBessel PoincareBesselScaling EisensteinCriticalDomain
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The finite selected Hecke polynomial with one common spectral variable. -/
def heckePolynomial {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ) (t : ℝ) : ℂ :=
  ∑ i∈s,a i*conj (EisensteinHecke.coefficient q χ (-t) (n i))

/-- The actual nonnegative common Bessel weight in the normalized continuous density. -/
def weight (φ : ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.cosh (Real.pi*t)*‖transform (I*(t:ℂ)) 1 φ‖^2

lemma weight_nonneg (φ : ℝ → ℂ) (t : ℝ) : 0≤weight φ t := by
  unfold weight
  positivity

omit [NeZero q] in
lemma polynomial_eq {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ)
    (φ : ℝ → ℂ) (hn : ∀i∈s,0<n i) (t : ℝ) :
    OriginalFrickeFiniteBessel.polynomial χ s a n (fun i => seed (n i) φ) t =
      heckePolynomial χ s a n t*transform (I*(t:ℂ)) 1 φ := by
  rw [OriginalFrickeFiniteBessel.polynomial,heckePolynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [transform_eq _ (n i) (hn i hi)]

lemma density_eq {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ)
    (φ : ℝ → ℂ) (hn : ∀i∈s,0<n i) (t : ℝ) :
    ‖FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)‖^2*
      ‖OriginalFrickeFiniteBessel.polynomial χ s a n (fun i => seed (n i) φ) t‖^2 =
      ActualFrickeDensity.actualDensity χ t*weight φ t*‖heckePolynomial χ s a n t‖^2 := by
  rw [polynomial_eq χ s a n φ hn t,norm_mul,mul_pow]
  unfold ActualFrickeDensity.actualDensity weight
  have hc := (Real.cosh_pos (Real.pi*t)).ne'
  field_simp

variable {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ)
  (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N)
  (φ : ℝ → ℂ) (hφ : Continuous φ) {l u : ℝ} (hl : 0<l) (hu : 0≤u)
  (hs : Function.support φ⊆Icc l u) (hχ : χ^2≠1)

include hN hn hnN hφ hl hu hs hχ in
lemma integrable_density : Integrable (fun t : ℝ =>
    ActualFrickeDensity.actualDensity χ t*weight φ t*‖heckePolynomial χ s a n t‖^2) := by
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have h := OriginalFrickeFiniteBessel.integrable_density χ hχ s a n (fun i => seed (n i) φ)
    (fun i => PoincareBesselScaling.continuous (n i) φ hφ) (div_pos hl hNR)
    (fun i => support_uniform (n i) N (hn i) (hnN i) φ hl hu hs) (fun i _ => hn i)
  simpa only [density_eq χ s a n φ (fun i _ => hn i)] using h

include hN hn hnN hφ hu hs hχ in
/-- A genuine finite selected-Hecke polynomial with one common Bessel weight is bounded by
its exact character-twisted finite diagonal-plus-Kloosterman matrix. -/
theorem geometric_bound :
    (2*Real.pi)⁻¹*(∫ t : ℝ,ActualFrickeDensity.actualDensity χ t*weight φ t*
      ‖heckePolynomial χ s a n t‖^2) ≤
      (OriginalEisensteinFiniteGeometry.geometricMatrix χ s
        (fun i => a i*conj (χ (n i:ZMod q))) (fun i => (n i:ℤ))
        (fun i => seed (n i) φ) (show 0<l/(N:ℝ) from div_pos hl (by exact_mod_cast hN))).re := by
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have h := OriginalFrickeFiniteBessel.geometric_bound χ hχ s a n (fun i => seed (n i) φ)
    (fun i => PoincareBesselScaling.continuous (n i) φ hφ) (div_pos hl hNR)
    (fun i => support_uniform (n i) N (hn i) (hnN i) φ hl hu hs) (fun i _ => hn i)
  simpa only [density_eq χ s a n φ (fun i _ => hn i)] using h

end DirichletWeylBound.OriginalFrickeCommonBessel
