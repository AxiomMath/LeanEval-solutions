module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLLaplaceRange
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLLaplaceCoordinates
public import Mathlib.Analysis.SpecialFunctions.Arcosh

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLLaplacePolynomial
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry KLLaplacePackets KLLaplaceCoordinates

/-- Consecutive Laplace differences give the weighted monomial basis. -/
def basis (n : ℕ) : Hspace := spatialVector (Real.arcosh ((n:ℝ)+1))-spatialVector (Real.arcosh ((n:ℝ)+2))
def spectralBasis (n : ℕ) : Hspec := spectralVector (Real.arcosh ((n:ℝ)+1))-spectralVector (Real.arcosh ((n:ℝ)+2))

lemma embedding_basis (n : ℕ) : embedding (spectralBasis n)=basis n := by
  simp only [spectralBasis,basis,map_sub,KLLaplaceRange.embedding_spectralVector]

lemma basis_ae (n : ℕ) : (basis n : Positive→ℂ)=ᵐ[spatial] (fun x => (weight x:ℂ)*(coordinate x:ℂ)^n) := by
  filter_upwards [Lp.coeFn_sub (spatialVector (Real.arcosh ((n:ℝ)+1))) (spatialVector (Real.arcosh ((n:ℝ)+2))),
    spatialVector_ae (Real.arcosh ((n:ℝ)+1)),spatialVector_ae (Real.arcosh ((n:ℝ)+2))] with x hs h1 h2
  change (spatialVector (Real.arcosh ((n:ℝ)+1))-spatialVector (Real.arcosh ((n:ℝ)+2))) x=_
  rw [hs,Pi.sub_apply,h1,h2,value,value,
    Real.cosh_arcosh (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1),
    Real.cosh_arcosh (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+2)]
  have he : Real.exp (-((n:ℝ)+1)*(x:ℝ))-Real.exp (-(x:ℝ))-
      (Real.exp (-((n:ℝ)+2)*(x:ℝ))-Real.exp (-(x:ℝ)))=weight x*coordinate x^n := by
    rw [weight,coordinate,←Real.exp_nat_mul,sub_mul,←Real.exp_add,←Real.exp_add]
    rw [show -((n:ℝ)+1)*(x:ℝ)=-(x:ℝ)+(n:ℝ)*(-(x:ℝ)) by ring,
      show -((n:ℝ)+2)*(x:ℝ)= -2*(x:ℝ)+(n:ℝ)*(-(x:ℝ)) by ring]
    ring
  exact_mod_cast he

/-- The actual finite polynomial vector, already in the isometric synthesis range. -/
def polynomial (p : Polynomial ℝ) : Hspace := ∑ n∈p.support,(p.coeff n:ℂ) • basis n
def spectralPolynomial (p : Polynomial ℝ) : Hspec := ∑ n∈p.support,(p.coeff n:ℂ) • spectralBasis n

lemma embedding_polynomial (p : Polynomial ℝ) : embedding (spectralPolynomial p)=polynomial p := by
  simp only [spectralPolynomial,polynomial,map_sum,map_smul,embedding_basis]

lemma polynomial_ae (p : Polynomial ℝ) : (polynomial p : Positive→ℂ)=ᵐ[spatial]
    (fun x => (weight x:ℂ)*((p.eval (coordinate x):ℝ):ℂ)) := by
  have h : ∀ᵐ x ∂spatial,∀n : ℕ,((p.coeff n:ℂ) • basis n : Hspace) x=(p.coeff n:ℂ)*((weight x:ℂ)*(coordinate x:ℂ)^n) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_smul (p.coeff n:ℂ) (basis n),basis_ae n] with x hs hb
    simpa only [Pi.smul_apply,smul_eq_mul,hb] using hs
  filter_upwards [Lp.coeFn_finsetSum p.support (fun n => (p.coeff n:ℂ) • basis n),h] with x hs hx
  change (∑n∈p.support,(p.coeff n:ℂ) • basis n : Hspace) x=_
  rw [hs]
  simp only [Finset.sum_apply,hx]
  rw [Polynomial.eval_eq_sum,Polynomial.sum,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  push_cast
  ring

lemma approximation (g : core) {ε : ℝ} (hε : 0<ε) : ∃H : Hspec,
    ‖embedding H-toLp spatial g‖≤ε*‖basis 0‖ := by
  obtain ⟨p,q,hpq⟩ := KLLaplaceCoordinates.approximation g hε
  refine ⟨spectralPolynomial p+I • spectralPolynomial q,?_⟩
  rw [map_add,map_smul,embedding_polynomial,embedding_polynomial]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (polynomial p+I • polynomial q) (toLp spatial g),
    Lp.coeFn_add (polynomial p) (I • polynomial q),Lp.coeFn_smul I (polynomial q),
    polynomial_ae p,polynomial_ae q,toLp_ae spatial g,basis_ae 0] with x hd ha hi hp hq hg hb
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hd ha hi
  rw [hd,ha,hi,hp,hq,hg,hb,pow_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos x.property)]
  convert (hpq x).le using 1
  congr 1
  ring

end DirichletWeylBound.KLLaplacePolynomial
