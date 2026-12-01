module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedZetaScattering
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringEulerFactors
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticScatteringScalar
open Complex EisensteinCriticalDomain EisensteinContinuation
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The actual coefficient of the secondary power in the original infinity constant term. -/
def scalar (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  scatteringFactor χ (criticalPoint t)*riemannZeta (2*I*(t:ℂ))

lemma eq_base (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (t : ℝ) (ht : t≠0) :
    scalar χ t=CompletedZetaScattering.base t*(q.totient:ℂ)/(q:ℂ)^(1+2*I*(t:ℂ))/
      (∏ p∈q.primeFactors, (1-(p:ℂ)^(-(1+2*I*(t:ℂ))))) := by
  have hs : 1+2*I*(t:ℂ)≠1 := by intro h; have := congrArg Complex.im h; simp at this; exact ht (by linarith)
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N:=q) hs
  unfold scalar scatteringFactor
  simp only [EisensteinScattering.squareIndicator,hχ,ite_true,one_mul]
  rw [show criticalPoint t-1/2=I*(t:ℂ) by unfold criticalPoint; ring,
    show 2*criticalPoint t=1+2*I*(t:ℂ) by unfold criticalPoint; ring]
  change _ / DirichletCharacter.LFunctionTrivChar q (1+2*I*(t:ℂ)) * _ = _
  rw [hL]
  unfold CompletedZetaScattering.base criticalPoint
  ring

/-- Exact level-dependent norm of the original quadratic diagonal scattering coefficient. -/
theorem norm_eq (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (t : ℝ) (ht : t≠0) :
    ‖scalar χ t‖=(q.totient:ℝ)/(q:ℝ)*
      (∏ p∈q.primeFactors, ‖1-(p:ℂ)^(-(1+2*I*(t:ℂ)))‖⁻¹) := by
  rw [eq_base χ hχ t ht,norm_div,norm_div,norm_mul,CompletedZetaScattering.norm_base ht,
    one_mul,Complex.norm_natCast,Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
  rw [show (1+2*I*(t:ℂ)).re=1 by simp,Real.rpow_one]
  simp only [norm_prod,div_eq_mul_inv,Finset.prod_inv_distrib]

/-- The actual diagonal scattering is contractive, without primitive-square or parity assumptions. -/
theorem norm_le_one (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (t : ℝ) (ht : t≠0) :
    ‖scalar χ t‖≤1 := by
  rw [norm_eq χ hχ t ht]
  exact ScatteringEulerFactors.product_bound q (NeZero.ne q) (by simp)

lemma norm_level_one (χ : DirichletCharacter ℂ 1) (hχ : χ^2=1) (t : ℝ) (ht : t≠0) :
    ‖scalar χ t‖=1 := by simpa using norm_eq χ hχ t ht

lemma real_cpow_conj (a : ℝ) (ha : 0≤a) (s : ℂ) :
    (a:ℂ)^(conj s)=conj ((a:ℂ)^s) := by
  simpa only [conj_ofReal,conj_conj] using
    Complex.conj_cpow (a:ℂ) (conj s) (by rw [arg_ofReal_of_nonneg ha]; exact Real.pi_ne_zero.symm)

lemma nat_cpow_conj (a : ℕ) (s : ℂ) :
    (a:ℂ)^(conj s)=conj ((a:ℂ)^s) := by
  simpa only [Complex.ofReal_natCast] using real_cpow_conj a (Nat.cast_nonneg a) s

/-- Hermitian symmetry of the genuine scalar, including its imprimitive Euler factors. -/
theorem scalar_conj (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (t : ℝ) (ht : t≠0) :
    scalar χ (-t)=conj (scalar χ t) := by
  rw [eq_base χ hχ (-t) (neg_ne_zero.mpr ht),eq_base χ hχ t ht,CompletedZetaScattering.base_conj ht]
  have he : 1+2*I*((-t:ℝ):ℂ)=conj (1+2*I*(t:ℂ)) := by
    simp only [ofReal_neg,map_add,map_mul,map_one,map_ofNat,conj_I,conj_ofReal]
    ring
  rw [he,nat_cpow_conj q]
  have hp : (∏ p∈q.primeFactors, (1-(p:ℂ)^(-conj (1+2*I*(t:ℂ)))))=
      conj (∏ p∈q.primeFactors, (1-(p:ℂ)^(-(1+2*I*(t:ℂ))))) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [map_sub,map_one,←nat_cpow_conj p,map_neg]
  rw [hp]
  simp only [map_div₀,map_mul,Complex.conj_natCast]

end DirichletWeylBound.QuadraticScatteringScalar
