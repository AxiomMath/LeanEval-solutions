module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshStationaryPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryTaylor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.CoshSpectralOperator

def derivative (k : ℕ) (H : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  (SchwartzMap.derivCLM ℂ ℂ)^[k] H

def coefficient (s x : ℝ) (j : ℕ) : ℂ := ((s : ℂ)*I/(2*(x : ℂ)))^j/(j.factorial : ℂ)

def expansion (N : ℕ) (s x : ℝ) (H : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  ∑ j∈Finset.range N, coefficient s x j • derivative (2*j) H

lemma derivative_apply (k : ℕ) (H : SchwartzMap ℝ ℂ) (u : ℝ) :
    derivative k H u=iteratedDeriv k H u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have he : derivative (k+1) H=SchwartzMap.derivCLM ℂ ℂ (derivative k H) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,SchwartzMap.derivCLM_apply,iteratedDeriv_succ]
    congr 1
    exact funext ih

lemma fourier_deriv (H : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    (𝓕 (SchwartzMap.derivCLM ℂ ℂ H) : SchwartzMap ℝ ℂ) ξ=
      (2*(Real.pi : ℂ)*I*(ξ : ℂ))*(𝓕 H) ξ := by
  have hi : Integrable (deriv (H : ℝ → ℂ)) := (SchwartzMap.derivCLM ℂ ℂ H).integrable
  have he := congrFun (Real.fourier_deriv H.integrable H.differentiable hi) ξ
  exact he

lemma fourier_derivative (k : ℕ) (H : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    (𝓕 (derivative k H) : SchwartzMap ℝ ℂ) ξ=
      (2*(Real.pi : ℂ)*I*(ξ : ℂ))^k*(𝓕 H) ξ := by
  induction k with
  | zero => simp [derivative]
  | succ k ih =>
    have he : derivative (k+1) H=SchwartzMap.derivCLM ℂ ℂ (derivative k H) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,fourier_deriv,ih,pow_succ]
    ring

lemma coefficient_mul (s x : ℝ) (j : ℕ) (ξ : ℝ) :
    coefficient s x j*(2*(Real.pi : ℂ)*I*(ξ : ℂ))^(2*j)=
      (I*((-2*s*Real.pi^2*ξ^2/x : ℝ) : ℂ))^j/(j.factorial : ℂ) := by
  have he : ((s : ℂ)*I/(2*(x : ℂ)))*(2*(Real.pi : ℂ)*I*(ξ : ℂ))^2=
      I*((-2*s*Real.pi^2*ξ^2/x : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp
  unfold coefficient
  rw [pow_mul,div_mul_eq_mul_div,← mul_pow,he]

/-- The finite coefficients are actual even derivatives of the true normal-form amplitude. -/
lemma expansion_apply (N : ℕ) (s x : ℝ) (H : SchwartzMap ℝ ℂ) (u : ℝ) :
    expansion N s x H u=∑ j∈Finset.range N,
      ((s : ℂ)*I/(2*(x : ℂ)))^j/(j.factorial : ℂ)*iteratedDeriv (2*j) H u := by
  simp only [expansion,sum_apply,smul_apply,smul_eq_mul,derivative_apply,coefficient]

lemma fourier_expansion (N : ℕ) (s x : ℝ) (H : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    (𝓕 (expansion N s x H) : SchwartzMap ℝ ℂ) ξ=
      (𝓕 H) ξ*TripleStationaryTaylor.polynomial N (-2*s*Real.pi^2*ξ^2/x) := by
  simp only [expansion,FourierTransform.fourier_sum,FourierTransform.fourier_smul,
    sum_apply,smul_apply,smul_eq_mul]
  unfold TripleStationaryTaylor.polynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [fourier_derivative,← mul_assoc,coefficient_mul]
  ring

lemma expansion_one (s x : ℝ) (H : SchwartzMap ℝ ℂ) : expansion 1 s x H=H := by
  simp [expansion,coefficient,derivative]

end DirichletWeylBound.CoshSpectralOperator
