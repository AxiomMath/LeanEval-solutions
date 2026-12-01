module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterReciprocalExtension

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPrimitiveThresholdExtension
open Complex UpperHalfPlane
open BinaryPrimitiveContinuation
variable (q : ℕ) [NeZero q]

/-- All the original primitive-theta scalar except for its genuine Dirichlet L-factor. -/
def scalar (s : ℂ) : ℂ := (Real.pi:ℂ)^(-s)*Gamma s*(q:ℂ)^s

lemma scalar_ne_zero {s : ℂ} (hs : 0<s.re) : scalar q s≠0 := by
  exact mul_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Gamma_ne_zero_of_re_pos hs)) (q_cpow_ne_zero q s)

lemma analyticAt_scalar {s : ℂ} (hs : 0<s.re) : AnalyticAt ℂ (scalar q) s := by
  have hp := (differentiable_id.neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).analyticAt s
  have hq := (differentiable_id.const_cpow
    (Or.inl (show (q:ℂ)≠0 by exact_mod_cast NeZero.ne q))).analyticAt s
  exact (hp.mul (AllCuspScatteringRegularity.analyticAt_Gamma_region (.inl hs))).mul hq

/-- The original projected primitive continuation, with only the reciprocal principal pole filled. -/
def value (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) : ℂ :=
  (BinaryEpsteinContinuation.completed q A z s/scalar q s)*CharacterReciprocalExtension.value q ψ (2*s)

lemma value_eq (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) {s : ℂ}
    (hs : s≠1/2) : value q A ψ z s=continued q A ψ z s := by
  have h2 : 2*s≠1 := by intro he;apply hs;linear_combination he/2
  rw [value,CharacterReciprocalExtension.value_eq q ψ h2]
  unfold continued denominator scalar
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma analyticAt_value (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hc : AnalyticAt ℂ (BinaryEpsteinContinuation.completed q A z) s) :
    AnalyticAt ℂ (value q A ψ z) s := by
  apply (hc.div (analyticAt_scalar q (by linarith)) (scalar_ne_zero q (by linarith))).mul
  have h := CharacterReciprocalExtension.analyticAt_value q ψ (w:=2*s) (by simp;linarith)
  exact h.comp (f:=fun w : ℂ=>2*w) (analyticAt_const.mul analyticAt_id)

lemma continuousAt_value (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re)
    (hc : ContinuousAt (fun p : ℍ × ℂ=>BinaryEpsteinContinuation.completed q A p.1 p.2) (z,s)) :
    ContinuousAt (fun p : ℍ × ℂ=>value q A ψ p.1 p.2) (z,s) := by
  have hscalar := (analyticAt_scalar q (s:=s) (by linarith)).continuousAt.comp
    (f:=fun p : ℍ × ℂ=>p.2) (x:=(z,s)) continuousAt_snd
  apply (hc.div hscalar (scalar_ne_zero q (by linarith))).mul
  have h := (CharacterReciprocalExtension.analyticAt_value q ψ (w:=2*s) (by simp;linarith)).continuousAt
  exact h.comp (f:=fun p : ℍ × ℂ=>2*p.2) (x:=(z,s)) (continuousAt_const.mul continuousAt_snd)

end DirichletWeylBound.BinaryPrimitiveThresholdExtension
