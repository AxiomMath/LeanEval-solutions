module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinRegularized
open Complex UpperHalfPlane BinaryEpsteinContinuation BinaryThetaInversion BinaryThetaDecay
variable (q : ℕ) [NeZero q]

/-- The actual pole-one regularization retaining both original finite theta constants. -/
def regularized (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  (s-1)*entire q A z s-((s-1)/s)*zeroTerm q A+(q:ℂ)⁻¹*zeroTerm q (transform q A)

lemma regularized_eq (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : s≠1) :
    regularized q A z s=(s-1)*completed q A z s := by
  have h : (s-1)*((q:ℂ)⁻¹/(1-s))= -(q:ℂ)⁻¹ := by
    have h1 : 1-s≠0 := sub_ne_zero.mpr hs.symm
    apply (mul_right_cancel₀ h1)
    field_simp
    ring
  rw [completed_eq]
  unfold regularized
  calc
    _=(s-1)*entire q A z s-(s-1)*((1/s)*zeroTerm q A)-
      ((s-1)*((q:ℂ)⁻¹/(1-s)))*zeroTerm q (transform q A) := by rw [h];ring
    _=_ := by ring

lemma analyticAt_regularized (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : s≠0) :
    AnalyticAt ℂ (regularized q A z) s :=
  (((analyticAt_id.sub analyticAt_const).mul ((differentiable_entire q A z).analyticAt s)).sub
    (((analyticAt_id.sub analyticAt_const).div analyticAt_id hs).mul analyticAt_const)).add analyticAt_const

end DirichletWeylBound.BinaryEpsteinRegularized
