module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveThresholdExtension
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinSpatial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPrimitivePoleRegularization
open Complex UpperHalfPlane BinaryThetaDecay BinaryThetaInversion
variable (q : ℕ) [NeZero q]

/-- Genuine analytic pole-one regularization of the completed theta Mellin function. -/
def completed (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  (s-1)*(BinaryEpsteinContinuation.entire q A z s-(1/s)*zeroTerm q A)+
    (q:ℂ)⁻¹*zeroTerm q (transform q A)

lemma completed_eq (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : s≠1) :
    completed q A z s=(s-1)*BinaryEpsteinContinuation.completed q A z s := by
  rw [completed,BinaryEpsteinContinuation.completed_eq]
  field_simp
  ring

lemma analyticAt_completed (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : s≠0) :
    AnalyticAt ℂ (completed q A z) s := by
  exact ((analyticAt_id.sub analyticAt_const).mul
    (((BinaryEpsteinContinuation.differentiable_entire q A z).analyticAt s).sub
      ((analyticAt_const.div analyticAt_id hs).mul analyticAt_const))).add analyticAt_const

lemma continuousAt_completed (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : s≠0) :
    ContinuousAt (fun p : ℍ × ℂ=>completed q A p.1 p.2) (z,s) := by
  exact ((continuousAt_snd.sub continuousAt_const).mul
    ((BinaryEpsteinSpatial.continuous_entire q A).continuousAt.sub
      ((continuousAt_const.div continuousAt_snd hs).mul continuousAt_const))).add continuousAt_const

lemma completed_one (A : (Fin 2→Fin q)→ℂ) (z : ℍ) :
    completed q A z 1=(q:ℂ)⁻¹*zeroTerm q (transform q A) := by simp [completed]

/-- The actual primitive scalar, with both the pole atone regularized and the reciprocal threshold filled. -/
def value (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) : ℂ :=
  (completed q A z s/BinaryPrimitiveThresholdExtension.scalar q s)*
    CharacterReciprocalExtension.value q ψ (2*s)

lemma value_eq (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) {s : ℂ}
    (hs : s≠1) : value q A ψ z s=(s-1)*BinaryPrimitiveThresholdExtension.value q A ψ z s := by
  rw [value,completed_eq q A z hs,BinaryPrimitiveThresholdExtension.value]
  ring

lemma analyticAt_value (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) : AnalyticAt ℂ (value q A ψ z) s := by
  have h0 : s≠0 := by intro he;rw [he,zero_re] at hs;linarith
  apply ((analyticAt_completed q A z h0).div
    (BinaryPrimitiveThresholdExtension.analyticAt_scalar q (by linarith))
    (BinaryPrimitiveThresholdExtension.scalar_ne_zero q (by linarith))).mul
  exact (CharacterReciprocalExtension.analyticAt_value q ψ (w:=2*s) (by simp;linarith)).comp
    (f:=fun w : ℂ=>2*w) (analyticAt_const.mul analyticAt_id)

lemma continuousAt_value (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) : ContinuousAt (fun p : ℍ × ℂ=>value q A ψ p.1 p.2) (z,s) := by
  have h0 : s≠0 := by intro he;rw [he,zero_re] at hs;linarith
  have hscalar := (BinaryPrimitiveThresholdExtension.analyticAt_scalar q (s:=s)
    (by linarith)).continuousAt.comp (f:=fun p : ℍ × ℂ=>p.2) (x:=(z,s)) continuousAt_snd
  apply ((continuousAt_completed q A z h0).div hscalar
    (BinaryPrimitiveThresholdExtension.scalar_ne_zero q (by linarith))).mul
  exact (CharacterReciprocalExtension.analyticAt_value q ψ (w:=2*s)
    (by simp;linarith)).continuousAt.comp (f:=fun p : ℍ × ℂ=>2*p.2) (x:=(z,s))
      (continuousAt_const.mul continuousAt_snd)

end DirichletWeylBound.BinaryPrimitivePoleRegularization
