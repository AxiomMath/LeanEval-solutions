module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaModular

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaScalar
open Complex UpperHalfPlane Set BinaryPeriodicTheta BinaryThetaDecay BinaryThetaFEPair
open BinaryEpsteinContinuation BinaryThetaModular

variable (q : ℕ) [NeZero q]

lemma theta_smul (c : ℂ) (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (t : ℝ) :
    theta q (c • A) z t=c*theta q A z t := by
  simp only [theta,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

lemma zeroTerm_smul (c : ℂ) (A : (Fin 2→Fin q)→ℂ) :
    zeroTerm q (c • A)=c*zeroTerm q A := rfl

lemma zeroTerm_transform_smul (c : ℂ) (A : (Fin 2→Fin q)→ℂ) :
    zeroTerm q (BinaryThetaInversion.transform q (c • A))=
      c*zeroTerm q (BinaryThetaInversion.transform q A) := by
  rw [zeroTerm_transform,zeroTerm_transform]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

lemma modified_smul (c : ℂ) (A : (Fin 2→Fin q)→ℂ) (z : ℍ) :
    (pair q (c • A) z).f_modif=(fun x=>c*(pair q A z).f_modif x) := by
  unfold WeakFEPair.f_modif
  funext x
  simp only [pair,normalized,theta_smul,zeroTerm_smul,zeroTerm_transform_smul,Pi.add_apply,smul_eq_mul]
  by_cases h1 : x∈Ioi (1:ℝ) <;> by_cases h2 : x∈Ioo (0:ℝ) 1 <;>
    simp [Set.indicator,h1,h2] <;> ring

/-- Scalar covariance of the actual entire-plus-poles Mellin construction, at every s. -/
lemma completed_smul (c : ℂ) (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    completed q (c • A) z s=c*completed q A z s := by
  unfold completed WeakFEPair.Λ WeakFEPair.Λ₀
  rw [modified_smul]
  have hm : mellin (fun x=>c*(pair q A z).f_modif x) s=c*mellin (pair q A z).f_modif s :=
    mellin_const_smul _ s c
  rw [hm]
  simp only [pair,zeroTerm_smul,zeroTerm_transform_smul,smul_eq_mul]
  ring

end DirichletWeylBound.BinaryThetaScalar
