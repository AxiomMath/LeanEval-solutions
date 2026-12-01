module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaFEPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinContinuation
open Complex UpperHalfPlane MeasureTheory Filter
open BinaryPeriodicTheta BinaryThetaInversion BinaryThetaDecay BinaryThetaFEPair
open scoped Topology

variable (q : ℕ) [NeZero q]

/-- Actual completed binary Epstein continuation produced from the proved theta FE pair. -/
def completed (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ := (pair q A z).Λ s

/-- Its actual Fourier-dual continuation, with the same source normalization. -/
def dualCompleted (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ := (pair q A z).symm.Λ s

/-- The genuine entire part after retaining the two explicit constant-term poles. -/
def entire (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ := (pair q A z).Λ₀ s

lemma differentiable_entire (A : (Fin 2→Fin q)→ℂ) (z : ℍ) : Differentiable ℂ (entire q A z) :=
  (pair q A z).differentiable_Λ₀

lemma completed_eq (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    completed q A z s=entire q A z s-(1/s)*zeroTerm q A-
      ((q:ℂ)⁻¹/(1-s))*zeroTerm q (transform q A) := by
  simp only [completed,entire,WeakFEPair.Λ,pair,smul_eq_mul,Complex.ofReal_one]

lemma analyticAt_completed (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ}
    (hs : s≠0) (hs1 : s≠1) : AnalyticAt ℂ (completed q A z) s := by
  have he : completed q A z=(fun w=>entire q A z w-(1/w)*zeroTerm q A-
      ((q:ℂ)⁻¹/(1-w))*zeroTerm q (transform q A)) := funext (completed_eq q A z)
  rw [he]
  exact (((differentiable_entire q A z).analyticAt s).sub
    ((analyticAt_const.div analyticAt_id hs).mul analyticAt_const)).sub
    ((analyticAt_const.div (analyticAt_const.sub analyticAt_id)
      (sub_ne_zero.mpr hs1.symm)).mul analyticAt_const)

/-- The continuation agrees with the actual convergent normalized theta Mellin integral. -/
lemma hasMellin (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    HasMellin (fun x=>theta q A z (x/q)-zeroTerm q A) s (completed q A z s) :=
  (pair q A z).hasMellin hs

lemma dual_hasMellin (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    HasMellin (fun x=>theta q (transform q A) z (x/q)-zeroTerm q (transform q A)) s
      (dualCompleted q A z s) :=
  (pair q A z).symm.hasMellin hs

/-- The actual completed functional equation, retaining its exact finite Fourier root factor. -/
lemma functional_equation (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    completed q A z (1-s)=(q:ℂ)⁻¹*dualCompleted q A z s := by
  simpa only [pair,Complex.ofReal_one,smul_eq_mul,completed,dualCompleted] using
    (pair q A z).functional_equation s

lemma residue_one (A : (Fin 2→Fin q)→ℂ) (z : ℍ) :
    Tendsto (fun s : ℂ=>(s-1)*completed q A z s) (𝓝[≠] 1)
      (𝓝 ((q:ℂ)⁻¹*zeroTerm q (transform q A))) := by
  simpa only [pair,Complex.ofReal_one,smul_eq_mul,completed] using (pair q A z).Λ_residue_k

lemma residue_zero (A : (Fin 2→Fin q)→ℂ) (z : ℍ) :
    Tendsto (fun s : ℂ=>s*completed q A z s) (𝓝[≠] 0) (𝓝 (-zeroTerm q A)) := by
  simpa only [pair,smul_eq_mul,completed] using (pair q A z).Λ_residue_zero

end DirichletWeylBound.BinaryEpsteinContinuation
