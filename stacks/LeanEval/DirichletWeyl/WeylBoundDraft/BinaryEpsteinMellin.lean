module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinSummability
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinMellin
open Complex UpperHalfPlane Set BinaryGaussianCoordinates BinaryGaussianBounds
open MultidimensionalPoisson BinaryPeriodicTheta BinaryThetaDecay BinaryEpsteinSummability

variable (q : ℕ) [NeZero q]

/-- The genuine full weighted binary lattice series, in canonical conductor normalization. -/
def series (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' n : Fin 2→ℤ,A (residues 2 q n)/((quadratic z (latticePoint 2 1 n)/(q:ℝ):ℝ):ℂ)^s

lemma hasSum_theta_tail (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    HasSum (fun n : Fin 2→ℤ=>if quadratic z (latticePoint 2 1 n)/(q:ℝ)=0 then 0 else
      A (residues 2 q n)*(Real.exp (-Real.pi*(quadratic z (latticePoint 2 1 n)/(q:ℝ))*t):ℂ))
      (theta q A z (t/q)-zeroTerm q A) := by
  classical
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he (n : Fin 2→ℤ) :
      (if quadratic z (latticePoint 2 1 n)/(q:ℝ)=0 then (0:ℂ) else
        A (residues 2 q n)*(Real.exp (-Real.pi*(quadratic z (latticePoint 2 1 n)/(q:ℝ))*t):ℂ))=
      (if n=0 then 0 else A (residues 2 q n)*
        Complex.exp (-((Real.pi*(t/q):ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))) := by
    simp only [div_eq_zero_iff,or_iff_left hq.ne',quadratic_eq_zero]
    congr 1
    rw [Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  simp_rw [he]
  rw [theta_sub_zero q A z (div_pos ht hq)]
  apply Summable.hasSum
  apply (summable_theta q A z (div_pos ht hq)).norm.of_norm_bounded
  intro n
  by_cases hn : n=0
  · simp only [ite_eq_left hn,norm_zero]
    exact norm_nonneg _
  · simp only [ite_eq_right hn,le_refl]

/-- Actual Mellin-to-lattice identification in the sharp convergent half-plane. -/
lemma hasSum_completed (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n : Fin 2→ℤ=>(Real.pi:ℂ)^(-s)*Complex.Gamma s*A (residues 2 q n)/
      ((quadratic z (latticePoint 2 1 n)/(q:ℝ):ℝ):ℂ)^s)
      (BinaryEpsteinContinuation.completed q A z s) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h := hasSum_mellin_pi_mul₀
    (fun n : Fin 2→ℤ=>div_nonneg (quadratic_nonneg z n) hq.le)
    (by linarith : 0<s.re) (fun t ht=>hasSum_theta_tail q A z ht)
    (summable_normalized q A z hs)
  rwa [(BinaryEpsteinContinuation.hasMellin q A z hs).2] at h

lemma completed_eq_series (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    BinaryEpsteinContinuation.completed q A z s=(Real.pi:ℂ)^(-s)*Complex.Gamma s*series q A z s := by
  rw [←(hasSum_completed q A z hs).tsum_eq,series]
  simp only [mul_div_assoc,tsum_mul_left]

end DirichletWeylBound.BinaryEpsteinMellin
