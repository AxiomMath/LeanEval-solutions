module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaInversion
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryGaussianBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaDecay
open Complex UpperHalfPlane BinaryGaussianCoordinates BinaryGaussianFourier
open BinaryPeriodicTheta BinaryThetaInversion BinaryGaussianBounds MultidimensionalPoisson

variable (q : ℕ) [NeZero q]

/-- The actual zero-vector contribution, including its finite-residue weight. -/
def zeroTerm (A : (Fin 2→Fin q)→ℂ) : ℂ := A (residues 2 q (0:Fin 2→ℤ))

/-- A finite real constant obtained from the actual absolutely convergent half-parameter theta sum. -/
def bound (A : (Fin 2→Fin q)→ℂ) (z : ℍ) : ℝ :=
  ∑' n : Fin 2→ℤ,‖A (residues 2 q n)*
    Complex.exp (-((Real.pi/2:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖

lemma bound_nonneg (A : (Fin 2→Fin q)→ℂ) (z : ℍ) : 0≤bound q A z := tsum_nonneg (fun _=>norm_nonneg _)

lemma theta_sub_zero (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    theta q A z t-zeroTerm q A=∑' n : Fin 2→ℤ,if n=0 then 0 else
      A (residues 2 q n)*Complex.exp (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ)) := by
  classical
  have h := (summable_theta q A z ht).tsum_eq_add_tsum_ite (0:Fin 2→ℤ)
  change theta q A z t=_ at h
  have h0 : Complex.exp (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 (0:Fin 2→ℤ)):ℂ))=1 := by
    simp [quadratic,latticePoint]
  rw [h0,mul_one] at h
  rw [h]
  exact add_sub_cancel_left _ _

/-- Exponential decay of the genuine theta tail, without any zero-mode vanishing hypothesis. -/
lemma tail_bound (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 1≤t) :
    ‖theta q A z t-zeroTerm q A‖≤Real.exp (-(Real.pi*gap z/2)*t)*bound q A z := by
  classical
  rw [theta_sub_zero q A z (lt_of_lt_of_le (by norm_num) ht)]
  have hs : Summable (fun n : Fin 2→ℤ=>‖A (residues 2 q n)*
    Complex.exp (-((Real.pi/2:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖) := by
    simpa only [mul_one_div] using (summable_theta q A z (by norm_num : (0:ℝ)<1/2)).norm
  have hb (n : Fin 2→ℤ) :
      ‖if n=0 then (0:ℂ) else A (residues 2 q n)*
        Complex.exp (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖≤
      Real.exp (-(Real.pi*gap z/2)*t)*‖A (residues 2 q n)*
        Complex.exp (-((Real.pi/2:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖ := by
    by_cases hn : n=0
    · simp only [ite_eq_left hn,norm_zero]
      positivity
    · rw [ite_eq_right hn,norm_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_left (gaussian_decay z n hn ht) (norm_nonneg _)).trans_eq (by ring)
  have htSum := Summable.of_nonneg_of_le (fun n=>norm_nonneg _) hb (hs.mul_left _)
  exact (norm_tsum_le_tsum_norm htSum).trans ((htSum.tsum_le_tsum hb (hs.mul_left _)).trans_eq
    (by rw [tsum_mul_left];rfl))

end DirichletWeylBound.BinaryThetaDecay
