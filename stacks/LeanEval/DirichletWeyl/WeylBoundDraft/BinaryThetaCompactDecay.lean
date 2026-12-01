module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaSpatial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaCompactDecay
open Complex UpperHalfPlane Set
open BinaryGaussianCoordinates BinaryPeriodicTheta BinaryGaussianCompactBounds MultidimensionalPoisson
open BinaryThetaSpatial BinaryThetaDecay BinaryGaussianBounds
variable (q : ℕ) [NeZero q]

lemma term_tail (A : (Fin 2→Fin q)→ℂ) {a c t : ℝ} (ha : 0<a) (hc : 0<c)
    (ht : a≤t) {z : ℍ} (hz : ∀ v : Space,c*‖v‖^2≤quadratic z v)
    (n : Fin 2→ℤ) (hn : n≠0) :
    ‖A (residues 2 q n)*Complex.exp
      (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖≤
      Real.exp (-(Real.pi*c/2)*t)*majorant q A (a*c/2) n := by
  have ht0 : 0≤t := ha.le.trans ht
  have hN := lattice_norm_ge_one n hn
  have hN2 : 1≤‖latticePoint 2 1 n‖^2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left (hz (latticePoint 2 1 n)) ht0
  have h2 := mul_le_mul_of_nonneg_left hN2 (show 0≤t*c by positivity)
  have h3 := mul_le_mul_of_nonneg_right ht (show 0≤c*‖latticePoint 2 1 n‖^2 by positivity)
  rw [norm_mul,Complex.norm_exp]
  simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero,majorant]
  rw [←mul_assoc,mul_comm (Real.exp _) ‖A (residues 2 q n)‖,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos]

lemma tail_bound (A : (Fin 2→Fin q)→ℂ) {a c t : ℝ} (ha : 0<a) (hc : 0<c)
    (ht : a≤t) {z : ℍ} (hz : ∀ v : Space,c*‖v‖^2≤quadratic z v) :
    ‖theta q A z t-zeroTerm q A‖≤
      Real.exp (-(Real.pi*c/2)*t)*(∑' n : Fin 2→ℤ,majorant q A (a*c/2) n) := by
  classical
  rw [theta_sub_zero q A z (ha.trans_le ht)]
  have hs := summable_majorant q A (by positivity : 0<a*c/2)
  have hb (n : Fin 2→ℤ) :
      ‖if n=0 then (0:ℂ) else A (residues 2 q n)*Complex.exp
        (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖≤
        Real.exp (-(Real.pi*c/2)*t)*majorant q A (a*c/2) n := by
    by_cases hn : n=0
    · rw [ite_eq_left hn,norm_zero]
      unfold majorant
      positivity
    · rw [ite_eq_right hn]
      exact term_tail q A ha hc ht hz n hn
  have htSum := Summable.of_nonneg_of_le (fun n=>norm_nonneg _) hb (hs.mul_left _)
  exact (norm_tsum_le_tsum_norm htSum).trans ((htSum.tsum_le_tsum hb (hs.mul_left _)).trans_eq
    (by rw [tsum_mul_left]))

/-- Uniform positive exponential decay of the actual theta tail over any compact spatial set.
The original zero-vector residue term is retained exactly. -/
lemma compact_tail (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K)
    {a : ℝ} (ha : 0<a) : ∃ C k : ℝ, 0≤C ∧ 0<k ∧
      ∀ z∈K, ∀ t : ℝ, a≤t → ‖theta q A z t-zeroTerm q A‖≤C*Real.exp (-k*t) := by
  obtain ⟨c,hc,hbound⟩ := compact_lower hK
  refine ⟨∑' n : Fin 2→ℤ,majorant q A (a*c/2) n,Real.pi*c/2,
    tsum_nonneg (fun n=>by unfold majorant;positivity),by positivity,?_⟩
  intro z hz t ht
  exact (tail_bound q A ha hc ht (hbound z hz)).trans_eq (mul_comm _ _)

end DirichletWeylBound.BinaryThetaCompactDecay
