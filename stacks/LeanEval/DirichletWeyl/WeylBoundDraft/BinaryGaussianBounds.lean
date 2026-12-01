module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPeriodicTheta

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryGaussianBounds
open Complex UpperHalfPlane BinaryGaussianCoordinates BinaryGaussianFourier MultidimensionalPoisson

/-- A positive, actual lower bound for the binary form relative to the ambient Euclidean norm. -/
def gap (z : ℍ) : ℝ := (1+‖(coordinates z).symm.toContinuousLinearMap‖)⁻¹^2

lemma gap_pos (z : ℍ) : 0<gap z := by unfold gap; positivity

lemma quadratic_lower (z : ℍ) (v : Space) : gap z*‖v‖^2≤quadratic z v := by
  let B : ℝ := 1+‖(coordinates z).symm.toContinuousLinearMap‖
  have hB : 0<B := by dsimp [B];positivity
  have hv : ‖v‖≤B*‖coordinates z v‖ := by
    calc
      ‖v‖=‖(coordinates z).symm (coordinates z v)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _≤‖(coordinates z).symm.toContinuousLinearMap‖*‖coordinates z v‖ :=
        (coordinates z).symm.toContinuousLinearMap.le_opNorm _
      _≤B*‖coordinates z v‖ := by dsimp [B];nlinarith [norm_nonneg (coordinates z v)]
  have hsq := mul_self_le_mul_self (norm_nonneg v) hv
  rw [←norm_coordinates]
  change B⁻¹^2*‖v‖^2≤‖coordinates z v‖^2
  rw [inv_pow,←div_eq_inv_mul]
  apply (div_le_iff₀ (sq_pos_of_pos hB)).mpr
  nlinarith

lemma lattice_norm_ge_one (n : Fin 2→ℤ) (hn : n≠0) : 1≤‖latticePoint 2 1 n‖ := by
  obtain ⟨i,hi⟩ : ∃ i,n i≠0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  have h1 : (1:ℝ)≤|(n i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact h1.trans (by simpa [latticePoint] using PiLp.norm_apply_le (latticePoint 2 1 n) i)

lemma lattice_gap (z : ℍ) (n : Fin 2→ℤ) (hn : n≠0) : gap z≤quadratic z (latticePoint 2 1 n) := by
  have h := quadratic_lower z (latticePoint 2 1 n)
  have hn1 := lattice_norm_ge_one n hn
  have hn2 : (1:ℝ)≤‖latticePoint 2 1 n‖^2 := by nlinarith
  have hh : gap z≤gap z*‖latticePoint 2 1 n‖^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn2 (gap_pos z).le
  exact hh.trans h

/-- A literal exponential tail estimate retaining half of the Gaussian for summation. -/
lemma gaussian_decay (z : ℍ) (n : Fin 2→ℤ) (hn : n≠0) {t : ℝ} (ht : 1≤t) :
    ‖Complex.exp (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖≤
      Real.exp (-(Real.pi*gap z/2)*t)*
        ‖Complex.exp (-((Real.pi/2:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖ := by
  have hQ := lattice_gap z n hn
  have hQ0 : 0≤quadratic z (latticePoint 2 1 n) := (gap_pos z).le.trans hQ
  have hmul := mul_le_mul_of_nonneg_left hQ (show 0≤t by linarith)
  have hmore := mul_nonneg (show 0≤t-1 by linarith) hQ0
  rw [Complex.norm_exp,Complex.norm_exp,←Real.exp_add,Real.exp_le_exp]
  simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  nlinarith [Real.pi_pos]

end DirichletWeylBound.BinaryGaussianBounds
