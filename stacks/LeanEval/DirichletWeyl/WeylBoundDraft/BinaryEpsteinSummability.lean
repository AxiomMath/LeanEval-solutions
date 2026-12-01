module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryGaussianBounds
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinSummability
open Complex UpperHalfPlane BinaryGaussianCoordinates BinaryGaussianBounds MultidimensionalPoisson

lemma lattice_sup_le (n : Fin 2→ℤ) : ‖n‖≤‖latticePoint 2 1 n‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [←Int.norm_cast_real]
  simpa [latticePoint] using PiLp.norm_apply_le (latticePoint 2 1 n) i

lemma quadratic_nonneg (z : ℍ) (n : Fin 2→ℤ) : 0≤quadratic z (latticePoint 2 1 n) := by
  rw [←norm_coordinates]
  positivity

lemma quadratic_eq_zero (z : ℍ) (n : Fin 2→ℤ) : quadratic z (latticePoint 2 1 n)=0 ↔ n=0 := by
  constructor
  · intro h
    by_contra hn
    have := lattice_gap z n hn
    rw [h] at this
    exact (not_le_of_gt (gap_pos z)) this
  · rintro rfl
    simp [quadratic,latticePoint]

lemma quadratic_sup_lower (z : ℍ) (n : Fin 2→ℤ) : gap z*‖n‖^2≤quadratic z (latticePoint 2 1 n) := by
  exact (mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
    (lattice_sup_le n)) (gap_pos z).le).trans (quadratic_lower z _)

/-- Sharp absolute convergence of the actual full binary form at real exponent r>1. -/
lemma summable_inv_quadratic (z : ℍ) {r : ℝ} (hr : 1<r) :
    Summable (fun n : Fin 2→ℤ=>(quadratic z (latticePoint 2 1 n))^(-r)) := by
  have hsum := (EisensteinSeries.summable_one_div_norm_rpow (by linarith : 2<2*r)).mul_left
    ((gap z)^(-r))
  refine hsum.of_nonneg_of_le (fun n=>Real.rpow_nonneg (quadratic_nonneg z n) _) (fun n=>?_)
  by_cases hn : n=0
  · subst n
    rw [(quadratic_eq_zero z 0).mpr rfl,Real.zero_rpow (by linarith : -r≠0)]
    exact mul_nonneg (Real.rpow_nonneg (gap_pos z).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hp : 0<gap z*‖n‖^2 := mul_pos (gap_pos z) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
    have h := Real.rpow_le_rpow_of_nonpos hp (quadratic_sup_lower z n) (by linarith : -r≤0)
    refine h.trans_eq ?_
    rw [Real.mul_rpow (gap_pos z).le (sq_nonneg _),←Real.rpow_natCast_mul (norm_nonneg n)]
    congr 2
    norm_num

variable (q : ℕ) [NeZero q]

/-- All bounded finite residue weights retain the sharp half-plane of absolute convergence. -/
lemma summable_weighted (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {r : ℝ} (hr : 1<r) :
    Summable (fun n : Fin 2→ℤ=>‖A (residues 2 q n)‖/(quadratic z (latticePoint 2 1 n))^r) := by
  have h := (summable_inv_quadratic z hr).mul_left ‖A‖
  refine h.of_nonneg_of_le (fun n=>div_nonneg (norm_nonneg _) (Real.rpow_nonneg (quadratic_nonneg z n) _)) (fun n=>?_)
  rw [div_eq_mul_inv,←Real.rpow_neg (quadratic_nonneg z n)]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm A _) (Real.rpow_nonneg (quadratic_nonneg z n) _)

lemma summable_normalized (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {r : ℝ} (hr : 1<r) :
    Summable (fun n : Fin 2→ℤ=>‖A (residues 2 q n)‖/((quadratic z (latticePoint 2 1 n))/(q:ℝ))^r) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  refine ((summable_weighted q A z hr).mul_right ((q:ℝ)^r)).congr (fun n=>?_)
  rw [Real.div_rpow (quadratic_nonneg z n) hq.le]
  rw [div_div_eq_mul_div]
  ring

end DirichletWeylBound.BinaryEpsteinSummability
