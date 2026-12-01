module
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedGradientGraph
public import Mathlib.Analysis.Normed.Operator.Extend

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.CoreGraphExtension
open ClosedGradientGraph
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
variable (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (U : D →ₗ[ℂ] D)

/-- Extension of an actual bounded core action in the closed gradient graph norm. -/
@[expose] def extension : graph D A →L[ℂ] graph D A :=
  ((core D A).comp U).extendOfNorm (core D A)

lemma extension_core (C : ℝ) (hb : ∀ u, ‖core D A (U u)‖ ≤ C * ‖core D A u‖)
    (u : D) : extension D A U (core D A u) = core D A (U u) :=
  LinearMap.extendOfNorm_eq (core_denseRange D A) ⟨C,hb⟩ u

lemma norm_extension_le (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ u, ‖core D A (U u)‖ ≤ C * ‖core D A u‖) :
    ‖extension D A U‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (core_denseRange D A) hC hb

lemma value_extension (T : H →L[ℂ] H) (hv : ∀ u : D, (U u).val = T u.val)
    (C : ℝ) (hb : ∀ u, ‖core D A (U u)‖ ≤ C * ‖core D A u‖)
    (u : graph D A) : value D A (extension D A U u) = T (value D A u) := by
  have he : (fun x : graph D A => value D A (extension D A U x)) =
      (fun x : graph D A => T (value D A x)) := by
    apply (core_denseRange D A).equalizer (by fun_prop) (by fun_prop)
    funext x
    change value D A (extension D A U (core D A x)) = T (value D A (core D A x))
    rw [extension_core D A U C hb]
    exact hv x
  exact congrFun he u

omit [CompleteSpace H] [CompleteSpace K] in
/-- Separate value and gradient bounds give a genuine bound for the original graph norm. -/
lemma core_bound (T : H →L[ℂ] H) (hv : ∀ u : D, (U u).val = T u.val)
    (C : ℝ) (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) (hA : ∀ u, ‖A (U u)‖ ≤ C * ‖A u‖)
    (u : D) : ‖core D A (U u)‖ ≤ C * ‖core D A u‖ := by
  have hval : ‖(U u).val‖ ≤ C * ‖u.val‖ := by
    rw [hv]
    exact (T.le_opNorm u.val).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hsval := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) |>.mpr hval
  have hsgrad := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) |>.mpr (hA u)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [norm_sq, mul_pow, norm_sq]
  simp only [value_core, gradient_core] at *
  nlinarith

end DirichletWeylBound.CoreGraphExtension
