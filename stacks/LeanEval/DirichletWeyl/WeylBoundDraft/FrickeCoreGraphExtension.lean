module
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedGradientGraph
public import Mathlib.Analysis.Normed.Operator.Extend

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FrickeCoreGraphExtension
open ClosedGradientGraph
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
variable (D E : Submodule ℂ H) (A : D →ₗ[ℂ] K) (B : E →ₗ[ℂ] K) (U : D →ₗ[ℂ] E)

/-- Actual bounded-core extension between two original closed gradient graphs. -/
def extension : graph D A →L[ℂ] graph E B :=
  ((core E B).comp U).extendOfNorm (core D A)

lemma extension_core (C : ℝ) (hb : ∀ u, ‖core E B (U u)‖ ≤ C * ‖core D A u‖)
    (u : D) : extension D E A B U (core D A u) = core E B (U u) :=
  LinearMap.extendOfNorm_eq (core_denseRange D A) ⟨C,hb⟩ u

lemma norm_extension_le (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ u, ‖core E B (U u)‖ ≤ C * ‖core D A u‖) :
    ‖extension D E A B U‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (core_denseRange D A) hC hb

lemma value_extension (T : H →L[ℂ] H) (hv : ∀ u : D, (U u).val = T u.val)
    (C : ℝ) (hb : ∀ u, ‖core E B (U u)‖ ≤ C * ‖core D A u‖)
    (u : graph D A) : value E B (extension D E A B U u) = T (value D A u) := by
  have he : (fun x : graph D A => value E B (extension D E A B U x)) =
      (fun x : graph D A => T (value D A x)) := by
    apply (core_denseRange D A).equalizer (by fun_prop) (by fun_prop)
    funext x
    change value E B (extension D E A B U (core D A x)) = T (value D A (core D A x))
    rw [extension_core D E A B U C hb]
    exact hv x
  exact congrFun he u

omit [CompleteSpace H] [CompleteSpace K] in
/-- Separate original value and gradient bounds control the genuine source and target graph norms. -/
lemma core_bound (T : H →L[ℂ] H) (hv : ∀ u : D, (U u).val = T u.val)
    (C : ℝ) (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) (hA : ∀ u, ‖B (U u)‖ ≤ C * ‖A u‖)
    (u : D) : ‖core E B (U u)‖ ≤ C * ‖core D A u‖ := by
  have hval : ‖(U u).val‖ ≤ C * ‖u.val‖ := by
    rw [hv]
    exact (T.le_opNorm u.val).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hsval := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) |>.mpr hval
  have hsgrad := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) |>.mpr (hA u)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [norm_sq, mul_pow, norm_sq]
  simp only [value_core, gradient_core] at *
  nlinarith

end DirichletWeylBound.FrickeCoreGraphExtension
