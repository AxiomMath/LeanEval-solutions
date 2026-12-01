module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.MixedJetNorm
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Flattening two blocks of iterated derivatives preserves the full multilinear operator norm. -/
theorem norm_nested (f : E → F) (n j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ n f) x‖ = ‖iteratedFDeriv ℝ (n+j) f x‖ := by
  induction n generalizing j with
  | zero =>
    change ‖iteratedFDeriv ℝ j ((continuousMultilinearCurryFin0 ℝ E F).symm ∘ f) x‖ = _
    rw [Nat.zero_add]
    exact LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ)
      (continuousMultilinearCurryFin0 ℝ E F).symm f x j
  | succ n ih =>
    change ‖iteratedFDeriv ℝ j
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm ∘
        fderiv ℝ (iteratedFDeriv ℝ n f)) x‖ = _
    let L : (E →L[ℝ] E [×n]→L[ℝ] F) ≃ₗᵢ[ℝ] (E [×(n+1)]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm
    have he := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) L
      (fderiv ℝ (iteratedFDeriv ℝ n f)) x j
    change ‖iteratedFDeriv ℝ j (L ∘ fderiv ℝ (iteratedFDeriv ℝ n f)) x‖ = _
    rw [he, norm_iteratedFDeriv_fderiv, ih]
    rw [show n + (j+1) = n+1+j by omega]

end DirichletWeylBound.MixedJetNorm
