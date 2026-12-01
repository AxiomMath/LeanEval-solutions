module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGaussianPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierPhysicalLine
open AdmissibleShortFullLogGaussianPhysical

/-- The physical v-line has exactly the unit tangent in the second coordinate. -/
lemma point_affine (X v Y₁ Y₂ : ℝ) (a : Fin 3 → ℝ) :
    point X v a Y₁ Y₂=point X 0 a Y₁ Y₂+v • PiLp.single 2 (1:Fin 7) (1:ℝ) := by
  ext i
  fin_cases i <;> simp [point]

/-- Restricting any smooth full physical amplitude to its genuine v-line costs no norm factor. -/
lemma norm_line_deriv_le (F : Space → ℂ) (hF : ContDiff ℝ ∞ F)
    (X v Y₁ Y₂ : ℝ) (a : Fin 3 → ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun w => F (point X w a Y₁ Y₂)) v‖≤
      ‖iteratedFDeriv ℝ n F (point X v a Y₁ Y₂)‖ := by
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 (1:Fin 7) (1:ℝ))
  let G : Space → ℂ := fun p => F (point X 0 a Y₁ Y₂+p)
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have he : (fun w => F (point X w a Y₁ Y₂))=G ∘ L := by
    funext w
    simp only [Function.comp_apply,G,L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply]
    rw [point_affine]
  rw [he,iteratedDeriv,L.iteratedFDeriv_comp_right hG v (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hg : iteratedFDeriv ℝ n G (L v)=iteratedFDeriv ℝ n F (point X v a Y₁ Y₂) := by
    dsimp [G]
    rw [iteratedFDeriv_comp_add_left]
    congr 1
    exact (point_affine X v Y₁ Y₂ a).symm
  rw [hg]
  exact ((iteratedFDeriv ℝ n F (point X v a Y₁ Y₂)).le_opNorm _).trans_eq (by simp [L])

/-- Exact transfer from the full seven-coordinate Gaussian derivative to the original physical
packet's v-derivative, retaining every logarithmic scale and the original coefficients. -/
lemma norm_physical_deriv_le {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m n : ℕ)
    (σ : ℝ) {s T Δ b X : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T)
    (hb : |b|≤T) (hX : 0<X) (Y₁ Y₂ v : ℝ) (a : Fin 3 → ℝ) :
    ‖iteratedDeriv n (AdmissibleShortGaussianPhysical.physical χ j l m σ s T Δ b Y₁ Y₂ X a) v‖≤
      ‖iteratedFDeriv ℝ n (physical χ j l m σ s T Δ b) (point X v a Y₁ Y₂)‖ := by
  have he : AdmissibleShortGaussianPhysical.physical χ j l m σ s T Δ b Y₁ Y₂ X a=
      (fun w => physical χ j l m σ s T Δ b (point X w a Y₁ Y₂)) := by
    funext w
    exact (physical_point χ j l m σ s T Δ b Y₁ Y₂ w hX a).symm
  rw [he]
  exact norm_line_deriv_le _ (contDiff_physical χ j l m σ hs hΔ hDT hb) X v Y₁ Y₂ a n

end DirichletWeylBound.CarrierPhysicalLine
