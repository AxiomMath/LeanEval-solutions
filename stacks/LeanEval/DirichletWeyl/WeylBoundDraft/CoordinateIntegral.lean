module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoordinateIntegral
open MeasureTheory ProductMellin

/-- Insert the distinguished real coordinate into the Euclidean space. -/
def insert {n : ℕ} (j : Fin (n+1)) (x : ℝ) (y : Fin n → ℝ) : Space (n+1) :=
  WithLp.toLp 2 (j.insertNth x y)

/-- The coordinate split, with its actual measurable inverse. -/
def coordinateEquiv {n : ℕ} (j : Fin (n+1)) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ Space (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ))

theorem coordinateEquiv_apply {n : ℕ} (j : Fin (n+1)) (p : ℝ × (Fin n → ℝ)) :
    coordinateEquiv j p = insert j p.1 p.2 := rfl

/-- Coordinate insertion is linear; its volume Jacobian is proved separately below. -/
def coordinateLinearEquiv {n : ℕ} (j : Fin (n+1)) :
    (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] Space (n+1) where
  toEquiv := (coordinateEquiv j).toEquiv
  map_add' := by
    intro x y
    apply PiLp.ext
    rw [j.forall_iff_succAbove]
    constructor
    · simp [coordinateEquiv_apply,insert]
    · intro i
      simp [coordinateEquiv_apply,insert]
  map_smul' := by
    intro c x
    apply PiLp.ext
    rw [j.forall_iff_succAbove]
    constructor
    · simp [coordinateEquiv_apply,insert]
    · intro i
      simp [coordinateEquiv_apply,insert]

/-- Lebesgue measure is preserved exactly, with no scalar Jacobian factor. -/
theorem measurePreserving_coordinateEquiv {n : ℕ} (j : Fin (n+1)) :
    MeasurePreserving (coordinateEquiv j) :=
  (PiLp.volume_preserving_toLp (Fin (n+1))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm _)

/-- Genuine Euclidean integrability transfers to the coordinate product measure. -/
theorem integrable_insert {n : ℕ} {F : Space (n+1) → ℂ} (hF : Integrable F)
    (j : Fin (n+1)) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => F (insert j p.1 p.2)) := by
  exact (measurePreserving_coordinateEquiv j).integrable_comp_of_integrable hF

/-- Exact coordinate Fubini decomposition, derived from volume preservation. -/
theorem integral_eq_insert {n : ℕ} {F : Space (n+1) → ℂ} (hF : Integrable F)
    (j : Fin (n+1)) :
    (∫ t, F t) = ∫ y : Fin n → ℝ, ∫ x : ℝ, F (insert j x y) := by
  rw [← (measurePreserving_coordinateEquiv j).integral_comp' F]
  exact integral_prod_symm _ (integrable_insert hF j)

end DirichletWeylBound.CoordinateIntegral
