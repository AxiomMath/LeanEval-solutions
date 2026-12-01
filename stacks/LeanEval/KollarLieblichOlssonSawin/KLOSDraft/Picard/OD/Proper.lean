module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs

set_option maxSynthPendingDepth 3

/-!
# Effective principal divisors on a proper normal integral scheme vanish
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- On a proper normal integral scheme over a field, a rational function with `div g ≥ 0` has
`div g = 0` (it is a nonzero constant). -/
theorem ord_eq_zero_of_effective (hX : IsNormalScheme X) {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [IsProper f] {g : X.functionField} (hg0 : g ≠ 0)
    (h : ∀ y : CodimOne X, 0 ≤ X.ord g y.1) : ∀ y : CodimOne X, X.ord g y.1 = 0 := by
  have hc := isConstantField_constantField X hX f
  obtain ⟨c, hc'⟩ := (hc g).1 (Or.inl h)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hg0 (by rw [← hc']; simp)
  intro y
  rw [← hc']
  exact ord_algebraMap_eq_zero (constantField f) hc hc0 y.1

/-- Consequence: if `a • p₁ ~ b • p₂`-type relations force an effective divisor to be principal,
then it is zero: `E ≥ 0` and `E` principal imply `E = 0`. -/
theorem eq_zero_of_isPrincipal_of_nonneg (hX : IsNormalScheme X) {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [IsProper f] {E : Div X} (hE : 0 ≤ E) (hp : IsPrincipal X E) :
    E = 0 := by
  obtain ⟨g, hg0, hg⟩ := hp
  funext y
  have := ord_eq_zero_of_effective hX f hg0 (fun y => (hg y).symm ▸ hE y) y
  rw [← hg y]; exact this

end KLOS.ODB

end
