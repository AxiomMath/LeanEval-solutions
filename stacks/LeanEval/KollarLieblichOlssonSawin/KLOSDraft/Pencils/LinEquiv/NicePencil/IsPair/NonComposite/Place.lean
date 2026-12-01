module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# The place `F ∩ 𝒪_{X,y}` of a pencil field, in terms of `ord_y`

For `y` of codimension one, `z ∈ F ∖ {0}`: the valuation of `pVal F hy` satisfies
`v(z) < 1 ↔ 0 < ord_y z`, and `v(z) ≤ 1 ↔ 0 ≤ ord_y z`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {k : Type u} [Field k] [Algebra k X.functionField]

theorem pVal_valuation_le_one_iff (F : IntermediateField k X.functionField) {y : X}
    (hy : coheight y = 1) {z : F} (hz : z ≠ 0) :
    (FibresB.pVal F hy).valuation z ≤ 1 ↔ 0 ≤ X.ord (z : X.functionField) y := by
  rw [ValuationSubring.valuation_le_one_iff, FibresB.mem_pVal_iff,
    FibresB.mem_locRing_iff_zero_le_ord hy (by simpa using hz)]

theorem pVal_valuation_lt_one_iff (F : IntermediateField k X.functionField) {y : X}
    (hy : coheight y = 1) {z : F} (hz : z ≠ 0) :
    (FibresB.pVal F hy).valuation z < 1 ↔ 0 < X.ord (z : X.functionField) y := by
  have hz' : (z : X.functionField) ≠ 0 := by simpa using hz
  have h1 := pVal_valuation_le_one_iff F hy (inv_ne_zero hz)
  have h2 : (FibresB.pVal F hy).valuation z⁻¹ = ((FibresB.pVal F hy).valuation z)⁻¹ :=
    map_inv₀ _ _
  have h3 : X.ord ((z⁻¹ : F) : X.functionField) y = - X.ord (z : X.functionField) y := by
    rw [show (((z⁻¹ : F)) : X.functionField) = (z : X.functionField)⁻¹ from rfl]
    exact ord_inv hz' y
  have hv0 : (FibresB.pVal F hy).valuation z ≠ 0 := by
    simpa using hz
  rw [h2, h3] at h1
  rw [← not_le, ← inv_le_one₀ (zero_lt_iff.2 hv0), h1]
  omega

end KLOS.NicePencil.IsPairProof

end
