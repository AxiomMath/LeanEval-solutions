module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphBase0

set_option maxSynthPendingDepth 3

/-!
# Nonemptiness of the base-free open (import-light copy)

`KLOS.Ji.Ext.baseFreeOpen_nonempty_of_finite` lives in `KernelExt`, which cannot be imported by
`KernelFamilyGC2Model` (cycle); this is the same statement.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- The base-free open set is nonempty when the base locus is finite and `dim X ≥ 3`. -/
theorem baseFreeOpen_nonempty_of_finite' (hX : NPVar X k f) [IsIntegral X]
    [IsLocallyNoetherian X] (hdim : 3 ≤ topologicalKrullDim X) (hfin : (baseLocus σ).Finite) :
    (baseFreeOpen σ : Set X).Nonempty := by
  have hc := isCodimTwo_of_finite hX hdim (isClosed_baseLocus σ) hfin
  refine ⟨genericPoint X, fun h => ?_⟩
  have h0 : coheight (genericPoint X) = 0 := by
    refine coheight_eq_zero.mpr fun y hy => ?_
    exact Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
  have := hc.2 _ h
  rw [h0] at this
  simp at this

end KLOS.Ji

end
