module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre.S2Equiv

set_option maxSynthPendingDepth 3

/-!
# Serre's conditions: primitives used by the Bertini normality / `(S₂)` theorems

* `IsR1 Y`: `Y` is regular in codimension `≤ 1`.
* `isNormal_iff_isR1_and_isS2` (Serre's criterion, Stacks 031S / EGA IV 5.8.6): for a locally
  Noetherian scheme, normal iff `(R₁) + (S₂)`.  (proved below; not available in Mathlib/StacksDraft.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
universe u

namespace KLOS.Bertini

/-- Regular in codimension `≤ 1`: every local ring of dimension `≤ 1` is regular. -/
def IsR1 (Y : Scheme.{u}) : Prop :=
  ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) ≤ 1 → IsRegularLocalRing (Y.presheaf.stalk y)

/-- **Serre's criterion for normality.** -/
theorem isNormal_iff_isR1_and_isS2 (Y : Scheme.{u}) [IsLocallyNoetherian Y] :
    IsNormal Y ↔ IsR1 Y ∧ IsS2 Y := by
  rw [isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one, and_comm]
  have h2 : IsS2 Y ↔ HasPropertySk Y 2 := by
    rw [hasPropertySk_iff]
    exact forall_congr' fun y => SerreAux.s2_aux _ _
  have h1 : IsR1 Y ↔ IsRegularInCodimension Y 1 := by
    simp [IsR1, IsRegularInCodimension]
  rw [h1, h2]

end KLOS.Bertini

end
