module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Intersect2

set_option maxSynthPendingDepth 3

/-!
# Positivity of `(A·A)` for ample `A` on a proper surface
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRR

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

/-- `(A·A) > 0` for `A` ample on a proper `k`-scheme of dimension exactly `2` (Stacks 0BEV). -/
theorem intersect2_self_pos (hd : topologicalKrullDim X = 2) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A) :
    0 < KLOS.intersect2 f hd.le A A := by
  have h := degreeWithRespectTo_pos k f (𝟙 X) 2 hd A hA
  have e : KLOS.intersect2 f hd.le A A = degreeWithRespectTo k f (𝟙 X) 2 hd A hA := by
    rw [intersect2_eq_intersectionNumber, degreeWithRespectTo_eq_selfIntersectionNumber,
      selfIntersectionNumber_eq_intersectionNumber]
    exact intersectionNumber_family_congr f hd.le (by ext j; fin_cases j <;> rfl)
  rw [e]; exact h

end KLOS.HodgeRR
end
