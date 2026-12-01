module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeVmap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish

set_option maxSynthPendingDepth 3

/-!
# Translating `V ⊆ L κ E` into the linear system `V' ⊆ Γ(X, M)`

`V' = eLin '' V`.  Mobility and `ImageDimGE 2` of `V'` follow from `RatioTrdeg V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- `V'` is a mobile linear system. -/
theorem isMobile_map (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : SheafModel S E) (V : Submodule k (L k E)), IsMobileSub V →
    Bertini.IsMobile (Vmap Mo V) := by
  letI := functionFieldAlgebra f
  intro S Mo V hV
  intro y
  obtain ⟨s, hs, hne, hy⟩ := hV y
  refine ⟨Mo.eLin s, Submodule.mem_map_of_mem hs, ?_⟩
  have h := Mo.support_eq s (fun h => hne (by simpa using congrArg Subtype.val h))
  intro hmem
  apply hy
  rw [← h]
  exact hmem

end KLOS.HP647.Leaf

end
