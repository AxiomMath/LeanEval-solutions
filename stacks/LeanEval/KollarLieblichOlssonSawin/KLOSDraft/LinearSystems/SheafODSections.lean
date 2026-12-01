module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocal

set_option maxSynthPendingDepth 3

/-!
# Global sections of `𝒪(E)` are `L κ E`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  (κ : Type u) [Field κ] [Algebra κ X.functionField] (E : Div X)

theorem mem_L_iff (hc : IsConstantField X κ) (f : X.functionField) :
    f ∈ L κ E ↔ (f = 0 ∨ Div.IsEffective (divisorOf f + E)) := by
  have h : IsNormal X ∧ IsConstantField X κ := ⟨inferInstance, hc⟩
  unfold L
  rw [dif_pos h]
  rfl

theorem odCond_top_iff (hc : IsConstantField X κ) (f : X.functionField) :
    ODCond E ⊤ f ↔ f ∈ L κ E := by
  rw [mem_L_iff κ E hc]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr fun Z => h Z trivial
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨⟨genericPoint X, trivial⟩, fun Z _ => h Z⟩

/-- `L κ E ≃ Γ(𝒪(E), ⊤)`. -/
def odSectionsEquiv (hc : IsConstantField X κ) : L κ E ≃+ Γ(OD E, ⊤) where
  toFun f := (⟨f.1, (odCond_top_iff κ E hc f.1).2 f.2⟩ : odGroup E ⊤)
  invFun s := ⟨s.1, (odCond_top_iff κ E hc s.1).1 s.2⟩
  left_inv f := rfl
  right_inv s := rfl
  map_add' f g := rfl

end KLOS

end
