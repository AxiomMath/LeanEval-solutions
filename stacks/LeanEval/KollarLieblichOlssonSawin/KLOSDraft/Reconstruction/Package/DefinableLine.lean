module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.DefinableLines

set_option maxSynthPendingDepth 3

/-!
# Definable subspaces via the base locus (KLOS 3.3.10)

A subspace `l ⊆ L(E)` is definable iff every section vanishing on the base locus `Bs(l)` of `l`
already lies in `l` (i.e. `K_{Bs l} ⊆ l`; the reverse inclusion is automatic).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable (κ : Type u) [Field κ] [Algebra κ X.functionField]

/-- The base locus of a subspace `l ⊆ L(E)`: the common zeros of its nonzero members. -/
def baseLocus {E : Div X} (l : Submodule κ (L κ E)) : Set X :=
  {x | ∀ f ∈ l, f ≠ 0 → x ∈ (divisorOf (f : X.functionField) + E).supp}

/-- KLOS 3.3.10: `l` is definable iff `K_{Bs l} ⊆ l`. -/
theorem isDefinable_iff_baseLocus {E : Div X} (l : Submodule κ (L κ E)) :
    IsDefinable κ E l ↔ ∀ h : L κ E,
      (h = 0 ∨ baseLocus κ l ⊆ (divisorOf (h : X.functionField) + E).supp) → h ∈ l := by
  constructor
  · rintro ⟨Z, hZ⟩ h hh
    have hZB : Z ⊆ baseLocus κ l := fun x hx f hf hf0 => by
      have : f ∈ (l : Set (L κ E)) := hf
      rw [hZ] at this
      exact this.resolve_left hf0 hx
    have : h ∈ (l : Set (L κ E)) := by
      rw [hZ]
      rcases hh with rfl | hh
      · exact Or.inl rfl
      · by_cases h0 : h = 0
        · exact Or.inl h0
        · exact Or.inr (hZB.trans hh)
    exact this
  · intro H
    refine ⟨baseLocus κ l, ?_⟩
    ext h
    constructor
    · intro hh
      by_cases h0 : h = 0
      · exact Or.inl h0
      · exact Or.inr fun x hx => hx h hh h0
    · intro hh
      exact H h hh

end KLOS

end
