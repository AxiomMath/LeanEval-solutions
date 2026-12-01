module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog

/-!
# T1: the statement of the Lie-type large-field case (NS12 §§4.1.4–4.1.6)

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Lie`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), §§4.1.4–4.1.6; Liebeck–Shalev, Invent. Math. 159 (2005); Landazuri–Seitz, J. Algebra 32 (1974).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

/-- NS12 §§4.1.4–4.1.6 (Lie type, large field) in the form needed by `Main.lean`. -/
@[expose] def LieLargeFieldCase : Prop :=
  ∃ K N D : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ d : TauCeti.ValidLieTypeIndex, K < d.fieldOrder →
    ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S → (S ⧸ Subgroup.center S ≃* d.Group) →
      N < Nat.card S → ∃ m : ℕ, 3 ≤ m ∧ IsQuasirandom S m ∧
        Robust (⊤ : Subgroup (MulAut S)) D ε (twistLam m)

end NikolovSegal.KeyThm.T1
