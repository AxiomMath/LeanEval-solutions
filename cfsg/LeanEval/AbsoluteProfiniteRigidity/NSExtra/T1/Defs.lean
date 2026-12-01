module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface

/-!
# NS12 Theorem T1 (robust twisted commutators): definitions

Overlay on Nikolov–Segal development (vendored in `Submission/NS/`): this folder proves
`NikolovSegal.KeyThm.TwistedQuasisimple` (`Submission/NS/Inputs/KeyThm/Interface.lean`), the
sorried input `twistedQuasisimple_of_classification` of `Submission/NS/Inputs/Deep.lean`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients
of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037; text at
`~/papers/NS12_arXiv1102.3037.txt`, §4.1 = lines 1343–1950).  Plan: `BLUEPRINT.md`, node T1.

* `twistProd α β p = ∏ᵢ T_{αᵢ,βᵢ}(pᵢ)` (ordered product, `prodFin`);
* `RobustAt α β ε lam` is the paper's `P(α, β; D, ε)` with constant `λ = lam`;
* `Robust Γ D ε lam` is `P(Γ; D, ε)`: `RobustAt` for all `α, β ∈ Γ^D`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `T1-def`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Def. of `P(Γ; D, ε)`.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

/-- `T_{α,β}(p) = ∏ᵢ T_{αᵢ,βᵢ}(pᵢ)`, the product (in order) of `D` twisted commutators. -/
def twistProd {D : ℕ} (α β : Fin D → MulAut S) (p : Fin D → S × S) : S :=
  prodFin fun i => twistComm (α i) (β i) (p i).1 (p i).2

/-- `P(α, β; D, ε)` (NS12 §4.1.1) with constant `lam`: every `X ⊆ (S × S)^D` of density at
least `1 - ε` has `|T_{α,β}(X)| ≥ lam · |S|`. -/
def RobustAt {D : ℕ} (α β : Fin D → MulAut S) (ε lam : ℝ) : Prop :=
  ∀ X : Set (Fin D → S × S), (1 - ε) * (Nat.card (Fin D → S × S) : ℝ) ≤ Nat.card X →
    lam * Nat.card S ≤ Nat.card (twistProd α β '' X)

/-- `P(Γ; D, ε)` (NS12 §4.1.1) with constant `lam`: `RobustAt α β ε lam` for all
`α, β ∈ Γ^D`. -/
def Robust (Γ : Subgroup (MulAut S)) (D : ℕ) (ε lam : ℝ) : Prop :=
  ∀ α β : Fin D → MulAut S, (∀ i, α i ∈ Γ) → (∀ i, β i ∈ Γ) → RobustAt α β ε lam

/-- `TwistedQuasisimple` is `Robust ⊤` uniformly over finite quasisimple groups. -/
theorem twistedQuasisimple_of_robust
    (h : ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℕ, ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      ∃ m : ℕ, 2 ≤ m ∧ IsQuasirandom S m ∧ Robust (⊤ : Subgroup (MulAut S)) D ε (twistLam m)) :
    TwistedQuasisimple.{u} := by
  obtain ⟨ε, hε, D, h⟩ := h
  refine ⟨ε, hε, D, fun S _ _ hS => ?_⟩
  obtain ⟨m, hm, hq, hr⟩ := h S hS
  exact ⟨m, hm, hq, fun α β X hX => hr α β (fun _ => Subgroup.mem_top _)
    (fun _ => Subgroup.mem_top _) X hX⟩

end NikolovSegal.KeyThm.T1
