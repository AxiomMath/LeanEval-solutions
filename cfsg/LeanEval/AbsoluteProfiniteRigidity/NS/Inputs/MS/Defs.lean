module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Interface
public import Mathlib.Data.Nat.Log

/-!
# Mann–Shalev growth: definitions (sub-project `MS`, see `BLUEPRINT-MS.md`)

* `Fam S t` — the maximal subgroups `M` of index `t` with `M ⊔ S = ⊤`;
* `SocleCountBound C S` — the target `card (Fam S t) ≤ t ^ C` for all almost simple `A` whose
  socle is isomorphic to `S`;
* `ClassBoundT C S` / `ClassBoundLog C₀ S` — the same with *conjugacy classes* of such `M`:
  they are covered by `≤ t ^ C` (resp. `≤ (log₂ |S| + 1) ^ C₀`) conjugacy classes.
-/

@[expose] public section

namespace NikolovSegal.MS

open NikolovSegal.RelComm

universe u

/-- Maximal subgroups of index `t` supplementing `S`. -/
def Fam {A : Type u} [Group A] (S : Subgroup A) (t : ℕ) : Set (Subgroup A) :=
  {M | IsCoatom M ∧ M ⊔ S = ⊤ ∧ M.index = t}

/-- `R` contains a conjugate of every member of `F`. -/
def HasClassReps {A : Type u} [Group A] (F R : Set (Subgroup A)) : Prop :=
  ∀ M ∈ F, ∃ r ∈ R, ∃ g : A, r.map (MulAut.conj g).toMonoidHom = M

/-- The count `≤ t ^ C`, for every almost simple group with socle `≅ S`. -/
def SocleCountBound (C : ℕ) (S : Type u) [Group S] : Prop :=
  ∀ (A : Type u) [Group A] [Finite A] (S' : Subgroup A), IsASSocle S' → Nonempty (S' ≃* S) →
    ∀ t : ℕ, Nat.card (Fam S' t) ≤ t ^ C

/-- At most `t ^ C` conjugacy classes of maximal supplements of index `t`. -/
def ClassBoundT (C : ℕ) (S : Type u) [Group S] : Prop :=
  ∀ (A : Type u) [Group A] [Finite A] (S' : Subgroup A), IsASSocle S' → Nonempty (S' ≃* S) →
    ∀ t : ℕ, ∃ R : Set (Subgroup A), Nat.card R ≤ t ^ C ∧ HasClassReps (Fam S' t) R

/-- At most `(log₂ |S| + 1) ^ C₀` conjugacy classes of maximal supplements (all indices). -/
def ClassBoundLog (C₀ : ℕ) (S : Type u) [Group S] : Prop :=
  ∀ (A : Type u) [Group A] [Finite A] (S' : Subgroup A), IsASSocle S' → Nonempty (S' ≃* S) →
    ∃ R : Set (Subgroup A), Nat.card R ≤ (Nat.log 2 (Nat.card S) + 1) ^ C₀ ∧
      HasClassReps {M | IsCoatom M ∧ M ⊔ S' = ⊤} R

end NikolovSegal.MS
