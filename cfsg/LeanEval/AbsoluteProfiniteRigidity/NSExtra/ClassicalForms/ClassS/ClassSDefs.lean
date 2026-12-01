module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.AschLinSDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.QuasiPoly
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Class `𝒮`, Route 1: definitions (see `BLUEPRINT-ClassS.md`)

The statement **S1** (`ClassSAssembly.quasisimpleAbsIrr_glClasses_le`): the quasisimple absolutely
irreducible subgroups of `SL_n(K)` fall into at most `C · qpoly c n |K|` `GL_n(K)`-classes.

This file contains the shared vocabulary:

* `QS K n`: the set of such subgroups (`sY K n ⊆ QS K n`, `sY_subset_QS`);
* `AbsIrrHom Γ n k`, `HomConj`, `repClassCount Γ n k`: the number of `GL_n(k)`-conjugacy classes
  of absolutely irreducible homomorphisms `Γ → GL_n(k)`;
* `IsQuasisimpleGrp`, `HasType Γ S`: `Γ / Z(Γ) ≅ i.Group` for some `i` in a family `S` of the
  classification index (`TauCeti.CFSGIndex`);
* the four families `famAlt`, `famFin` (sporadic and Tits), `famCross p`, `famDef p`
  (Lie type in cross / defining characteristic `p`);
* `FamilyBound S`: the per-family node statement (isomorphism types of members of `S` with total
  representation-class count `≤ C · qpoly c n |K|`).
-/

@[expose] public section

namespace RandomGeneration.ClassS

open Matrix RandomGeneration RandomGeneration.AschLinS

/-- The quasisimple, absolutely irreducible subgroups of `SL_n(K)`. -/
def QS (K : Type*) [Field K] (n : ℕ) : Set (Subgroup (SpecialLinearGroup (Fin n) K)) :=
  {T | IsQuasisimpleSL T ∧ AbsIrrSL T}

theorem sY_subset_QS (K : Type*) [Field K] (n : ℕ) : sY K n ⊆ QS K n :=
  fun _ hT => ⟨hT.1, hT.2.1⟩

/-- `Γ` is quasisimple: perfect, with `Γ / Z(Γ)` simple. -/
def IsQuasisimpleGrp (Γ : Type*) [Group Γ] : Prop :=
  commutator Γ = ⊤ ∧ IsSimpleGroup (Γ ⧸ Subgroup.center Γ)

section Reps

variable (Γ : Type*) [Group Γ] (n : ℕ) (k : Type*) [Field k]

/-- Absolutely irreducible homomorphisms `Γ → GL_n(k)` (Burnside form: the matrices of the image
span `M_n(k)`). -/
def AbsIrrHom : Set (Γ →* GL (Fin n) k) :=
  {ρ | Submodule.span k (Set.range fun g => ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) = ⊤}

variable {Γ n k} in
/-- Two homomorphisms are `GL_n(k)`-conjugate. -/
def HomConj (ρ ρ' : Γ →* GL (Fin n) k) : Prop :=
  ∃ g : GL (Fin n) k, ∀ x, g * ρ x * g⁻¹ = ρ' x

/-- Conjugacy of absolutely irreducible homomorphisms is an equivalence relation. -/
def homConjSetoid : Setoid (AbsIrrHom Γ n k) where
  r a b := HomConj a.1 b.1
  iseqv :=
    ⟨fun a => ⟨1, fun x => by simp⟩,
     fun {a b} ⟨g, hg⟩ => ⟨g⁻¹, fun x => by rw [← hg x]; group⟩,
     fun {a b c} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, fun x => by rw [← hh x, ← hg x]; group⟩⟩

/-- The number of `GL_n(k)`-conjugacy classes of absolutely irreducible homomorphisms
`Γ → GL_n(k)` (`0` if there are infinitely many; node N3 shows finiteness for finite `Γ`). -/
noncomputable def repClassCount : ℕ := Nat.card (Quotient (homConjSetoid Γ n k))

end Reps

/-- The classification family `S` contains the type of `Γ / Z(Γ)`. -/
def HasType (Γ : Type*) [Group Γ] (S : TauCeti.CFSGIndex → Prop) : Prop :=
  ∃ i, S i ∧ Nonempty ((Γ ⧸ Subgroup.center Γ) ≃* i.Group)

/-- Alternating groups `A_m`, `m ≥ 5`. -/
def famAlt : TauCeti.CFSGIndex → Prop
  | .alternating _ _ => True
  | _ => False

/-- Sporadic groups and the Tits group (finitely many). -/
def famFin : TauCeti.CFSGIndex → Prop
  | .sporadic _ => True
  | .lie d => d.1 = TauCeti.LieTypeIndex.tits
  | _ => False

/-- Lie type, cross characteristic: `p ∤ r` where `r` is the field order. -/
def famCross (p : ℕ) : TauCeti.CFSGIndex → Prop
  | .lie d => d.1 ≠ TauCeti.LieTypeIndex.tits ∧ ¬ p ∣ d.1.fieldOrder
  | _ => False

/-- Lie type, defining characteristic `p`: `p ∣ r`. -/
def famDef (p : ℕ) : TauCeti.CFSGIndex → Prop
  | .lie d => d.1 ≠ TauCeti.LieTypeIndex.tits ∧ p ∣ d.1.fieldOrder
  | _ => False

/-- **Family node statement.**  For `S` a family of the classification list: there are
`C, c ≥ 0` such that for every finite field `K` and `n ≥ 3` one finds finitely many isomorphism
types `R` (as subgroups of `SL_n(K)`) covering all quasisimple absolutely irreducible
`T ≤ SL_n(K)` of type in `S p` (`p = char K`), whose total number of `GL_n(\bar K)`-classes of
absolutely irreducible `n`-dimensional representations is at most `C · qpoly c n |K|`. -/
def FamilyBound (S : ℕ → TauCeti.CFSGIndex → Prop) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ (K : Type) [Field K] [Fintype K] (n : ℕ), 3 ≤ n →
    ∃ R : Finset (Subgroup (SpecialLinearGroup (Fin n) K)),
      (∀ T ∈ QS K n, HasType T (S (ringChar K)) → ∃ T₁ ∈ R, Nonempty (T ≃* T₁)) ∧
      ∑ T₁ ∈ R, (repClassCount T₁ n (AlgebraicClosure K) : ℝ) ≤
        C * qpoly c n (Fintype.card K)

/-- The index weight used for bounding Schur multipliers: the rank for Lie type, `0` otherwise. -/
def idxRank : TauCeti.CFSGIndex → ℕ
  | .lie d => d.rank
  | _ => 0

end RandomGeneration.ClassS
