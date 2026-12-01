module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Index

/-!
# Twisted commutators in finite simple groups: definitions (sub-lead `quasisimple`)

Notation of Nikolov–Segal, *On finitely generated profinite groups II* (Annals 2007, `NS2`,
arXiv math/0604400) and NS12 §4.1. Automorphisms act on the left: `x^γ` is `γ x`.

* `twComm γ x = [x, γ] = x⁻¹ x^γ`;
* `twistedComm α β x y = T_{α,β}(x, y) = x⁻¹ y⁻¹ x^α y^β`.
-/

public section

namespace NikolovSegal.Quasisimple

universe u

variable {S : Type u} [Group S]

/-- `[x, γ] = x⁻¹ x^γ`. -/
abbrev twComm (γ : MulAut S) (x : S) : S := x⁻¹ * γ x

/-- `T_{α,β}(x, y) = x⁻¹ y⁻¹ x^α y^β`. -/
abbrev twistedComm (α β : MulAut S) (x y : S) : S := x⁻¹ * y⁻¹ * α x * β y

variable (S) in
/-- NS2 Thm 1.9 (= NS12 Cor. `NS2Thm1.1`) for one group with `D` factors:
`S = T_{α₁,β₁}(S,S) ⋯ T_{α_D,β_D}(S,S)` for all automorphisms `αᵢ, βᵢ`. -/
@[expose] def TwistedCover (D : ℕ) : Prop :=
  ∀ α β : Fin D → MulAut S, ∀ g : S, ∃ x y : Fin D → S,
    g = prodFin fun i => twistedComm (α i) (β i) (x i) (y i)

variable (S) in
/-- `TwistedCover` restricted to automorphisms in a subgroup `Γ` of `MulAut S`. -/
@[expose] def TwistedCoverIn (Γ : Subgroup (MulAut S)) (D : ℕ) : Prop :=
  ∀ α β : Fin D → MulAut S, (∀ i, α i ∈ Γ) → (∀ i, β i ∈ Γ) → ∀ g : S, ∃ x y : Fin D → S,
    g = prodFin fun i => twistedComm (α i) (β i) (x i) (y i)

variable (S) in
/-- NS2 Thm 1.10 with `q = 1`, for one group with `M` factors: for all automorphisms `βᵢ` there are
inner automorphisms `āᵢ` with `S = [S, β₁ ā₁] ⋯ [S, β_M ā_M]`. -/
@[expose] def AutCover (M : ℕ) : Prop :=
  ∀ β : Fin M → MulAut S, ∃ a : Fin M → S, ∀ g : S, ∃ x : Fin M → S,
    g = prodFin fun i => twComm (β i * MulAut.conj (a i)) (x i)

variable (S) in
/-- Every element of `S` is a product of `δ` commutators. -/
@[expose] def CommWidthLE (δ : ℕ) : Prop :=
  ∀ g : S, ∃ a b : Fin δ → S, g = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹

/-- `S` is a finite non-abelian simple group. -/
abbrev IsNonabSimple (S : Type u) [Group S] : Prop :=
  Finite S ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S

/-- **Target (NS2 Thm 1.9 for simple groups).** -/
@[expose] def TwistedCoverBound : Prop :=
  ∃ D : ℕ, ∀ (S : Type u) [Group S], IsNonabSimple S → TwistedCover S D

/-- **Bounded commutator width of finite simple groups** (Wilson; Ore gives `δ = 1`). -/
@[expose] def CommWidthSimple : Prop :=
  ∃ δ : ℕ, ∀ (S : Type u) [Group S], IsNonabSimple S → CommWidthLE S δ

end NikolovSegal.Quasisimple
