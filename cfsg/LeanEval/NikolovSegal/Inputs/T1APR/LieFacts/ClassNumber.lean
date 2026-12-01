module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import LeanEval.NikolovSegal.Inputs.T1APR.LieFacts.ClassNumberGL

/-!
# Class numbers: generic bounds and `GL_n(q)`

* `card_conjClasses_subgroup_le` (Gallagher): `k(H) ≤ |G : H| · k(G)`.
* `card_conjClasses_quotient_le`: `k(G/N) ≤ k(G)`.
* `card_conjClasses_GL_le`: `k(GL_n(F_q)) ≤ (2q)^n` (rational canonical form: similarity classes of
  `n × n` matrices are isomorphism classes of `F[X]`-modules of dimension `n`; by the structure
  theorem these are determined by a multiset of monic polynomials of total degree `n`, and there are
  at most `2^(n-1) q^n` sequences of monic polynomials with total degree `n`).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

/-- **Gallagher.** `k(H) ≤ |G : H| · k(G)`: a `G`-class `C` meets `H` in at most `|G : H|`
`H`-classes, as each has size `|H|/|C_H(x)| ≥ |C| |H|/|G|`. -/
theorem card_conjClasses_subgroup_le {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card (ConjClasses H) ≤ H.index * Nat.card (ConjClasses G) := by
  have hinj : Function.Injective
      (fun p : { p : H × H // Commute p.1 p.2 } =>
        (⟨((p.1.1 : G), (p.1.2 : G)), (p.2.map H.subtype)⟩ :
          { p : G × G // Commute p.1 p.2 })) := by
    rintro ⟨⟨a, b⟩, _⟩ ⟨⟨c, d⟩, _⟩ h
    have h' := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    simp [Subtype.ext h1, Subtype.ext h2]
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [card_comm_eq_card_conjClasses_mul_card, card_comm_eq_card_conjClasses_mul_card] at h1
  have hH : 0 < Nat.card H := Nat.card_pos
  have h2 : Nat.card (ConjClasses H) * Nat.card H ≤
      (H.index * Nat.card (ConjClasses G)) * Nat.card H := by
    calc _ ≤ Nat.card (ConjClasses G) * Nat.card G := h1
      _ = Nat.card (ConjClasses G) * (H.index * Nat.card H) := by rw [H.index_mul_card]
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h2 hH

/-- `k(G/N) ≤ k(G)`. -/
theorem card_conjClasses_quotient_le {G : Type u} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] : Nat.card (ConjClasses (G ⧸ N)) ≤ Nat.card (ConjClasses G) :=
  Nat.card_le_card_of_surjective _
    (ConjClasses.map_surjective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N))

/-- **Class number of `GL_n(F_q)`**: at most `(2q)^n`. -/
theorem card_conjClasses_GL_le (F : Type u) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (ConjClasses (GL (Fin n) F)) ≤ (2 * Fintype.card F) ^ n :=
  ClassNumberGL.card_conjClasses_GL_le_two_mul F n

end NikolovSegal.KeyThm.T1
