module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.ClassNumber

/-!
# Class numbers: extensions

* `card_conjClasses_le_card_mul_quotient`: `k(G) ≤ |N| · k(G/N)`.
* `card_conjClasses_le_center_mul`: `k(G) ≤ |Z(G)| · k(G/Z(G))`.
* `card_conjClasses_congr`: invariance under isomorphism.

The first is proved by counting commuting pairs: `k(G) |G| = #{(x, y) : xy = yx}`, and the map of
commuting pairs `G² ⊇ C(G) → C(G/N)` has fibres of size at most `|N|²`.

## Blueprint

Auxiliary to the class-number nodes `LCN` (`lieClassNumberBound_of_poly`) and `KP`
(`lieClassNumberPoly`) of `BLUEPRINT.md`: the central-factor inequality `k(S) ≤ |Z| k(S/Z)`
is what transfers a class-number bound from `S/Z` to a quasisimple `S` (with `|Z| ≤ 128 (r+1)` from
`CenterBound.lean`; see `BLUEPRINT-LSClassNumber.md`).  Companion of `ClassNumber.lean`
(Gallagher's inequality and the `GL_n` bound).

## References

* P. X. Gallagher, Math. Z. 118 (1970) (for the companion inequality `k(H) ≤ |G : H| k(G)`).
* N. Nikolov, D. Segal, arXiv 1102.3037 (Invent. Math. 190 (2012)), §4.1.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

/-- `k(G) ≤ |N| · k(G/N)`. -/
theorem card_conjClasses_le_card_mul_quotient {G : Type u} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] : Nat.card (ConjClasses G) ≤ Nat.card N * Nat.card (ConjClasses (G ⧸ N)) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  let f : {p : G × G // Commute p.1 p.2} → {p : (G ⧸ N) × (G ⧸ N) // Commute p.1 p.2} :=
    fun p => ⟨((p.1.1 : G ⧸ N), (p.1.2 : G ⧸ N)), by
      have := p.2.eq
      show Commute _ _
      exact Commute.map p.2 (QuotientGroup.mk' N)⟩
  have hfib : ∀ b, Fintype.card {a // f a = b} ≤ Nat.card N * Nat.card N := by
    intro b
    rcases isEmpty_or_nonempty {a // f a = b} with h | ⟨⟨a0, ha0⟩⟩
    · simp
    · have key : ∀ a : {a // f a = b}, ∀ i : Fin 2,
          ((if i = 0 then a0.1.1⁻¹ * a.1.1.1 else a0.1.2⁻¹ * a.1.1.2 : G)) ∈ N := by
        intro a i
        have h1 := congrArg (fun q => q.1.1) (ha0.trans a.2.symm)
        have h2 := congrArg (fun q => q.1.2) (ha0.trans a.2.symm)
        simp only [f] at h1 h2
        split_ifs
        · exact QuotientGroup.eq.mp h1
        · exact QuotientGroup.eq.mp h2
      let g : {a // f a = b} → N × N := fun a =>
        (⟨_, key a 0⟩, ⟨_, key a 1⟩)
      have hg : Function.Injective g := by
        intro a a' h
        simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at h
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at h
        obtain ⟨h1, h2⟩ := h
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact mul_left_cancel h1
        · exact mul_left_cancel h2
      have := Fintype.card_le_of_injective g hg
      simpa [Fintype.card_prod, Nat.card_eq_fintype_card] using this
  have hmain := Finset.card_le_mul_card_image_of_maps_to
    (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (Nat.card N * Nat.card N) (by
      intro b _
      have := hfib b
      rw [Fintype.card_subtype] at this
      exact this)
  have hG : Nat.card {p : G × G // Commute p.1 p.2} =
      Nat.card (ConjClasses G) * Nat.card G := by
    exact card_comm_eq_card_conjClasses_mul_card G
  have hQ : Nat.card {p : (G ⧸ N) × (G ⧸ N) // Commute p.1 p.2} =
      Nat.card (ConjClasses (G ⧸ N)) * Nat.card (G ⧸ N) := by
    exact card_comm_eq_card_conjClasses_mul_card (G ⧸ N)
  rw [Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hmain
  have hcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
    rw [mul_comm]; exact (Subgroup.card_eq_card_quotient_mul_card_subgroup N)
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hQpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  have hNpos : 0 < Nat.card N := Nat.card_pos
  rw [hG, hQ] at hmain
  rw [hcard] at hmain
  have : Nat.card (ConjClasses G) * (Nat.card N * Nat.card (G ⧸ N)) ≤
      (Nat.card N * Nat.card (ConjClasses (G ⧸ N))) * (Nat.card N * Nat.card (G ⧸ N)) := by
    calc _ ≤ _ := hmain
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this (by positivity)

/-- Central extensions: `k(S) ≤ |Z(S)| · k(S/Z(S))`. -/
theorem card_conjClasses_le_center_mul {G : Type u} [Group G] [Finite G] :
    Nat.card (ConjClasses G) ≤ Nat.card (Subgroup.center G) *
      Nat.card (ConjClasses (G ⧸ Subgroup.center G)) :=
  card_conjClasses_le_card_mul_quotient (Subgroup.center G)

/-- Transport along an isomorphism. -/
theorem card_conjClasses_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) :=
  Nat.card_congr
    { toFun := ConjClasses.map e.toMonoidHom
      invFun := ConjClasses.map e.symm.toMonoidHom
      left_inv := by
        intro c
        obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
        show ConjClasses.mk (e.symm (e a)) = _
        simp
      right_inv := by
        intro c
        obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
        show ConjClasses.mk (e (e.symm a)) = _
        simp }

end NikolovSegal.KeyThm.T1
