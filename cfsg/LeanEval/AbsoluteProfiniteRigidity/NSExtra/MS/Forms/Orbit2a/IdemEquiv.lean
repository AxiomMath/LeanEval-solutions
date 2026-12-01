module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Types

/-!
# O2a: equivariant matchings of finite involutive sets

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (matching the primitive idempotents of two
adjoint-stable algebras with the same type invariant, compatibly with the adjoint involution `π`;
used in `exists_isom_of_formInv_eq`).  Pure combinatorics, no forms.

## Main results

* `exists_equiv_prod_bool_of_involutive`: a fixed-point-free involution on a finite set is
  `Q × Bool` with the swap on `Bool`;
* `exists_equivariant_of_fixedPointFree`: two finite sets of equal cardinality with fixed-point-free
  involutions are equivariantly in bijection;
* `exists_equivariant_equiv`: label-preserving equivariant bijection of finite sets with
  involutions whose label multisets agree and whose fixed points are detected by the labels.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

universe u v

/-- A fixed-point-free involution on a finite set is `Q × Bool` with the swap on `Bool`. -/
theorem exists_equiv_prod_bool_of_involutive {A : Type u} [Fintype A] (π : A → A)
    (hπ : ∀ a, π (π a) = a) (hfp : ∀ a, π a ≠ a) :
    ∃ (Q : Type u) (_ : Fintype Q) (e : A ≃ Q × Bool),
      ∀ a, e (π a) = ((e a).1, !(e a).2) := by
  classical
  let ee : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let lt : A → Prop := fun a => ee a < ee (π a)
  have hlt : ∀ a, ¬ lt a → lt (π a) := by
    intro a ha
    have hne : ee a ≠ ee (π a) := fun h => hfp a (ee.injective h).symm
    simp only [lt, hπ]
    exact lt_of_le_of_ne (not_lt.1 ha) hne.symm
  let Q := {a // lt a}
  let toFun : A → Q × Bool := fun a =>
    if h : lt a then (⟨a, h⟩, false) else (⟨π a, hlt a h⟩, true)
  let invFun : Q × Bool → A := fun q => if q.2 then π q.1.1 else q.1.1
  have hnl : ∀ a, lt a → ¬ lt (π a) := by
    intro a ha hb
    simp only [lt, hπ] at hb ha
    exact lt_asymm ha hb
  have left : ∀ a, invFun (toFun a) = a := by
    intro a
    by_cases h : lt a <;> simp [toFun, invFun, h, hπ]
  have right : ∀ q, toFun (invFun q) = q := by
    rintro ⟨⟨a, ha⟩, b⟩
    cases b
    · simp [toFun, invFun, ha]
    · have := hnl a ha
      simp [toFun, invFun, this, hπ, ha]
  have hE : ∀ a, toFun (π a) = ((toFun a).1, !(toFun a).2) := by
    intro a
    by_cases h : lt a
    · have := hnl a h
      simp [toFun, h, this, hπ]
    · have := hlt a h
      simp [toFun, h, this]
  exact ⟨Q, inferInstance, ⟨toFun, invFun, left, right⟩, hE⟩

/-- Matching of two finite sets with fixed-point-free involutions of the same cardinality. -/
theorem exists_equivariant_of_fixedPointFree {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (πA : A → A) (πB : B → B) (hA : ∀ a, πA (πA a) = a) (hB : ∀ b, πB (πB b) = b)
    (hfA : ∀ a, πA a ≠ a) (hfB : ∀ b, πB b ≠ b) (hc : Fintype.card A = Fintype.card B) :
    ∃ φ : A ≃ B, ∀ a, φ (πA a) = πB (φ a) := by
  obtain ⟨Q, _, e, he⟩ := exists_equiv_prod_bool_of_involutive πA hA hfA
  obtain ⟨Q', _, e', he'⟩ := exists_equiv_prod_bool_of_involutive πB hB hfB
  have hQ : Fintype.card Q = Fintype.card Q' := by
    have h1 := Fintype.card_congr e
    have h2 := Fintype.card_congr e'
    simp only [Fintype.card_prod, Fintype.card_bool] at h1 h2
    omega
  let q : Q ≃ Q' := Fintype.equivOfCardEq hQ
  refine ⟨e.trans ((Equiv.prodCongr q (Equiv.refl Bool)).trans e'.symm), fun a => ?_⟩
  apply e'.injective
  simp [he, he']

/-- Two finite sets with involutions, labelled by `f`, `g` (invariant under the involutions)
with the same multiset of labels, and where the fixed points are exactly those with label in `S`,
have a label-preserving equivariant bijection. -/
theorem exists_equivariant_equiv {α β X : Type*} [Fintype α] [Fintype β] (S : X → Prop)
    (πα : α → α) (πβ : β → β) (hα : ∀ a, πα (πα a) = a) (hβ : ∀ b, πβ (πβ b) = b)
    (f : α → X) (g : β → X) (hfπ : ∀ a, f (πα a) = f a) (hgπ : ∀ b, g (πβ b) = g b)
    (hfα : ∀ a, πα a = a ↔ S (f a)) (hgβ : ∀ b, πβ b = b ↔ S (g b))
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ φ : α ≃ β, (∀ a, g (φ a) = f a) ∧ ∀ a, φ (πα a) = πβ (φ a) := by
  classical
  have hc : ∀ x, Fintype.card {a // f a = x} = Fintype.card {b // g b = x} := by
    intro x
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_fiber_eq_count,
      card_fiber_eq_count, h]
  have key : ∀ x, ∃ e : {a // f a = x} ≃ {b // g b = x},
      ∀ a, e ⟨πα a.1, (hfπ _).trans a.2⟩ = ⟨πβ (e a).1, (hgπ _).trans (e a).2⟩ := by
    intro x
    by_cases hx : S x
    · refine ⟨Fintype.equivOfCardEq (hc x), fun a => ?_⟩
      have h1 : πα a.1 = a.1 := (hfα _).2 (by rw [a.2]; exact hx)
      have h2 : ∀ b : {b // g b = x}, πβ b.1 = b.1 := fun b => (hgβ _).2 (by rw [b.2]; exact hx)
      have h3 : (⟨πα a.1, (hfπ _).trans a.2⟩ : {a // f a = x}) = a := Subtype.ext h1
      rw [h3]
      exact Subtype.ext (h2 _).symm
    · obtain ⟨φ, hφ⟩ := exists_equivariant_of_fixedPointFree
        (fun a : {a // f a = x} => (⟨πα a.1, (hfπ _).trans a.2⟩ : {a // f a = x}))
        (fun b : {b // g b = x} => (⟨πβ b.1, (hgπ _).trans b.2⟩ : {b // g b = x}))
        (fun a => Subtype.ext (hα _)) (fun b => Subtype.ext (hβ _))
        (fun a ha => hx (by have := congrArg Subtype.val ha; rw [← a.2]; exact (hfα _).1 this))
        (fun b hb => hx (by have := congrArg Subtype.val hb; rw [← b.2]; exact (hgβ _).1 this)) (hc x)
      exact ⟨φ, hφ⟩
  choose e he using key
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv g)), fun a => ?_, fun a => ?_⟩
  · simp only [Equiv.trans_apply, Equiv.sigmaFiberEquiv_symm_apply_fst, Equiv.sigmaCongrRight_apply,
      Equiv.sigmaFiberEquiv_apply]
    exact (e (f a) ⟨a, rfl⟩).2
  · simp only [Equiv.trans_apply, Equiv.sigmaFiberEquiv_symm_apply_fst, Equiv.sigmaCongrRight_apply,
      Equiv.sigmaFiberEquiv_apply]
    have idx : ∀ x y (hxy : x = y) (c : α) (p : f c = x) (q : f c = y),
        (e x ⟨c, p⟩).1 = (e y ⟨c, q⟩).1 := by
      intro x y hxy c p q; subst hxy; rfl
    have H := congrArg Subtype.val (he (f a) ⟨a, rfl⟩)
    simp only at H
    show (e (f (πα a)) ⟨πα a, rfl⟩).1 = πβ (e (f a) ⟨a, rfl⟩).1
    rw [← H]
    exact idx _ _ (hfπ a) _ _ _

end NikolovSegal.MS.Forms
