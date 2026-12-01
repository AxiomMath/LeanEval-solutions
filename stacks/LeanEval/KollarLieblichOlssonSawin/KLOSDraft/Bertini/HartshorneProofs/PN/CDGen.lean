module

public import Mathlib.Order.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Cast.WithTop

set_option maxSynthPendingDepth 3

/-!
# Order-theoretic helpers for (CD)

Two general lemmas used to transport "connected in dimension" chain conditions along an
injective map of index sets, and to manipulate `WithBot ℕ∞` inequalities of the form `c + 1 ≤ a`.

## Main results
* `KLOS.Bertini.Hartshorne.PN.forall_rtg_iff` : reflexive-transitive-closure statements about the
  image of an injective map on a set `M` can be pulled back to `M`.
* `KLOS.Bertini.Hartshorne.PN.withBot_add_one_le_iff` : `((c + 1 : ℕ) : WithBot ℕ∞) ≤ a`
  rewritten as a statement about `c`.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.Hartshorne.PN

theorem forall_rtg_iff {α β : Type*} (f : α → β) (M : Set α) (hf : Set.InjOn f M) (E : Set β)
    (hE : E = f '' M) (R : β → β → Prop) (hR : ∀ x y, R x y → y ∈ E) :
    (∀ C₁ ∈ E, ∀ C₂ ∈ E, Relation.ReflTransGen R C₁ C₂) ↔
      ∀ a ∈ M, ∀ b ∈ M,
        Relation.ReflTransGen (fun a b => a ∈ M ∧ b ∈ M ∧ R (f a) (f b)) a b := by
  subst hE
  constructor
  · intro h a ha b hb
    have key : ∀ y, Relation.ReflTransGen R (f a) y → ∃ b' ∈ M, f b' = y ∧
        Relation.ReflTransGen (fun a b => a ∈ M ∧ b ∈ M ∧ R (f a) (f b)) a b' := by
      intro y hy
      induction hy with
      | refl => exact ⟨a, ha, rfl, Relation.ReflTransGen.refl⟩
      | tail _ hyz ih =>
        obtain ⟨b', hb', rfl, hr⟩ := ih
        obtain ⟨b'', hb'', rfl⟩ := hR _ _ hyz
        exact ⟨b'', hb'', rfl, hr.tail ⟨hb', hb'', hyz⟩⟩
    obtain ⟨b', hb', hbb, hr⟩ := key _ (h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩)
    rwa [hf hb' hb hbb] at hr
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (h a ha b hb).lift f fun _ _ hxy => hxy.2.2

theorem withBot_add_one_le_iff (c : ℕ) (a : WithBot ℕ∞) :
    ((c + 1 : ℕ) : WithBot ℕ∞) ≤ a + 1 ↔ (c : WithBot ℕ∞) ≤ a := by
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add]
    exact iff_of_false (not_le_of_gt (WithBot.bot_lt_coe ((c + 1 : ℕ) : ℕ∞)))
      (not_le_of_gt (WithBot.bot_lt_coe (c : ℕ∞)))
  | coe a =>
    have h := ENat.add_le_add_iff_right (n := (c : ℕ∞)) (m := a) (k := 1) (by simp)
    have h' : (((c + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((a + 1 : ℕ∞) : WithBot ℕ∞) ↔
        ((c : ℕ∞) : WithBot ℕ∞) ≤ (a : WithBot ℕ∞) := by
      rw [WithBot.coe_le_coe, WithBot.coe_le_coe]; push_cast; exact h
    exact h'

end KLOS.Bertini.Hartshorne.PN

end
