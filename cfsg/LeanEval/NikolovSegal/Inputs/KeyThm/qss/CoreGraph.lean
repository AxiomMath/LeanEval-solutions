module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Find

/-! # Depth functions on a connected-component structure (node `kt-qss`) -/

public section

namespace NikolovSegal.KeyThm.QSS

universe u

/-- `DReach Hyp IsRt n s`: `s` is reached from a root by an `Hyp`-path of length `n`. -/
inductive DReach {I : Type u} (Hyp : I → I → Prop) (IsRt : I → Prop) : ℕ → I → Prop
  | root {s} : IsRt s → DReach Hyp IsRt 0 s
  | step {n s s'} : DReach Hyp IsRt n s' → Hyp s' s → DReach Hyp IsRt (n + 1) s

/-- Breadth-first depth.  For a symmetric relation `Hyp` there is a set of *roots* (one per
connected component) and a depth function `d` with `d s = 0 ↔ s` is a root, every non-root has a
neighbour of depth one less, and depths of neighbours differ by at most one (on the correct side). -/
theorem exists_depth {I : Type u} (Hyp : I → I → Prop) (hsym : Symmetric Hyp) :
    ∃ (IsRt : I → Prop) (d : I → ℕ),
      (∀ s, ∃ r, IsRt r ∧ Relation.ReflTransGen Hyp r s) ∧
      (∀ r r', IsRt r → IsRt r' → Relation.ReflTransGen Hyp r r' → r = r') ∧
      (∀ s, d s = 0 ↔ IsRt s) ∧
      (∀ s, d s ≠ 0 → ∃ s', Hyp s' s ∧ d s' + 1 = d s) ∧
      (∀ s t, Hyp s t → d t ≤ d s + 1) := by
  classical
  have hsymRT : ∀ a b, Relation.ReflTransGen Hyp a b → Relation.ReflTransGen Hyp b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hh ih => exact Relation.ReflTransGen.head (hsym hh) ih
  let sd : Setoid I :=
    ⟨Relation.ReflTransGen Hyp, ⟨fun _ => Relation.ReflTransGen.refl,
      fun h => hsymRT _ _ h, fun h h' => h.trans h'⟩⟩
  let rep : I → I := fun s => Quotient.out (Quotient.mk sd s)
  have hrep : ∀ s, Relation.ReflTransGen Hyp (rep s) s := fun s => by
    have := Quotient.mk_out (s := sd) s
    exact this
  have hrepeq : ∀ s t, Relation.ReflTransGen Hyp s t → rep s = rep t := by
    intro s t h
    have : (Quotient.mk sd s) = Quotient.mk sd t := Quotient.sound h
    simp only [rep, this]
  let IsRt : I → Prop := fun s => rep s = s
  have hexists : ∀ s, ∃ n, DReach Hyp IsRt n s := by
    intro s
    have hroot : IsRt (rep s) := hrepeq _ _ (hrep s)
    have key : ∀ t, Relation.ReflTransGen Hyp (rep s) t → ∃ n, DReach Hyp IsRt n t := by
      intro t ht
      induction ht with
      | refl => exact ⟨0, DReach.root hroot⟩
      | tail _ h ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, DReach.step hn h⟩
    exact key s (hrep s)
  let d : I → ℕ := fun s => Nat.find (hexists s)
  have hspec : ∀ s, DReach Hyp IsRt (d s) s := fun s => Nat.find_spec (hexists s)
  have hmin : ∀ s n, DReach Hyp IsRt n s → d s ≤ n := fun s n h => Nat.find_min' (hexists s) h
  refine ⟨IsRt, d, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨rep s, hrepeq _ _ (hrep s), hrep s⟩
  · intro r r' hr hr' h
    have := hrepeq _ _ h
    rw [hr, hr'] at this
    exact this
  · intro s
    constructor
    · intro h
      have := hspec s
      rw [h] at this
      cases this with
      | root hr => exact hr
    · intro h
      exact Nat.le_zero.mp (hmin s 0 (DReach.root h))
  · intro s hs
    have h := hspec s
    obtain ⟨n, hn⟩ : ∃ n, d s = n + 1 := ⟨d s - 1, by omega⟩
    rw [hn] at h
    cases h with
    | step hn' hh =>
      rename_i s'
      refine ⟨s', hh, ?_⟩
      have h1 : d s' ≤ _ := hmin s' _ hn'
      have h2 : d s ≤ d s' + 1 := hmin s _ (DReach.step (hspec s') hh)
      omega
  · intro s t h
    exact hmin t _ (DReach.step (hspec s) h)

end NikolovSegal.KeyThm.QSS
