module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Butler-style centraliser / conjugator counting along a stabiliser chain

Abstract soundness theorem.  `L 0 ≥ L 1 ≥ … ≥ L m = 1` with transversal lists `T j` (of data
items `e : E`, with `elt e ∈ L j`) such that every `h ∈ L j` is in `elt e * L (j+1)` for some
`e ∈ T j`.  A *path* is a reversed list `[e_{j-1}, …, e_0]`, with
`pathElt = elt e_0 * elt e_1 * … * elt e_{j-1}`.

For `g g0 : G`, the set `nodeSet s = {h ∈ L j | h g h⁻¹ = (pathElt s)⁻¹ g0 (pathElt s)}`
(`j = |s|`) has at most `cntC` elements, where `cntC` only needs a `Bool` pruning test that is
sound (`prune (e :: s) = false` implies the child node set is empty).
-/

public section

namespace CFSG.LeanEval.Ore.Class

open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {E : Type*}

/-- Group element of a (reversed) path. -/
@[expose] def pathElt (elt : E → G) : List E → G
  | [] => 1
  | e :: s => pathElt elt s * elt e

/-- Computational count with pruning. -/
@[expose] def cntC (T : ℕ → List E) (prune : List E → Bool) : ℕ → List E → ℕ
  | 0, _ => 1
  | f + 1, s => ((T s.length).map fun e =>
      if prune (e :: s) then cntC T prune f (e :: s) else 0).sum

/-- A stabiliser chain `L 0 ≥ … ≥ L m = 1` with transversal lists `T j` of data items `e`
(group element `elt e ∈ L j`) covering each `L j` modulo `L (j+1)`. -/
structure ChainData (G : Type*) [Group G] (E : Type*) where
  m : ℕ
  L : ℕ → Subgroup G
  elt : E → G
  T : ℕ → List E
  tr_mem : ∀ j < m, ∀ e ∈ T j, elt e ∈ L j
  cover : ∀ j < m, ∀ h ∈ L j, ∃ e ∈ T j, (elt e)⁻¹ * h ∈ L (j + 1)
  last : ∀ h ∈ L m, h = 1

/-- The set of conjugators at a node. -/
@[expose] noncomputable def nodeSet (C : ChainData G E) (g g0 : G) (s : List E) : Finset G :=
  Finset.univ.filter fun h => h ∈ C.L s.length ∧
    h * g * h⁻¹ = (pathElt C.elt s)⁻¹ * g0 * pathElt C.elt s

/-- Soundness of the pruned count: the number of conjugators at a node is at most `cntC`, provided
`prune` only rejects nodes with empty conjugator set. -/
theorem nodeSet_card_le (C : ChainData G E) (g g0 : G) (prune : List E → Bool)
    (Valid : E → Prop) (hT : ∀ j e, e ∈ C.T j → Valid e)
    (hprune : ∀ s e, (∀ x ∈ s, Valid x) → Valid e → s.length < C.m →
      prune (e :: s) = false → nodeSet C g g0 (e :: s) = ∅) :
    ∀ f s, (∀ x ∈ s, Valid x) → s.length + f = C.m →
      (nodeSet C g g0 s).card ≤ cntC C.T prune f s := by
  intro f
  induction f with
  | zero =>
    intro s hv hs
    simp only [add_zero] at hs
    simp only [cntC]
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [nodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [C.last a (hs ▸ ha.1), C.last b (hs ▸ hb.1)]
  | succ f ih =>
    intro s hv hs
    have hj : s.length < C.m := by omega
    -- partial coverings by a prefix list of transversal items
    have key : ∀ ℓ : List E, (∀ e ∈ ℓ, Valid e) → ((nodeSet C g g0 s).filter fun h =>
        ∃ e ∈ ℓ, (C.elt e)⁻¹ * h ∈ C.L (s.length + 1)).card ≤
        (ℓ.map fun e => if prune (e :: s) then cntC C.T prune f (e :: s) else 0).sum := by
      intro ℓ hℓ
      induction ℓ with
      | nil => simp
      | cons e ℓ ihℓ =>
        have hsub : ((nodeSet C g g0 s).filter fun h =>
            ∃ e' ∈ e :: ℓ, (C.elt e')⁻¹ * h ∈ C.L (s.length + 1)) ⊆
            (nodeSet C g g0 (e :: s)).image (fun h' => C.elt e * h') ∪
            ((nodeSet C g g0 s).filter fun h =>
              ∃ e' ∈ ℓ, (C.elt e')⁻¹ * h ∈ C.L (s.length + 1)) := by
          intro h hh
          simp only [Finset.mem_filter, List.mem_cons] at hh
          obtain ⟨hh1, e', he' | he', hh2⟩ := hh
          · subst he'
            refine Finset.mem_union_left _ ?_
            rw [Finset.mem_image]
            refine ⟨(C.elt e')⁻¹ * h, ?_, by group⟩
            simp only [nodeSet, Finset.mem_filter, Finset.mem_univ, true_and,
              List.length_cons]
            simp only [nodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh1
            refine ⟨hh2, ?_⟩
            simp only [pathElt]
            calc (C.elt e')⁻¹ * h * g * ((C.elt e')⁻¹ * h)⁻¹
                = (C.elt e')⁻¹ * (h * g * h⁻¹) * C.elt e' := by group
              _ = _ := by rw [hh1.2]; group
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh1, e', he', hh2⟩)
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        rw [List.map_cons, List.sum_cons]
        refine Nat.add_le_add ?_ (ihℓ fun x hx => hℓ x (List.mem_cons_of_mem _ hx))
        refine Finset.card_image_le.trans ?_
        by_cases hp : prune (e :: s) = true
        · rw [if_pos hp]
          exact ih (e :: s) (by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hℓ x (List.mem_cons_self ..)
            · exact hv x hx) (by simp; omega)
        · rw [if_neg hp]
          have := hprune s e hv (hℓ e (List.mem_cons_self ..)) hj (by simpa using hp)
          rw [this]; simp
    have hall : (nodeSet C g g0 s).filter (fun h =>
        ∃ e ∈ C.T s.length, (C.elt e)⁻¹ * h ∈ C.L (s.length + 1)) = nodeSet C g g0 s := by
      apply Finset.filter_true_of_mem
      intro h hh
      simp only [nodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      exact C.cover s.length hj h hh.1
    have := key (C.T s.length) (fun e he => hT _ e he)
    rw [hall] at this
    simpa [cntC] using this

end CFSG.LeanEval.Ore.Class
