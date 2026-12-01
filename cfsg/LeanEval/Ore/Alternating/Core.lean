module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import LeanEval.Ore.Alternating.ListPerm
public import LeanEval.Ore.Alternating.Fac

/-!
# Core factorisation of two equal-length cycles

Defines `Alt.FacK` (a `Fac` with a prescribed cycle length) and `Alt.Core`: two equal-length cycles
whose product merges into one cycle. Part of the Ore/Miller argument that every even permutation of
`Aₙ` is a product of two conjugate permutations.
-/

public section

namespace CFSG.LeanEval.Ore.Alt

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- sign of a cycle of length `k`. -/
@[expose] def sgnl (k : ℕ) : ℤˣ := if Even k then -1 else 1

/-- `Fac` with the support size of `P` recorded. -/
@[expose] def FacK (g : Perm α) (s : ℤˣ) (e : Prop) (k : ℕ) : Prop :=
  ∃ P Q : Perm α, g = P * Q ∧ P.cycleType = Q.cycleType ∧ P.support ⊆ g.support ∧
    Q.support ⊆ g.support ∧ sign P = s ∧ (e → ∃ n ∈ P.cycleType, Even n) ∧ P.support.card = k

/-- A `FacK` factorisation is in particular a `Fac` factorisation. -/
theorem FacK.toFac {g : Perm α} {s : ℤˣ} {e : Prop} {k : ℕ} (h : FacK g s e k) : Fac g s e := by
  obtain ⟨P, Q, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨P, Q, h1, h2, h3, h4, h5, h6⟩

/-- The cycle `formPerm l` of a duplicate-free list of length `≥ 2` has support `l`, cycle type `{|l|}`, sign `sgnl |l|` and support size `|l|`. -/
theorem formPerm_facts {l : List α} (hl : l.Nodup) (h2 : 2 ≤ l.length) :
    (l.formPerm).support = l.toFinset ∧ (l.formPerm).cycleType = {l.length} ∧
      sign l.formPerm = sgnl l.length ∧ l.formPerm.support.card = l.length := by
  have hc := List.isCycle_formPerm hl h2
  have hs : l.formPerm.support = l.toFinset :=
    List.support_formPerm_of_nodup l hl (fun x hx => by simp [hx] at h2)
  have hcard : l.formPerm.support.card = l.length := by
    rw [hs, List.toFinset_card_of_nodup hl]
  refine ⟨hs, ?_, ?_, hcard⟩
  · rw [hc.cycleType, hcard]
  · rw [hc.sign, hcard, sgnl]
    by_cases h : Even l.length
    · simp [h, Even.neg_one_pow h]
    · simp [h, Nat.not_even_iff_odd.1 h |>.neg_one_pow]

/-- Two duplicate-free lists of equal length `≥ 2` whose cycles multiply to `π` and move every point of `π`'s support give a `FacK` factorisation of `π` of cycle length `|LP|`. -/
theorem facK_of_lists {π : Perm α} {LP LQ : List α} (hP : LP.Nodup) (hQ : LQ.Nodup)
    (hlen : LP.length = LQ.length) (h2 : 2 ≤ LP.length)
    (hπ : π = LP.formPerm * LQ.formPerm) (hsP : ∀ x ∈ LP, π x ≠ x) (hsQ : ∀ x ∈ LQ, π x ≠ x) :
    FacK π (sgnl LP.length) (Even LP.length) LP.length := by
  obtain ⟨s1, c1, g1, k1⟩ := formPerm_facts hP h2
  obtain ⟨s2, c2, g2, k2⟩ := formPerm_facts hQ (hlen ▸ h2)
  refine ⟨LP.formPerm, LQ.formPerm, hπ, by rw [c1, c2, hlen], ?_, ?_, g1, ?_, k1⟩
  · intro x hx
    rw [s1] at hx
    simpa using hsP x (by simpa using hx)
  · intro x hx
    rw [s2] at hx
    simpa using hsQ x (by simpa using hx)
  · intro he
    exact ⟨LP.length, by rw [c1]; simp, he⟩

/-- Two equal-length cycles `(l1 ++ [u])`, `(v :: l2)` multiplying to `π`, with room to merge. -/
structure Core (π : Perm α) (l1 : List α) (u v : α) (l2 : List α) : Prop where
  nodupA : (l1 ++ [u]).Nodup
  nodupB : (v :: l2).Nodup
  v_nmem : v ∉ l1 ++ [u]
  u_nmem : u ∉ v :: l2
  len : l1.length = l2.length
  ne : l1 ≠ []
  prod : π = (l1 ++ [u]).formPerm * (v :: l2).formPerm
  supp : ∀ x ∈ l1 ++ u :: v :: l2, π x ≠ x

/-- A `Core` configuration factorises `π` as a product of two conjugate cycles of length `|l1| + 1`. -/
theorem Core.ore {π : Perm α} {l1 : List α} {u v : α} {l2 : List α} (h : Core π l1 u v l2) :
    FacK π (sgnl (l1.length + 1)) (Even (l1.length + 1)) (l1.length + 1) := by
  have := facK_of_lists (π := π) h.nodupA h.nodupB (by simp [h.len]) ?_ h.prod ?_ ?_
  · simpa using this
  · have : l1.length ≠ 0 := by simpa using h.ne
    simp; omega
  · intro x hx; exact h.supp x (by simp at hx ⊢; tauto)
  · intro x hx; exact h.supp x (by simp at hx ⊢; tauto)

/-- A `Core` configuration also factorises `π` with cycles of length `|l1| + 2` (after merging the overlap). -/
theorem Core.merged {π : Perm α} {l1 : List α} {u v : α} {l2 : List α} (h : Core π l1 u v l2) :
    FacK π (sgnl (l1.length + 2)) (Even (l1.length + 2)) (l1.length + 2) := by
  have hA : (l1 ++ [u, v]).Nodup := by
    have : l1 ++ [u, v] = (l1 ++ [u]) ++ [v] := by simp
    rw [this, List.nodup_append]
    exact ⟨h.nodupA, by simp, by intro a ha b hb; simp at hb; subst hb; exact fun h' => h.v_nmem (h' ▸ ha)⟩
  have hB : (u :: v :: l2).Nodup := List.nodup_cons.2 ⟨h.u_nmem, h.nodupB⟩
  have hne : l1.length ≠ 0 := by simpa using h.ne
  have := facK_of_lists (π := π) hA hB (by simp [h.len]) (by simp)
    (h.prod.trans (formPerm_merge l1 u v l2)) ?_ ?_
  · simpa using this
  · intro x hx; exact h.supp x (by simp at hx ⊢; tauto)
  · intro x hx; exact h.supp x (by simp at hx ⊢; tauto)

end CFSG.LeanEval.Ore.Alt
