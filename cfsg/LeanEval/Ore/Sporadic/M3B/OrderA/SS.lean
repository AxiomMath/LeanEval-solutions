module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# A group-theoretic Schreier–Sims bound

`T i` are lists of group elements (coset representatives at level `i`), `Xs i` a decreasing family
of sets of "strong generators".  If the identity is the first transversal element, every transversal
element lies in `⟨Xs i⟩`, and every `x ∈ Xs i` times a transversal element equals another
transversal element times a product of deeper transversal elements, then `⟨Xs 0⟩` consists of
products `t₀ t₁ ⋯ t_{m-1}`; in particular `|⟨Xs 0⟩| ≤ ∏ |T i|`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.SS

open Classical

variable {Γ : Type*} [Group Γ]

/-- Products `t_i t_{i+1} ⋯ t_{i+n-1}`. -/
@[expose] def siftN (T : ℕ → List Γ) (i : ℕ) : ℕ → Set Γ
  | 0 => {1}
  | n + 1 => {g | ∃ t ∈ T i, ∃ s ∈ siftN T (i + 1) n, g = t * s}

theorem siftN_card [Finite Γ] (T : ℕ → List Γ) (i n : ℕ) :
    (siftN T i n).ncard ≤ ∏ j ∈ Finset.range n, (T (i + j)).length := by
  induction n generalizing i with
  | zero => simp [siftN]
  | succ n ih =>
    have himg : siftN T i (n + 1) =
        (fun p : Γ × Γ => p.1 * p.2) '' ({t | t ∈ T i} ×ˢ siftN T (i + 1) n) := by
      ext g
      simp only [siftN, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
      constructor
      · rintro ⟨t, ht, s, hs, rfl⟩; exact ⟨(t, s), ⟨ht, hs⟩, rfl⟩
      · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩; exact ⟨t, ht, s, hs, rfl⟩
    rw [himg]
    refine le_trans (Set.ncard_image_le (Set.toFinite _)) ?_
    rw [Set.ncard_prod]
    have h1 : ({t | t ∈ T i} : Set Γ).ncard ≤ (T i).length := by
      have : ({t | t ∈ T i} : Set Γ) = ((T i).toFinset : Set Γ) := by ext; simp
      rw [this, Set.ncard_coe_finset]; exact List.toFinset_card_le _
    rw [Finset.prod_range_succ']
    simp only [add_zero, Nat.add_assoc, add_comm 1]
    have := ih (i + 1)
    calc _ ≤ (T i).length * ∏ j ∈ Finset.range n, (T (i + 1 + j)).length :=
          Nat.mul_le_mul h1 this
      _ = _ := by
          rw [mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [show i + 1 + j = i + (j + 1) by omega]

variable [Finite Γ]

/-- The abstract Schreier–Sims bound. -/
theorem closure_subset_siftN (m : ℕ) (Xs : ℕ → Set Γ) (T : ℕ → List Γ)
    (hmono : ∀ i, i < m → Xs (i + 1) ⊆ Subgroup.closure (Xs i))
    (hone : ∀ i < m, (1 : Γ) ∈ T i)
    (hT : ∀ i < m, ∀ t ∈ T i, t ∈ Subgroup.closure (Xs i))
    (hS : ∀ i < m, ∀ x ∈ Xs i, ∀ t ∈ T i, ∃ t' ∈ T i, ∃ s ∈ siftN T (i + 1) (m - (i + 1)),
      x * t = t' * s)
    (hX : Xs m ⊆ {1}) :
    ∀ n ≤ m, (Subgroup.closure (Xs (m - n)) : Set Γ) ⊆ siftN T (m - n) n := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.sub_zero, siftN]
    intro g hg
    have : Subgroup.closure (Xs m) ≤ ⊥ := by
      rw [Subgroup.closure_le]; intro x hx; have := hX hx; simp at this; simp [this]
    have := this hg
    simpa using this
  | succ n ih =>
    intro hn
    have hi : m - (n + 1) < m := by omega
    set i := m - (n + 1) with hidef
    have hi1 : m - n = i + 1 := by omega
    have IH := ih (by omega)
    rw [hi1] at IH
    -- H = closure (Xs (i+1)) equals siftN (i+1) n
    have hsubH : ∀ j, i + 1 ≤ j → j < m → ∀ t ∈ T j, t ∈ Subgroup.closure (Xs (i + 1)) := by
      intro j hj hjm t ht
      have hanti : ∀ a b, a ≤ b → b ≤ m → Subgroup.closure (Xs b) ≤ Subgroup.closure (Xs a) := by
        intro a b hab
        induction hab with
        | refl => intro _; exact le_rfl
        | step hle ih' =>
          intro hb
          rename_i b'
          refine le_trans ?_ (ih' (by omega))
          rw [Subgroup.closure_le]
          exact hmono b' (by omega)
      exact hanti _ _ hj (by omega) (hT j hjm t ht)
    have hsift_sub : ∀ (a b : ℕ), i + 1 ≤ a → a + b ≤ m → ∀ g ∈ siftN T a b,
        g ∈ Subgroup.closure (Xs (i + 1)) := by
      intro a b
      induction b generalizing a with
      | zero => intro _ _ g hg; simp only [siftN, Set.mem_singleton_iff] at hg; subst hg; exact one_mem _
      | succ b ihb =>
        intro ha hab g hg
        obtain ⟨t, ht, s, hs, rfl⟩ := hg
        exact mul_mem (hsubH a ha (by omega) t ht) (ihb (a + 1) (by omega) (by omega) s hs)
    set H := Subgroup.closure (Xs (i + 1)) with hH
    have hHs : siftN T (i + 1) n = (H : Set Γ) := by
      apply Set.Subset.antisymm
      · exact fun g hg => hsift_sub (i + 1) n le_rfl (by omega) g hg
      · exact IH
    -- Q = T_i * H
    let Q : Set Γ := siftN T i (n + 1)
    have hQ : ∀ g ∈ Q, ∃ t ∈ T i, ∃ h ∈ H, g = t * h := by
      rintro g ⟨t, ht, s, hs, rfl⟩
      exact ⟨t, ht, s, by rw [← SetLike.mem_coe, ← hHs]; exact hs, rfl⟩
    have hQ' : ∀ t ∈ T i, ∀ h ∈ H, t * h ∈ Q := by
      intro t ht h hh
      exact ⟨t, ht, h, by rw [hHs]; exact hh, rfl⟩
    have hQ1 : (1 : Γ) ∈ Q := by simpa using hQ' 1 (hone i hi) 1 (one_mem _)
    have hmul : ∀ x ∈ Xs i, ∀ q ∈ Q, x * q ∈ Q := by
      intro x hx q hq
      obtain ⟨t, ht, h, hh, rfl⟩ := hQ q hq
      obtain ⟨t', ht', s, hs, hxt⟩ := hS i hi x hx t ht
      rw [← mul_assoc, hxt, mul_assoc]
      refine hQ' t' ht' (s * h) (mul_mem ?_ hh)
      exact hsift_sub (i + 1) (m - (i + 1)) le_rfl (by omega) s hs
    -- all g in closure act on Q
    have hall : ∀ g ∈ Subgroup.closure (Xs i), ∀ q ∈ Q, g * q ∈ Q := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact fun q hq => hmul x hx q hq
      | one => intro q hq; simpa using hq
      | mul a b _ _ iha ihb => intro q hq; rw [mul_assoc]; exact iha _ (ihb q hq)
      | inv a _ iha =>
        intro q hq
        have hpow : ∀ j : ℕ, ∀ q ∈ Q, a ^ j * q ∈ Q := by
          intro j
          induction j with
          | zero => intro q hq; simpa using hq
          | succ j ihj =>
            intro q hq
            rw [pow_succ', mul_assoc]
            exact iha _ (ihj q hq)
        have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
          apply inv_eq_of_mul_eq_one_right
          have := orderOf_pos a
          rw [← pow_succ', Nat.sub_add_cancel this, pow_orderOf_eq_one]
        rw [hinv]; exact hpow _ q hq
    intro g hg
    have := hall g hg 1 hQ1
    simpa using this

theorem card_closure_le (m : ℕ) (Xs : ℕ → Set Γ) (T : ℕ → List Γ)
    (hmono : ∀ i, i < m → Xs (i + 1) ⊆ Subgroup.closure (Xs i))
    (hone : ∀ i < m, (1 : Γ) ∈ T i)
    (hT : ∀ i < m, ∀ t ∈ T i, t ∈ Subgroup.closure (Xs i))
    (hS : ∀ i < m, ∀ x ∈ Xs i, ∀ t ∈ T i, ∃ t' ∈ T i, ∃ s ∈ siftN T (i + 1) (m - (i + 1)),
      x * t = t' * s)
    (hX : Xs m ⊆ {1}) :
    Nat.card (Subgroup.closure (Xs 0)) ≤ ∏ j ∈ Finset.range m, (T j).length := by
  have h := closure_subset_siftN m Xs T hmono hone hT hS hX m le_rfl
  simp only [Nat.sub_self] at h
  have h1 : Nat.card (Subgroup.closure (Xs 0)) = (Subgroup.closure (Xs 0) : Set Γ).ncard :=
    (Nat.card_coe_set_eq _)
  rw [h1]
  refine le_trans (Set.ncard_le_ncard h (Set.toFinite _)) ?_
  have := siftN_card T 0 m
  simpa using this

end CFSG.LeanEval.Ore.M3B.SS
