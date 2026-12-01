module

public import LeanEval.Ore.Alternating.CorePieces

/-!
# Factorisation pieces for cycles and pairs of cycles

Decomposes an odd cycle or a pair of cycles of even length into a product of two permutations of equal
cycle type (`Fac`), including the exceptional configuration of cycle lengths `2` and `4`
(Ore 1951, Miller 1899).
-/

public section

namespace CFSG.LeanEval.Ore.Alt

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `Av g`: `g` is a product `P * Q` of two permutations of equal cycle type supported in `supp g`, with `P` even and either an even cycle in `P` or enough free room (`|supp P| + 2 ≤ max |supp g| 5`). -/
@[expose] def Av (g : Perm α) : Prop :=
  ∃ P Q : Perm α, g = P * Q ∧ P.cycleType = Q.cycleType ∧ P.support ⊆ g.support ∧
    Q.support ⊆ g.support ∧ sign P = 1 ∧
    ((∃ n ∈ P.cycleType, Even n) ∨ P.support.card + 2 ≤ max g.support.card 5)

/-- `Av g` implies `Fac g 1 False`. -/
theorem Av.toFac {g : Perm α} (h : Av g) : Fac g 1 False := by
  obtain ⟨P, Q, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨P, Q, h1, h2, h3, h4, h5, fun h => h.elim⟩

/-- `sgnl k = -1` for even `k`. -/
theorem sgnl_of_even {k : ℕ} (h : Even k) : sgnl k = -1 := by simp [sgnl, h]
/-- `sgnl k = 1` for odd `k`. -/
theorem sgnl_of_odd {k : ℕ} (h : Odd k) : sgnl k = 1 := by
  simp [sgnl, Nat.not_even_iff_odd.2 h]

/-- A `Core` configuration gives an odd-sign `Fac` with an even cycle. -/
theorem Core.bv {π : Perm α} {l1 : List α} {u v : α} {l2 : List α} (h : Core π l1 u v l2) :
    Fac π (-1) True := by
  rcases Nat.even_or_odd (l1.length + 1) with he | ho
  · obtain ⟨P, Q, h1, h2, h3, h4, h5, h6, -⟩ := h.ore
    exact ⟨P, Q, h1, h2, h3, h4, by rw [h5, sgnl_of_even he], fun _ => h6 he⟩
  · have he : Even (l1.length + 2) := by
      obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
    obtain ⟨P, Q, h1, h2, h3, h4, h5, h6, -⟩ := h.merged
    exact ⟨P, Q, h1, h2, h3, h4, by rw [h5, sgnl_of_even he], fun _ => h6 he⟩

/-- A `Core` configuration gives `Av` of the product. -/
theorem Core.av {π : Perm α} {l1 : List α} {u v : α} {l2 : List α} (h : Core π l1 u v l2)
    (K : ℕ) (hK : π.support.card = K) (hb1 : Odd (l1.length + 1) → l1.length + 3 ≤ max K 5)
    (hb2 : Even (l1.length + 1) → l1.length + 4 ≤ max K 5) : Av π := by
  rcases Nat.even_or_odd (l1.length + 1) with he | ho
  · obtain ⟨P, Q, h1, h2, h3, h4, h5, h6, h7⟩ := h.merged
    have ho : Odd (l1.length + 2) := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    refine ⟨P, Q, h1, h2, h3, h4, by rw [h5, sgnl_of_odd ho], Or.inr ?_⟩
    rw [h7, hK]; have := hb2 he; omega
  · obtain ⟨P, Q, h1, h2, h3, h4, h5, h6, h7⟩ := h.ore
    refine ⟨P, Q, h1, h2, h3, h4, by rw [h5, sgnl_of_odd ho], Or.inr ?_⟩
    rw [h7, hK]; have := hb1 ho; omega

/-- A cycle as a list: `c = formPerm L` with `L` duplicate-free of length `|supp c|`. -/
theorem cycle_list {c : Perm α} (hc : c.IsCycle) :
    ∃ L : List α, L.Nodup ∧ c = L.formPerm ∧ L.length = c.support.card ∧ ∀ y ∈ L, c y ≠ y := by
  have ⟨x, hx, _⟩ := hc
  refine ⟨c.toList x, nodup_toList c x, ?_, ?_, ?_⟩
  · rw [formPerm_toList, hc.cycleOf_eq hx]
  · rw [length_toList, hc.cycleOf_eq hx]
  · intro y hy
    rw [mem_toList_iff] at hy
    have h1 : c x ≠ x := hx
    intro h2
    exact h1 (hy.1.apply_eq_self_iff.2 h2)

/-- List decomposition `L = x :: (t ++ a :: v :: w)` with `|t| = |w|` for odd length `2i+1`. -/
theorem list_decomp_odd (L : List α) (i : ℕ) (hi : 1 ≤ i) (hL : L.length = 2 * i + 1) :
    ∃ x t a v w, L = x :: (t ++ a :: v :: w) ∧ t.length = i - 1 ∧ w.length = i - 1 := by
  rcases L with _ | ⟨x, rest⟩
  · simp at hL
  · simp only [List.length_cons] at hL
    have hd := List.take_append_drop (i - 1) rest
    have hl : (rest.drop (i - 1)).length = i + 1 := by simp; omega
    have ht : (rest.take (i - 1)).length = i - 1 := by simp; omega
    generalize rest.drop (i - 1) = D at hd hl
    generalize rest.take (i - 1) = T at hd ht
    rcases D with _ | ⟨a, D⟩
    · simp at hl
    rcases D with _ | ⟨v, w⟩
    · simp at hl; omega
    refine ⟨x, T, a, v, w, by rw [← hd], ht, ?_⟩
    simp at hl; omega

/-- List decomposition for a cycle of even length `2i`. -/
theorem list_decomp_pair1 (L : List α) (i : ℕ) (hi : 1 ≤ i) (hL : L.length = 2 * i) :
    ∃ x m1 c, L = (x :: m1) ++ [c] ∧ m1.length = 2 * i - 2 := by
  rcases L.eq_nil_or_concat with h | ⟨L', c, h⟩
  · subst h; simp at hL; omega
  · subst h
    rcases L' with _ | ⟨x, m1⟩
    · simp at hL; omega
    · exact ⟨x, m1, c, by simp, by simp at hL; omega⟩

/-- List decomposition for the second cycle of even length `2j ≥ 2i`. -/
theorem list_decomp_pair2 (L : List α) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hL : L.length = 2 * j) :
    ∃ q e v r, L = q ++ e :: v :: r ∧ q.length = j - i ∧ r.length = i + j - 2 := by
  have hd := List.take_append_drop (j - i) L
  have hl : (L.drop (j - i)).length = i + j := by simp; omega
  have ht : (L.take (j - i)).length = j - i := by simp; omega
  generalize L.drop (j - i) = D at hd hl
  generalize L.take (j - i) = T at hd ht
  rcases D with _ | ⟨a, D⟩
  · simp at hl; omega
  rcases D with _ | ⟨v, w⟩
  · simp at hl; omega
  refine ⟨T, a, v, w, by rw [← hd], ht, ?_⟩
  simp at hl; omega

/-- An odd cycle of length `2i+1 ≥ 3` satisfies `Av`. -/
theorem odd_cycle_piece {c : Perm α} (hc : c.IsCycle) {i : ℕ} (hi : 1 ≤ i)
    (hcard : c.support.card = 2 * i + 1) : Av c ∧ Fac c (-1) True := by
  obtain ⟨L, hnd, hcL, hlen, hs⟩ := cycle_list hc
  obtain ⟨x, t, a, v, w, rfl, ht, hw⟩ := list_decomp_odd L i hi (hlen.trans hcard)
  have hCore := core_odd (π := c) x a v t w hnd (by omega) hcL hs
  have hll : (t ++ [a]).length = i := by simp; omega
  refine ⟨hCore.av (2 * i + 1) hcard ?_ ?_, hCore.bv⟩
  · intro ho; rw [hll] at ho ⊢; simp [Nat.odd_iff] at ho; omega
  · intro he; rw [hll] at he ⊢; simp [Nat.even_iff] at he; omega

/-- Two disjoint cycles of even lengths `2i ≤ 2j` yield a `Core` configuration. -/
theorem pair_core {c1 c2 : Perm α} (h1 : c1.IsCycle) (h2 : c2.IsCycle) (hd : Disjoint c1 c2)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hc1 : c1.support.card = 2 * i)
    (hc2 : c2.support.card = 2 * j) :
    ∃ l1 u v l2, Core (c1 * c2) l1 u v l2 ∧ l1.length = i + j := by
  obtain ⟨L1, hn1, hL1, hl1, hs1⟩ := cycle_list h1
  obtain ⟨L2, hn2, hL2, hl2, hs2⟩ := cycle_list h2
  obtain ⟨x, m1, c, rfl, hm1⟩ := list_decomp_pair1 L1 i hi (hl1.trans hc1)
  obtain ⟨q, e, v, r, rfl, hq, hr⟩ := list_decomp_pair2 L2 i j hi hij (hl2.trans hc2)
  have hdis : ∀ y, c1 y ≠ y → c2 y = y := fun y hy => (hd y).resolve_left hy
  have hdis' : ∀ y, c2 y ≠ y → c1 y = y := fun y hy => (hd y).resolve_right hy
  have hnd : (((x :: m1) ++ [c]) ++ (q ++ e :: v :: r)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hn1, hn2, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (hs1 a ha) (by have := hdis' a (hs2 a hb); exact this)
  refine ⟨(m1 ++ c :: q) ++ [e], x, v, r ++ [c, e], core_pair x m1 c q e v r hnd
    (by omega) (by rw [hL1, hL2]) ?_, by simp; omega⟩
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · have h' := hs1 y h
    rw [Perm.mul_apply, hdis y h']
    exact h'
  · have h' := hs2 y h
    have hz : c2 (c2 y) ≠ c2 y := fun h => h' (c2.injective h)
    rw [Perm.mul_apply, hdis' (c2 y) hz]
    exact h'

/-- Explicit identity for six distinct points used in the exceptional case of cycle lengths `2` and `4`. -/
theorem sp_id (a b c d e f : α) (h : [a, b, c, d, e, f].Nodup) :
    [a, b, c, d].formPerm * [e, f].formPerm = (swap b d * swap e f) * (swap a d * swap b c) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h
  have hab : a ≠ b := by grind
  have hac : a ≠ c := by grind
  have had : a ≠ d := by grind
  have hae : a ≠ e := by grind
  have haf : a ≠ f := by grind
  have hbc : b ≠ c := by grind
  have hbd : b ≠ d := by grind
  have hbe : b ≠ e := by grind
  have hbf : b ≠ f := by grind
  have hcd : c ≠ d := by grind
  have hce : c ≠ e := by grind
  have hcf : c ≠ f := by grind
  have hde : d ≠ e := by grind
  have hdf : d ≠ f := by grind
  have hef : e ≠ f := by grind
  have hba : b ≠ a := hab.symm
  have hca : c ≠ a := hac.symm
  have hda : d ≠ a := had.symm
  have hea : e ≠ a := hae.symm
  have hfa : f ≠ a := haf.symm
  have hcb : c ≠ b := hbc.symm
  have hdb : d ≠ b := hbd.symm
  have heb : e ≠ b := hbe.symm
  have hfb : f ≠ b := hbf.symm
  have hdc : d ≠ c := hcd.symm
  have hec : e ≠ c := hce.symm
  have hfc : f ≠ c := hcf.symm
  have hed : e ≠ d := hde.symm
  have hfd : f ≠ d := hdf.symm
  have hfe : f ≠ e := hef.symm
  simp only [List.formPerm_cons_cons, List.formPerm_pair, List.formPerm_singleton, mul_one]
  ext y
  by_cases ya : y = a
  · subst ya; simp [swap_apply_def, *]
  by_cases yb : y = b
  · subst yb; simp [swap_apply_def, *]
  by_cases yc : y = c
  · subst yc; simp [swap_apply_def, *]
  by_cases yd : y = d
  · subst yd; simp [swap_apply_def, *]
  by_cases ye : y = e
  · subst ye; simp [swap_apply_def, *]
  by_cases yf : y = f
  · subst yf; simp [swap_apply_def, *]
  simp [swap_apply_def, *]


/-- Swaps on disjoint pairs of points commute. -/
theorem disj_swap {x y z w : α} (hx : x ≠ z) (hx' : x ≠ w) (hy : y ≠ z) (hy' : y ≠ w) :
    Disjoint (swap x y) (swap z w) := by
  intro u
  by_cases h1 : u = x
  · right; subst h1; rw [swap_apply_of_ne_of_ne hx hx']
  by_cases h2 : u = y
  · right; subst h2; rw [swap_apply_of_ne_of_ne hy hy']
  left; exact swap_apply_of_ne_of_ne h1 h2

/-- Two disjoint cycles of even lengths `2i ≤ 2j`, not of lengths `2, 4`, satisfy `Av` and an odd `Fac`. -/
theorem pair_piece {c1 c2 : Perm α} (h1 : c1.IsCycle) (h2 : c2.IsCycle) (hd : Disjoint c1 c2)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hc1 : c1.support.card = 2 * i)
    (hc2 : c2.support.card = 2 * j) (hne : ¬(i = 1 ∧ j = 2)) :
    Av (c1 * c2) ∧ Fac (c1 * c2) (-1) True := by
  obtain ⟨l1, u, v, l2, hCore, hl⟩ := pair_core h1 h2 hd hi hij hc1 hc2
  have hK : (c1 * c2).support.card = 2 * i + 2 * j := by
    rw [Perm.Disjoint.support_mul hd, Finset.card_union_of_disjoint
      (Perm.disjoint_iff_disjoint_support.1 hd), hc1, hc2]
  refine ⟨hCore.av (2 * i + 2 * j) hK ?_ ?_, hCore.bv⟩
  · intro ho; rw [hl] at ho ⊢; simp [Nat.odd_iff] at ho; omega
  · intro he; rw [hl] at he ⊢; simp [Nat.even_iff] at he; omega

/-- A transposition has cycle type `{2}`. -/
theorem cycleType_swap' {x y : α} (h : x ≠ y) : (swap x y).cycleType = {2} := by
  rw [(isCycle_swap h).cycleType, card_support_swap h]

/-- A list of length `4` is `[a, b, c, d]`. -/
theorem list_four (L : List α) (h : L.length = 4) : ∃ a b c d, L = [a, b, c, d] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, rfl⟩

/-- A list of length `2` is `[a, b]`. -/
theorem list_two (L : List α) (h : L.length = 2) : ∃ a b, L = [a, b] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at h
  exact ⟨a, b, rfl⟩

/-- The exceptional case: a 2-cycle times a disjoint 4-cycle satisfies `Av`. -/
theorem pair_special {c1 c2 : Perm α} (h1 : c1.IsCycle) (h2 : c2.IsCycle) (hd : Disjoint c1 c2)
    (hc1 : c1.support.card = 4) (hc2 : c2.support.card = 2) : Av (c1 * c2) := by
  obtain ⟨L1, hn1, hL1, hl1, hs1⟩ := cycle_list h1
  obtain ⟨L2, hn2, hL2, hl2, hs2⟩ := cycle_list h2
  have hdis : ∀ y, c1 y ≠ y → c2 y = y := fun y hy => (hd y).resolve_left hy
  have hdis' : ∀ y, c2 y ≠ y → c1 y = y := fun y hy => (hd y).resolve_right hy
  have hnd : (L1 ++ L2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hn1, hn2, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (hs1 a ha) (hdis' a (hs2 a hb))
  have hmv : ∀ y ∈ L1 ++ L2, (c1 * c2) y ≠ y := by
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · have h' := hs1 y h
      rw [Perm.mul_apply, hdis y h']
      exact h'
    · have h' := hs2 y h
      have hz : c2 (c2 y) ≠ c2 y := fun h => h' (c2.injective h)
      rw [Perm.mul_apply, hdis' (c2 y) hz]
      exact h'
  obtain ⟨a, b, c, d, rfl⟩ := list_four L1 (hl1.trans hc1)
  obtain ⟨e, f, rfl⟩ := list_two L2 (hl2.trans hc2)
  have hid := sp_id a b c d e f (by simpa using hnd)
  have hnd' := hnd
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil] at hnd'
  have hbd : b ≠ d := by grind
  have hef : e ≠ f := by grind
  have had : a ≠ d := by grind
  have hbc : b ≠ c := by grind
  have hsub : ∀ x y, x ≠ y → (x ∈ [a, b, c, d] ++ [e, f]) → (y ∈ [a, b, c, d] ++ [e, f]) →
      (swap x y).support ≤ (c1 * c2).support := by
    intro x y hxy hx hy z hz
    rw [support_swap hxy] at hz
    rw [mem_support]
    apply hmv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

  refine ⟨swap b d * swap e f, swap a d * swap b c, ?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
  · rw [hL1, hL2]; simpa using hid
  · rw [Perm.Disjoint.cycleType_mul (disj_swap (by grind) (by grind) (by grind) (by grind)),
      Perm.Disjoint.cycleType_mul (disj_swap (by grind) (by grind) (by grind) (by grind)),
      cycleType_swap' hbd, cycleType_swap' hef, cycleType_swap' had, cycleType_swap' hbc]
  · exact (support_mul_le _ _).trans (sup_le (hsub b d hbd (by simp) (by simp))
      (hsub e f hef (by simp) (by simp)))
  · exact (support_mul_le _ _).trans (sup_le (hsub a d had (by simp) (by simp))
      (hsub b c hbc (by simp) (by simp)))
  · rw [map_mul, sign_swap hbd, sign_swap hef]; rfl
  · rw [Perm.Disjoint.cycleType_mul (disj_swap (by grind) (by grind) (by grind) (by grind)),
      cycleType_swap' hbd]
    exact ⟨2, by simp, ⟨1, rfl⟩⟩

end CFSG.LeanEval.Ore.Alt
