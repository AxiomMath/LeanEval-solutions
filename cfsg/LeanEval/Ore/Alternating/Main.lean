module

public import LeanEval.Ore.Alternating.Pieces

/-!
# Ore's conjecture for `Aₙ`: assembly

Induction on the support size peeling off cycles, gluing the pieces of `Alt.Pieces`, yielding
`Alt.perm_mem_comm`: for `|α| ≥ 5` every element of `alternatingGroup α` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.Alt

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Weakening a `Fac`: change the sign by an equality and the flag by an implication. -/
theorem Fac.of_imp {g : Perm α} {s s' : ℤˣ} {e e' : Prop} (h : Fac g s e) (hs : s = s')
    (he : e' → e) : Fac g s' e' := by
  obtain ⟨P, Q, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨P, Q, h1, h2, h3, h4, hs ▸ h5, fun h => h6 (he h)⟩

/-- Peeling off a cycle: if `c` is a cycle factor of `g`, then `c` is a cycle, disjoint from `g c⁻¹`, and `g = c * (g c⁻¹)`. -/
theorem peel {g c : Perm α} (hc : c ∈ g.cycleFactorsFinset) :
    c.IsCycle ∧ Disjoint c (g * c⁻¹) ∧ g = c * (g * c⁻¹) := by
  have hd : Disjoint c (g * c⁻¹) := (disjoint_mul_inv_of_mem_cycleFactorsFinset hc).symm
  refine ⟨(mem_cycleFactorsFinset_iff.1 hc).1, hd, ?_⟩
  rw [hd.commute.eq]; group

/-- A cycle of odd support size is an even permutation. -/
theorem sign_cycle_odd {c : Perm α} (hc : c.IsCycle) (h : Odd c.support.card) : sign c = 1 := by
  rw [hc.sign, h.neg_one_pow]; simp

/-- A cycle of even support size is an odd permutation. -/
theorem sign_cycle_even {c : Perm α} (hc : c.IsCycle) (h : Even c.support.card) :
    sign c = -1 := by
  rw [hc.sign, h.neg_one_pow]

/-- An odd permutation has a cycle factor of even length. -/
theorem exists_even_cycle {g : Perm α} (hg : sign g = -1) :
    ∃ d ∈ g.cycleFactorsFinset, Even d.support.card := by
  by_contra hcon
  push Not at hcon
  have key : ∀ s : Multiset ℕ, (∀ n ∈ s, Odd n) → Even (s.sum + Multiset.card s) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      have ha : Odd a := h a (Multiset.mem_cons_self a s)
      have := ih (fun n hn => h n (Multiset.mem_cons_of_mem hn))
      simp only [Multiset.sum_cons, Multiset.card_cons]
      obtain ⟨k, hk⟩ := ha
      obtain ⟨m, hm⟩ := this
      exact ⟨k + 1 + m, by omega⟩
  have hodd : ∀ n ∈ g.cycleType, Odd n := by
    intro n hn
    rw [cycleType_def, Multiset.mem_map] at hn
    obtain ⟨d, hd, rfl⟩ := hn
    exact Nat.not_even_iff_odd.1 (hcon d hd)
  have := key _ hodd
  rw [sign_of_cycleType, this.neg_one_pow] at hg
  exact absurd hg (by decide)

/-- Inductive step: peeling a factor `π` off `g` with `g = π * g'` disjoint, a `Fac` of `g'` and one of `π` give one of `g`. -/
theorem finish_step {g π g' : Perm α} (hg : g = π * g') (hd : Disjoint π g')
    (hπ : Av π ∧ Fac π (-1) True) (h' : g' = 1 ∨ (Av g' ∧ Fac g' (-1) True) ∨ Fac g' 1 True) :
    (Av g ∧ Fac g (-1) True) ∨ Fac g 1 True := by
  subst hg
  rcases h' with rfl | h | h
  · left; simpa using hπ
  · right
    exact (Fac.glue hπ.2 h.2 hd).of_imp (by decide) (fun _ => Or.inl trivial)
  · right
    exact (Fac.glue hπ.1.toFac h hd).of_imp (by decide) (fun _ => Or.inr trivial)

/-- Two disjoint cycles of even lengths `2i ≤ 2j` (with `i ≥ 1`) have product satisfying `Av` and an odd `Fac`. -/
theorem pair_piece' {c1 c2 : Perm α} (h1 : c1.IsCycle) (h2 : c2.IsCycle) (hd : Disjoint c1 c2)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hc1 : c1.support.card = 2 * i)
    (hc2 : c2.support.card = 2 * j) : Av (c1 * c2) ∧ Fac (c1 * c2) (-1) True := by
  by_cases hne : i = 1 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := hne
    obtain ⟨l1, u, v, l2, hCore, -⟩ := pair_core h1 h2 hd hi hij hc1 hc2
    refine ⟨?_, hCore.bv⟩
    rw [Perm.Disjoint.commute hd |>.eq]
    exact pair_special h2 h1 hd.symm (by omega) (by omega)
  · exact pair_piece h1 h2 hd hi hij hc1 hc2 hne

/-- Main induction on the support size: an even permutation is trivial, or satisfies `Av` and has an odd-sign `Fac`, or has an even-sign `Fac` containing an even cycle. -/
theorem main_ind : ∀ (n : ℕ) (g : Perm α), g.support.card ≤ n → sign g = 1 →
    g = 1 ∨ (Av g ∧ Fac g (-1) True) ∨ Fac g 1 True := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hn hsg
    by_cases hg1 : g = 1
    · exact Or.inl hg1
    right
    obtain ⟨c, hc⟩ : g.cycleFactorsFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, cycleFactorsFinset_eq_empty_iff]
      exact hg1
    obtain ⟨hcyc, hdis, hgc⟩ := peel hc
    have hc2 : 2 ≤ c.support.card := hcyc.two_le_card_support
    set g1 := g * c⁻¹ with hg1def
    have hsupp : g.support = c.support ∪ g1.support := by
      conv_lhs => rw [hgc]
      exact Perm.Disjoint.support_mul hdis
    have hcard : g.support.card = c.support.card + g1.support.card := by
      rw [hsupp, Finset.card_union_of_disjoint (Perm.disjoint_iff_disjoint_support.1 hdis)]
    rcases Nat.even_or_odd c.support.card with hev | hod
    · -- even cycle: pair with another even cycle of g1
      have hsc : sign c = -1 := sign_cycle_even hcyc hev
      have hs1 : sign g1 = -1 := by
        have h0 : sign g = sign c * sign g1 := by rw [← map_mul, ← hgc]
        calc sign g1 = sign c * (sign c * sign g1) := by
              rw [← mul_assoc, Int.units_mul_self, one_mul]
          _ = -1 := by rw [← h0, hsg, hsc]; rfl
      obtain ⟨d, hd, hdev⟩ := exists_even_cycle hs1
      obtain ⟨hdcyc, hddis, hgd⟩ := peel hd
      have hd2 : 2 ≤ d.support.card := hdcyc.two_le_card_support
      set g2 := g1 * d⁻¹ with hg2def
      have hsupp1 : g1.support = d.support ∪ g2.support := by
        conv_lhs => rw [hgd]
        exact Perm.Disjoint.support_mul hddis
      have hcard1 : g1.support.card = d.support.card + g2.support.card := by
        rw [hsupp1, Finset.card_union_of_disjoint (Perm.disjoint_iff_disjoint_support.1 hddis)]
      have hcg1 := Perm.disjoint_iff_disjoint_support.1 hdis
      have hcd : Disjoint c d := Perm.disjoint_iff_disjoint_support.2
        (Finset.disjoint_of_subset_right (by rw [hsupp1]; exact Finset.subset_union_left) hcg1)
      have hcg2 : Disjoint c g2 := Perm.disjoint_iff_disjoint_support.2
        (Finset.disjoint_of_subset_right (by rw [hsupp1]; exact Finset.subset_union_right) hcg1)
      have hsg2 : sign g2 = 1 := by
        have h0 : sign g1 = sign d * sign g2 := by rw [← map_mul, ← hgd]
        have hsd := sign_cycle_even hdcyc hdev
        calc sign g2 = sign d * (sign d * sign g2) := by
              rw [← mul_assoc, Int.units_mul_self, one_mul]
          _ = 1 := by rw [← h0, hs1, hsd]; rfl
      have hg2eq : g = (c * d) * g2 := by rw [mul_assoc, ← hgd, ← hgc]
      have hdisp : Disjoint (c * d) g2 := Perm.Disjoint.mul_left hcg2 hddis
      -- the pair piece
      have hpair : Av (c * d) ∧ Fac (c * d) (-1) True := by
        obtain ⟨i, hi⟩ := hev
        obtain ⟨j, hj⟩ := hdev
        rcases le_total i j with hij | hij
        · exact pair_piece' hcyc hdcyc hcd (i := i) (j := j) (by have := hc2; omega) hij
            (by omega) (by omega)
        · rw [hcd.commute.eq]
          exact pair_piece' hdcyc hcyc hcd.symm (i := j) (j := i) (by have := hd2; omega) hij
            (by omega) (by omega)
      have hlt : g2.support.card < n := by omega
      exact finish_step hg2eq hdisp hpair (ih _ hlt g2 le_rfl hsg2)
    · have hsg1 : sign g1 = 1 := by
        have h0 : sign g = sign c * sign g1 := by rw [← map_mul, ← hgc]
        calc sign g1 = sign c * (sign c * sign g1) := by
              rw [← mul_assoc, Int.units_mul_self, one_mul]
          _ = 1 := by rw [← h0, hsg, sign_cycle_odd hcyc hod]; rfl
      obtain ⟨i, hi⟩ := hod
      have hpc := odd_cycle_piece hcyc (i := i) (by omega) hi
      have hlt : g1.support.card < n := by omega
      exact finish_step hgc hdis hpc (ih _ hlt g1 le_rfl hsg1)

/-- A permutation with an even-length cycle commutes with some odd permutation. -/
theorem odd_commute_of_even_cycle {P : Perm α} (hev : ∃ n ∈ P.cycleType, Even n) :
    ∃ z : Perm α, sign z = -1 ∧ Commute z P := by
  obtain ⟨n, hn, hne⟩ := hev
  rw [cycleType_def, Multiset.mem_map] at hn
  obtain ⟨d, hd, rfl⟩ := hn
  obtain ⟨hcyc, hdis, hgc⟩ := peel hd
  refine ⟨d, sign_cycle_even hcyc hne, ?_⟩
  conv_rhs => rw [hgc]
  exact Commute.mul_right (Commute.refl d) hdis.commute

/-- A permutation whose support leaves at least two points free commutes with an odd permutation (a transposition of free points). -/
theorem odd_commute_of_room {P : Perm α} (h : P.support.card + 2 ≤ Fintype.card α) :
    ∃ z : Perm α, sign z = -1 ∧ Commute z P := by
  have hc : 1 < (Finset.univ \ P.support).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hc
  refine ⟨swap x y, sign_swap hxy, ?_⟩
  have hx' : x ∉ P.support := by simpa using hx
  have hy' : y ∉ P.support := by simpa using hy
  have hdis : Disjoint (swap x y) P := by
    refine Perm.disjoint_iff_disjoint_support.2 ?_
    rw [support_swap hxy]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hx', hy'⟩
  exact hdis.commute

/-- For `|α| ≥ 5`, every element of `alternatingGroup α` is a commutator in `alternatingGroup α` (Ore 1951). -/
theorem perm_mem_comm (h5 : 5 ≤ Fintype.card α) {g : Perm α} (hg : g ∈ alternatingGroup α) :
    (⟨g, hg⟩ : alternatingGroup α) ∈ commutatorSet (alternatingGroup α) := by
  have hsg : sign g = 1 := mem_alternatingGroup.1 hg
  have key : ∀ P Q : Perm α, g = P * Q → P.cycleType = Q.cycleType → sign P = 1 →
      (∃ z : Perm α, sign z = -1 ∧ Commute z P) →
      (⟨g, hg⟩ : alternatingGroup α) ∈ commutatorSet (alternatingGroup α) := by
    intro P Q hPQ hct hsP hz
    subst hPQ
    exact mem_alt_comm hct hsP hz hg
  rcases main_ind _ g le_rfl hsg with rfl | ⟨hav, -⟩ | ⟨P, Q, h1, h2, h3, h4, h5', h6⟩
  · exact one_mem_commutatorSet _
  · obtain ⟨P, Q, h1, h2, h3, h4, h5', h6⟩ := hav
    refine key P Q h1 h2 h5' ?_
    rcases h6 with h6 | h6
    · exact odd_commute_of_even_cycle h6
    · refine odd_commute_of_room ?_
      have : g.support.card ≤ Fintype.card α := Finset.card_le_univ _
      omega
  · exact key P Q h1 h2 h5' (odd_commute_of_even_cycle (h6 trivial))

end CFSG.LeanEval.Ore.Alt
