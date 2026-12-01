module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import LeanEval.Ore.Sporadic.ClassPartition

/-!
# Lower bound for `|g^G ∩ K|` from listed `K`-classes (generic)

If `k_j ∈ K` (`j ∈ J`) are pairwise non-`K`-conjugate and each `f k_j` is `G`-conjugate to `g`, then
`∑_{j ∈ J} |K| / |C_K(k_j)| ≤ #{x ∈ K : f x ∼_G g}`, where `|C_K(k_j)| = c_j`.
-/

public section

namespace CFSG.LeanEval.Ore.LyA11

variable {K G ι : Type*} [Group K] [Group G] [Finite K]

theorem sum_class_sizes_le (f : K →* G) (g : G) (J : Finset ι) (k : ι → K)
    (hk : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ IsConj (k i) (k j))
    (hconj : ∀ j ∈ J, IsConj g (f (k j))) (c : ι → ℕ)
    (hc : ∀ j ∈ J, Nat.card (Subgroup.centralizer ({k j} : Set K)) = c j) :
    ∑ j ∈ J, Nat.card K / c j ≤ Nat.card {x : K // IsConj g (f x)} := by
  classical
  have : Fintype K := Fintype.ofFinite K
  -- class sizes
  have hsize : ∀ j ∈ J, Nat.card {y : K // IsConj (k j) y} = Nat.card K / c j := by
    intro j hj
    have h := card_class_mul (k j)
    have hc' : Nat.card {g : K // g * k j = k j * g} = c j := by
      rw [← hc j hj]
      exact Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => g ∈ Subgroup.centralizer
        ({k j} : Set K)) (fun g => by rw [Subgroup.mem_centralizer_singleton_iff]))
    rw [hc'] at h
    have hpos : c j ≠ 0 := by
      rw [← hc j hj]; exact Nat.card_pos.ne'

    exact Nat.eq_div_of_mul_eq_left hpos h
  -- disjoint union
  let cl : ι → Finset K := fun j => Finset.univ.filter fun y => IsConj (k j) y
  have hcl : ∀ j ∈ J, (cl j).card = Nat.card K / c j := by
    intro j hj
    rw [← hsize j hj, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (cl i) (cl j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    exact hk i hi j hj hij (hy.trans hy'.symm)
  have hsub : J.biUnion cl ⊆ Finset.univ.filter fun x => IsConj g (f x) := by
    intro y hy
    simp only [Finset.mem_biUnion] at hy
    obtain ⟨j, hj, hy⟩ := hy
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : IsConj (f (k j)) (f y) := by
      obtain ⟨c0, hc0⟩ := isConj_iff.1 hy
      exact isConj_iff.2 ⟨f c0, by rw [← hc0, map_mul, map_mul, map_inv]⟩
    exact (hconj j hj).trans h2
  have := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at this
  rw [Finset.sum_congr rfl hcl] at this
  have e : Nat.card {x : K // IsConj g (f x)} =
      (Finset.univ.filter fun x => IsConj g (f x)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e]
  exact this

end CFSG.LeanEval.Ore.LyA11
