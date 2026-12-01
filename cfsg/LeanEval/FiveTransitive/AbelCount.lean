module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Pointwise

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.AbelCount

open MulAction

variable {A : Type} [CommGroup A] {Ω : Type} [MulAction A Ω] [Finite A] [Finite Ω]

theorem stab_eq_of_mem_orbit {y z : Ω} (h : z ∈ orbit A y) : stabilizer A z = stabilizer A y := by
  obtain ⟨a, rfl⟩ := h
  ext x
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  constructor
  · intro hx
    have : a • (x • y) = a • y := by rw [smul_comm, hx]
    -- x • a • y = a • y
    have h2 : x • a • y = a • y := hx
    rw [smul_comm] at h2
    exact (MulAction.injective a) h2
  · intro hx
    rw [smul_comm, hx]

/-- Points with pairwise distinct stabilisers lie in pairwise disjoint orbits; the union has
`|I| · (|A|/s)` points when each stabiliser has `s` elements. -/
theorem card_union_orbits {I : Type} [Finite I] (p : I → Ω)
    (hp : Function.Injective fun i => stabilizer A (p i))
    (s : ℕ) (hs : ∀ i, Nat.card (stabilizer A (p i)) = s) :
    Nat.card I * (Nat.card A / s) ≤ (⋃ i, orbit A (p i)).ncard := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  letI : Fintype Ω := Fintype.ofFinite Ω
  have hsize : ∀ i, (orbit A (p i)).ncard = Nat.card A / s := by
    intro i
    have h := Subgroup.index_mul_card (stabilizer A (p i))
    rw [hs i, MulAction.index_stabilizer] at h
    have hpos : 0 < s := by rw [← hs i]; exact Nat.card_pos
    rw [← h, Nat.mul_div_cancel _ hpos]
  have hdisj : ∀ i j, i ≠ j → Disjoint (orbit A (p i)) (orbit A (p j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    apply hij
    apply hp
    exact (stab_eq_of_mem_orbit hzi).symm.trans (stab_eq_of_mem_orbit hzj)
  let F : I → Finset Ω := fun i => (orbit A (p i)).toFinset
  have hU : (⋃ i, orbit A (p i)) = ↑(Finset.univ.biUnion F) := by
    ext z; simp [F]
  rw [hU, Set.ncard_coe_finset, Finset.card_biUnion]
  · rw [Finset.sum_const_nat (m := Nat.card A / s)]
    · simp
    · intro i _
      simp only [F]
      rw [← Set.ncard_eq_toFinset_card', hsize i]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzi hzj
    simp only [F, Set.mem_toFinset] at hzi hzj
    exact Set.disjoint_left.1 (hdisj i j hij) hzi hzj

end CFSG.Applications.LeanEval.FiveTransitive.AbelCount
