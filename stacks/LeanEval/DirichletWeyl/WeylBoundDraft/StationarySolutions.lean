module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

/-- The stationary equations from Petrow–Young (9.7)-(9.8), with denominators cleared. -/
def StationaryPair {K : Type*} [CommRing K] (A B a c : K) : Prop :=
  a ≠ 0 ∧ a + 1 ≠ 0 ∧ c ≠ 0 ∧ c + 1 ≠ 0 ∧ a * c - 1 ≠ 0 ∧
    A * (a * c - 1) = -(B * a * c * (a + 1)) ∧
    A * (a * c - 1) = B * a * c * (c + 1)

instance {K : Type*} [CommRing K] [DecidableEq K] (A B a c : K) :
    Decidable (StationaryPair A B a c) := by
  unfold StationaryPair
  infer_instance

theorem StationaryPair.parameter_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {A B a c : K} (hA : A ≠ 0) (h : StationaryPair A B a c) : B ≠ 0 := by
  intro hB
  have he := h.2.2.2.2.2.1
  rw [hB] at he
  simp only [zero_mul, neg_zero] at he
  exact (mul_ne_zero hA h.2.2.2.2.1) he

theorem StationaryPair.second_eq {K : Type*} [CommRing K] [IsDomain K]
    {A B a c : K} (hA : A ≠ 0) (h : StationaryPair A B a c) : c = -2 - a := by
  have hB := h.parameter_ne_zero hA
  have hs : (B * a * c) * (a + c + 2) = 0 := by
    linear_combination h.2.2.2.2.2.1 - h.2.2.2.2.2.2
  have hz := (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (mul_ne_zero hB h.1) h.2.2.1)
  linear_combination hz

theorem StationaryPair.quadratic {K : Type*} [CommRing K] [IsDomain K]
    {A B a c : K} (hA : A ≠ 0) (h : StationaryPair A B a c) :
    B * a ^ 2 + (2 * B + A) * a + A = 0 := by
  have hc := h.second_eq hA
  have he := h.2.2.2.2.2.1
  rw [hc] at he
  have hz : (a + 1) * (B * a ^ 2 + (2 * B + A) * a + A) = 0 := by
    linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left h.2.1

/-- At most two residue pairs survive the two additive-character sums. -/
theorem card_stationaryPairs_le_two {K : Type*} [CommRing K] [IsDomain K]
    [Fintype K] [DecidableEq K] (A B : K) (hA : A ≠ 0) :
    (Finset.univ.filter (fun ac : K × K => StationaryPair A B ac.1 ac.2)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun ac : K × K => StationaryPair A B ac.1 ac.2)
  by_cases hB : B = 0
  · have hS : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ac hac
      exact ((Finset.mem_filter.mp hac).2.parameter_ne_zero hA) hB
    change S.card ≤ 2
    simp [hS]
  let P : Polynomial K := Polynomial.C B * Polynomial.X ^ 2 +
    Polynomial.C (2 * B + A) * Polynomial.X + Polynomial.C A
  have hP : P ≠ 0 := by
    intro hp
    have hh := congrArg (fun p : Polynomial K => p.coeff 2) hp
    simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hh
    exact hB hh
  have hi : Set.InjOn Prod.fst (↑S : Set (K × K)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2.second_eq hA
    have hy' := (Finset.mem_filter.mp hy).2.second_eq hA
    exact Prod.ext hxy (by rw [hx', hy', hxy])
  have hsub : S.image Prod.fst ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨⟨a,c⟩, hac, rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    have hq := (Finset.mem_filter.mp hac).2.quadratic hA
    simpa [Polynomial.IsRoot, P] using hq
  change S.card ≤ 2
  calc
    S.card = (S.image Prod.fst).card := (Finset.card_image_iff.mpr hi).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 := Polynomial.natDegree_quadratic_le

end DirichletWeylBound
