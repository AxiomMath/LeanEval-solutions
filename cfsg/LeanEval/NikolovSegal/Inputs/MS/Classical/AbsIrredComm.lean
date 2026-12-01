module

public import Mathlib

/-!
# Linear independence of the coset representatives of a matrix group with abelian quotient

Let `S` be a set of invertible matrices and `M i` invertible matrices such that every `h ∈ S`
*commutes with `M i` up to a scalar*, and such that two indices `i, j` are equal as soon as every
`h ∈ S` induces the same scalar on `M i` and on `M j`.  Then the `M i` are linearly independent
(minimal-support argument, no hypothesis on the characteristic).
-/

@[expose] public section

namespace NikolovSegal.MS.PSL

open Matrix

variable {ι m : Type*} {K : Type*} [Field K] [Fintype m] [DecidableEq m]

theorem scalar_unique_of_unit [Nonempty m] {U : Matrix m m K} (hU : IsUnit U) {ζ ζ' : K}
    (h : ζ • U = ζ' • U) : ζ = ζ' := by
  have : (ζ - ζ') • U = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hU.ne_zero

theorem linearIndependent_of_conj_scalar [Fintype ι] [Nonempty m] (M : ι → Matrix m m K)
    (S : Set (Matrix m m K)) (hM : ∀ i, IsUnit (M i)) (hS : ∀ h ∈ S, IsUnit h)
    (hcomm : ∀ h ∈ S, ∀ i, ∃ ζ : K, h * M i = ζ • (M i * h))
    (hsep : ∀ i j, (∀ h ∈ S, ∀ ζ : K, h * M i = ζ • (M i * h) → h * M j = ζ • (M j * h)) →
      i = j) :
    LinearIndependent K M := by
  classical
  rw [Fintype.linearIndependent_iff]
  choose! ζ hζ using hcomm
  have claim : ∀ k : ℕ, ∀ s : Finset ι, s.card ≤ k → ∀ c : ι → K,
      ∑ i ∈ s, c i • M i = 0 → ∀ i ∈ s, c i = 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs c _ i hi
      exact absurd hi (by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hs)])
    | succ k ih =>
      intro s hs c hsum i0 hi0
      by_contra hc0
      have hothers : ∀ i ∈ s.erase i0, c i = 0 := by
        intro i hi
        by_contra hci
        have hi' : i ∈ s := Finset.mem_of_mem_erase hi
        have hcol : ∀ h ∈ S, c i * (ζ h i - ζ h i0) = 0 := by
          intro h hh
          have h1 : ∑ i ∈ s, (c i * ζ h i) • M i = 0 := by
            have e1 : h * ∑ i ∈ s, c i • M i = (∑ i ∈ s, (c i * ζ h i) • M i) * h := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Matrix.mul_smul, hζ h hh i, smul_smul, smul_mul_assoc, mul_comm (c i)]
            rw [hsum, mul_zero] at e1
            exact ((hS h hh).mul_left_eq_zero).1 e1.symm
          have h2 : ∑ i ∈ s.erase i0, (c i * (ζ h i - ζ h i0)) • M i = 0 := by
            rw [Finset.sum_erase _ (by simp)]
            calc ∑ i ∈ s, (c i * (ζ h i - ζ h i0)) • M i
                = ∑ i ∈ s, (c i * ζ h i) • M i - ζ h i0 • ∑ i ∈ s, c i • M i := by
                  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [smul_smul, ← sub_smul]; ring_nf
              _ = 0 := by rw [h1, hsum]; simp
          have hcard : (s.erase i0).card ≤ k := by
            have := Finset.card_erase_of_mem hi0
            omega
          exact ih _ hcard _ h2 i hi
        have hij : i = i0 := by
          refine hsep i i0 fun h hh z hz => ?_
          have hci' := (mul_eq_zero.1 (hcol h hh)).resolve_left hci
          have hz' : z = ζ h i := scalar_unique_of_unit
            ((hM i).mul (hS h hh)) (by rw [← hz, ← hζ h hh i])
          have := hζ h hh i0
          rw [hz', sub_eq_zero.1 hci']
          exact this
        exact (Finset.mem_erase.1 hi).1 hij
      have : ∑ i ∈ s, c i • M i = c i0 • M i0 :=
        Finset.sum_eq_single_of_mem i0 hi0 fun i hi hne => by
          rw [hothers i (Finset.mem_erase.2 ⟨hne, hi⟩), zero_smul]
      rw [this] at hsum
      rcases smul_eq_zero.1 hsum with h | h
      · exact hc0 h
      · exact (hM i0).ne_zero h
  intro c hc i
  exact claim _ Finset.univ le_rfl c hc i (Finset.mem_univ i)

end NikolovSegal.MS.PSL
