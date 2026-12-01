module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitHiAux

/-!
`n = 4`, `rank (A - 1) ≥ 3`: choice of `u` once `l` is fixed.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

open scoped Classical in
theorem exists_u3 (hK : Fintype.card K = 3) {n : ℕ} (hn : 4 ≤ n) (M : Matrix (Fin n) (Fin n) K)
    (r0 l : Fin n → K)
    (hind : ∀ s0 s1 s2 : K, s0 • r0 + s1 • l + s2 • (l ᵥ* M) = 0 → s0 = 0 ∧ s1 = 0 ∧ s2 = 0)
    (hρ : 3 ≤ M.rank) :
    ∃ u : Fin n → K, r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ u = 1 ∧ (l ᵥ* M) ⬝ᵥ u = 0 ∧ M *ᵥ u ≠ 0 := by
  by_contra hno0
  have hno : ∀ u : Fin n → K, u ⬝ᵥ r0 = 1 → u ⬝ᵥ l = 1 → u ⬝ᵥ (l ᵥ* M) = 0 → M *ᵥ u = 0 := by
    intro u h1 h2 h3
    by_contra h
    rw [dotProduct_comm] at h1 h2 h3
    exact hno0 ⟨u, h1, h2, h3, h⟩
  obtain ⟨x0, hx0⟩ : ∃ x : Fin n → K, ∀ i, x ⬝ᵥ ![r0, l, l ᵥ* M] i = ![1, 1, 0] i := by
    apply exists_dot_eq
    intro s hs
    have hs' : s 0 • r0 + s 1 • l + s 2 • (l ᵥ* M) = 0 := by simpa [Fin.sum_univ_three] using hs
    obtain ⟨h0, h1, h2⟩ := hind _ _ _ hs'
    simp [Fin.sum_univ_three, h0, h1, h2]
  have hcard := card_solset_ge3 hK ![r0, l, l ᵥ* M] ![1, 1, 0] x0 hx0
  have hsub : (Finset.univ.filter fun x : Fin n → K => ∀ i, x ⬝ᵥ ![r0, l, l ᵥ* M] i = ![1, 1, 0] i) ⊆
      (Finset.univ.filter fun x : Fin n → K => x ∈ LinearMap.ker M.mulVecLin ∧ l ⬝ᵥ x = 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have h1 : x ⬝ᵥ r0 = 1 := by simpa using hx 0
    have h2 : x ⬝ᵥ l = 1 := by simpa using hx 1
    have h3 : x ⬝ᵥ (l ᵥ* M) = 0 := by simpa using hx 2
    refine ⟨?_, by rw [dotProduct_comm]; exact h2⟩
    simpa using hno x h1 h2 h3
  have h1 := Finset.card_le_card hsub
  have h2 := third_card hK (LinearMap.ker M.mulVecLin) l
  have h3 := finrank_ker_mulVec M
  have h4 : 3 ^ finrank K (LinearMap.ker M.mulVecLin) ≤ 3 ^ (n - 3) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e : m + 4 - 3 = m + 1 := by omega
  have e2 : m + 4 - 3 = m + 1 := e
  rw [e, pow_succ] at h4
  rw [e, pow_succ] at hcard
  have := Nat.one_le_pow m 3 (by norm_num)
  omega

end CFSG.LeanEval.Ore.F3
