module

public import LeanEval.Ore.Lie.GaussAbstract.Step
public import LeanEval.Ore.Lie.GaussAbstract.Avoid
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Base case of H2′, abstractly: a non-degenerate index is fixed by one `x_j`-step
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

variable {G : Type*} [Group G] {n : ℕ} {A : Fin n → Type} [∀ j, Field (A j)]
  {C : GaussCore G n A}

/-- The `x_j(s)`-conjugate of a cell element is a cell element whose `j`-th coordinate is
`ε' s/(1+sc) + b - s`. -/
theorem nondeg_fix [∀ j, Finite (A j)] (j : Fin n) (h4 : 3 < Nat.card (A j))
    {V T U n' q : G} {c b : A j} (hT : T ∈ C.Tor) (hn : n' ∈ C.NegRad j)
    (hV : V = C.y j c * n') (hq : q ∈ C.Rad j) (hU : U = q * C.x j b)
    (ε' : (A j)ˣ) (hε' : ∀ x, T⁻¹ * C.x j x * T⁻¹⁻¹ = C.x j ((ε' : A j) * x))
    (hnd : ¬ (b = 0 ∧ c = 0 ∧ (ε' : A j) = 1)) (hPos : U ∈ C.Pos) :
    ∃ kk : G, ∃ V' T' U' : G, kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ C.Neg ∧
      T' ∈ C.Tor ∧ U' ∈ C.Pos ∧ ∃ b' : A j, b' ≠ 0 ∧ C.Coord j U' b' := by
  classical
  by_cases hb : b ≠ 0
  · refine ⟨1, V, T, U, by group, ?_, hT, hPos, b, hb, q, hq, hU⟩
    rw [hV]
    exact Subgroup.mul_mem _ (C.y_mem_neg j c) (C.negrad_le_neg j hn)
  push Not at hb
  subst hb
  -- bad parameters: 0, -1/c, (ε'-1)/c
  set S : Finset (A j) := {0, -(c⁻¹), ((ε' : A j) - 1) * c⁻¹} with hS
  have hSc : S.card < Nat.card (A j) := by
    have : S.card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨s, hs⟩ := exists_notMem_finset S hSc
  have hs0 : s ≠ 0 := fun e => hs (by simp [hS, e])
  have hsc1 : c ≠ 0 → s ≠ -(c⁻¹) := fun _ e => hs (by simp [hS, e])
  have hsc2 : c ≠ 0 → s ≠ ((ε' : A j) - 1) * c⁻¹ := fun _ e => hs (by simp [hS, e])
  have hν : 1 + s * c ≠ 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · intro e
      apply hsc1 hc
      have : s * c = -1 := by linear_combination e
      rw [eq_neg_iff_add_eq_zero]
      field_simp
      linear_combination e
  obtain ⟨n'', hn'', hstep⟩ := stepX j hT hn hV hν ε' hε' (U := U)
  refine ⟨C.x j s, C.y j (c / (1 + s * c)) * n'', _, _, by rw [← GaussCore.x_neg]; exact hstep, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (C.y_mem_neg j _) (C.negrad_le_neg j hn'')
  · exact Subgroup.mul_mem _ hT (C.tor_mem_tor j _)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (C.x_mem_pos j _) hPos) (C.x_mem_pos j _)
  · -- coordinate
    set e := (ε' : A j) * (s / (1 + s * c)) with he
    refine ⟨e + -s, ?_, ?_⟩
    · intro h0
      have h0' : e - s = 0 := by linear_combination h0
      by_cases hc : c = 0
      · have hε : (ε' : A j) ≠ 1 := fun h => hnd ⟨rfl, hc, h⟩
        apply hε
        subst hc
        have : (ε' : A j) * s - s = 0 := by
          simpa [he] using h0'
        have h2 : ((ε' : A j) - 1) * s = 0 := by linear_combination this
        rcases mul_eq_zero.1 h2 with h | h
        · linear_combination h
        · exact absurd h hs0
      · apply hsc2 hc
        have h3 : e * (1 + s * c) = (ε' : A j) * s := by
          simp only [he]; field_simp
        have : (ε' : A j) * s - s * (1 + s * c) = 0 := by
          have : (e - s) * (1 + s * c) = 0 := by rw [h0']; ring
          linear_combination this - h3
        have h5 : s * ((ε' : A j) - 1 - s * c) = 0 := by linear_combination this
        rcases mul_eq_zero.1 h5 with h | h
        · exact absurd h hs0
        · rw [eq_mul_inv_iff_mul_eq₀ hc]
          linear_combination -h
    · refine ⟨C.x j e * q * (C.x j e)⁻¹, C.conj_rad j (C.x_mem_levi j e) hq, ?_⟩
      rw [hU, C.x_zero, C.x_add, GaussCore.x_neg]
      group

end CFSG.LeanEval.Ore.GaussAbstract
