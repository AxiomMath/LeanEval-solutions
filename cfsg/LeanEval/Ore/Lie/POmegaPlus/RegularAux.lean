module

public import LeanEval.Ore.Lie.POmegaPlus.Triangular

/-!
# Auxiliary lemmas for the regular torus element of `Ω⁺_{2n}(K)`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

variable {n : ℕ} {K : Type} [Field K]

/-- The two members of a hyperbolic pair. -/
def Paired (a b : Fin n ⊕ Fin n) : Prop :=
  ∃ i, (a = .inl i ∧ b = .inr i) ∨ (a = .inr i ∧ b = .inl i)

theorem not_paired_inl_inl (i j : Fin n) : ¬ Paired (.inl i : Fin n ⊕ Fin n) (.inl j) := by
  rintro ⟨k, h | h⟩ <;> simp at h

theorem not_paired_inr_inr (i j : Fin n) : ¬ Paired (.inr i : Fin n ⊕ Fin n) (.inr j) := by
  rintro ⟨k, h | h⟩ <;> simp at h

theorem paired_inl_inr (i j : Fin n) : Paired (.inl i : Fin n ⊕ Fin n) (.inr j) ↔ i = j := by
  constructor
  · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · simp at h1 h2; exact h1.trans h2.symm
    · simp at h1
  · rintro rfl; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

theorem paired_inr_inl (i j : Fin n) : Paired (.inr i : Fin n ⊕ Fin n) (.inl j) ↔ i = j := by
  constructor
  · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · simp at h1
    · simp at h1 h2; exact h1.trans h2.symm
  · rintro rfl; exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩

theorem mulVec_single_one {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (j : ι) :
    A.mulVec (Pi.single j 1) = fun a => A a j := by
  ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem quadPlus_single (j : Fin n ⊕ Fin n) : StatedQuadPlus n K (Pi.single j 1) = 0 := by
  rw [quadPlus_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases j with j | j <;> simp [Pi.single_apply]

/-- A matrix preserving the quadratic form, with `1` on the diagonal and zeros off the diagonal
outside the hyperbolic pairs, is the identity. -/
theorem eq_one_of_isom (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (hQ : ∀ v, StatedQuadPlus n K (A.mulVec v) = StatedQuadPlus n K v)
    (hd : ∀ i, A i i = 1) (h0 : ∀ a b, a ≠ b → ¬ Paired a b → A a b = 0) : A = 1 := by
  have hp1 : ∀ i, A (.inl i) (.inr i) = 0 := by
    intro i
    have h := hQ (Pi.single (.inr i) 1)
    rw [quadPlus_single, mulVec_single_one, quadPlus_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [hd] using h
    · intro k _ hk
      rw [h0 _ _ (by simp) (by rw [paired_inl_inr]; exact hk), zero_mul]
    · simp
  have hp2 : ∀ i, A (.inr i) (.inl i) = 0 := by
    intro i
    have h := hQ (Pi.single (.inl i) 1)
    rw [quadPlus_single, mulVec_single_one, quadPlus_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [hd] using h
    · intro k _ hk
      rw [h0 _ _ (by simpa using hk) (not_paired_inl_inl _ _), zero_mul]
    · simp
  ext a b
  rw [Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp [hd]
  · rw [if_neg hab]
    by_cases hp : Paired a b
    · obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hp
      · exact hp1 i
      · exact hp2 i
    · exact h0 a b hab hp

end CFSG.LeanEval.Ore
