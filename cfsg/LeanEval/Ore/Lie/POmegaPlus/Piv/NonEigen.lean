module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.Trans

/-!
# A non-scalar `h ∈ GL` has an isotropic non-eigenvector
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Pair index of a coordinate. -/
@[expose] def pidx : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1)
  | .inl i => i
  | .inr i => i

theorem quad_single_add (a b : Fin (n + 1) ⊕ Fin (n + 1)) (hab : pidx a ≠ pidx b) :
    StatedQuadPlus (n + 1) K ((Pi.single a 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) + Pi.single b 1) = 0 := by
  rw [quad_add_Bp]
  have h1 : StatedQuadPlus (n + 1) K (Pi.single a 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = 0 := by
    rcases a with i | i
    · exact quad_single_inl i
    · exact quad_single_inr i
  have h2 : StatedQuadPlus (n + 1) K (Pi.single b 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = 0 := by
    rcases b with i | i
    · exact quad_single_inl i
    · exact quad_single_inr i
  have h3 : Bp (Pi.single a 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) (Pi.single b 1) = 0 := by
    rcases b with j | j
    · rw [Bp_single_inl]
      rcases a with i | i
      · simp [Pi.single_apply]
      · have : i ≠ j := hab
        simp [Pi.single_apply, Ne.symm this]
    · rw [Bp_single_inr]
      rcases a with i | i
      · have : i ≠ j := hab
        simp [Pi.single_apply, Ne.symm this]
      · simp [Pi.single_apply]
  rw [h1, h2, h3]; ring

theorem eigen_unique (h : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hall : ∀ u, StatedQuadPlus (n + 1) K u = 0 → u ≠ 0 → ∃ c : K, h *ᵥ u = c • u)
    (hn : 1 ≤ n) :
    ∃ l : K, ∀ a, h *ᵥ (Pi.single a 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = l • Pi.single a 1 := by
  have hb : ∀ a : Fin (n + 1) ⊕ Fin (n + 1), ∃ c : K, h *ᵥ (Pi.single a 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) =
      c • Pi.single a 1 := by
    intro a
    refine hall _ ?_ ?_
    · rcases a with i | i
      · exact quad_single_inl i
      · exact quad_single_inr i
    · intro h0
      have := congrFun h0 a
      simp at this
  choose c hc using hb
  -- different pairs have equal eigenvalues
  have key : ∀ a b : Fin (n + 1) ⊕ Fin (n + 1), pidx a ≠ pidx b → c a = c b := by
    intro a b hab
    obtain ⟨d, hd⟩ := hall _ (quad_single_add a b hab) (by
      intro h0
      have := congrFun h0 a
      have hba : b ≠ a := fun e => hab (by rw [e])
      simp [Pi.single_apply, hba] at this)
    have e1 : h *ᵥ ((Pi.single a 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) + Pi.single b 1) =
        c a • Pi.single a 1 + c b • Pi.single b 1 := by
      rw [Matrix.mulVec_add, hc a, hc b]
    rw [e1] at hd
    have hba : b ≠ a := fun e => hab (by rw [e])
    have ha := congrFun hd a
    have hb' := congrFun hd b
    simp [Pi.single_apply, hba, Ne.symm hba] at ha hb'
    rw [ha, ← hb']
  -- every coordinate has a partner in a different pair
  have exists_other : ∀ a : Fin (n + 1) ⊕ Fin (n + 1), ∃ b, pidx a ≠ pidx b := by
    intro a
    by_cases h0 : pidx a = 0
    · refine ⟨.inl 1, ?_⟩
      have h1 : (1 : Fin (n + 1)) ≠ 0 := by
        intro e
        have := congrArg Fin.val e
        simp at this; omega
      rw [h0]
      exact h1.symm
    · exact ⟨.inl 0, by simpa [pidx] using h0⟩
  refine ⟨c (.inl 0), fun a => ?_⟩
  rw [hc a]
  congr 1
  by_cases ha : pidx a = 0
  · -- a in pair 0; use b = inl 1
    have h1 : (1 : Fin (n + 1)) ≠ 0 := by
      intro e
      have := congrArg Fin.val e
      simp at this; omega
    have hab : pidx a ≠ pidx (.inl 1 : Fin (n + 1) ⊕ Fin (n + 1)) := by
      rw [ha]; exact h1.symm
    have h2 : pidx (.inl 0 : Fin (n + 1) ⊕ Fin (n + 1)) ≠ pidx (.inl 1 : Fin (n + 1) ⊕ Fin (n + 1)) :=
      h1.symm
    rw [key a _ hab, key _ _ h2]
  · exact key a (.inl 0) (by simpa [pidx] using ha)

theorem exists_nonEigen (hn : 1 ≤ n) (h : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hh : h ∉ StatedScalars (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    ∃ u : Fin (n + 1) ⊕ Fin (n + 1) → K, StatedQuadPlus (n + 1) K u = 0 ∧ u ≠ 0 ∧
      ∀ c : K, (h : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ u ≠ c • u := by
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hl⟩ := eigen_unique (h : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (fun u hu hu0 => hcon u hu hu0) hn
  have hl0 : l ≠ 0 := by
    rintro rfl
    have h1 := hl (.inl 0)
    rw [zero_smul] at h1
    have h2 : ((h⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ
        ((h : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ
        (Pi.single (Sum.inl 0 : Fin (n + 1) ⊕ Fin (n + 1)) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K)) =
        Pi.single (Sum.inl 0 : Fin (n + 1) ⊕ Fin (n + 1)) 1 := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [h1, Matrix.mulVec_zero] at h2
    have := congrFun h2 (Sum.inl 0)
    simp at this
  apply hh
  refine ⟨Units.mk0 l hl0, Units.ext (Matrix.ext_of_mulVec_single fun k => ?_)⟩
  rw [Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0, hl k]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end CFSG.LeanEval.Ore.Piv
