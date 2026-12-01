module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelBigCell

/-!
# A non-scalar isometry has a conjugate with `C ≠ 0`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- elementary alternating matrix `E_ij - E_ji` -/
@[expose] def altE (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => (if a = i ∧ b = j then 1 else 0) - (if a = j ∧ b = i then 1 else 0)

theorem altE_apply (i j a b : Fin n) :
    (altE i j : Matrix (Fin n) (Fin n) K) a b =
      (if a = i ∧ b = j then 1 else 0) - (if a = j ∧ b = i then 1 else 0) := rfl

theorem altE_alt (i j : Fin n) : Alt (altE i j : Matrix (Fin n) (Fin n) K) := by
  intro y
  simp only [dotProduct, mulVec, altE_apply]
  simp [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ite_and, mul_comm]

theorem altE_mul_apply (i j : Fin n) (A : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    ((altE i j : Matrix (Fin n) (Fin n) K) * A) a b = (if a = i then A j b else 0) - (if a = j then A i b else 0) := by
  simp only [Matrix.mul_apply, altE_apply, sub_mul, Finset.sum_sub_distrib]
  simp [ite_and]

theorem mul_altE_apply (i j : Fin n) (D : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (D * (altE i j : Matrix (Fin n) (Fin n) K)) a b = D a i * (if b = j then 1 else 0) - D a j * (if b = i then 1 else 0) := by
  simp only [Matrix.mul_apply, altE_apply, mul_sub, Finset.sum_sub_distrib]
  simp [ite_and]



theorem exists_third (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
    intro k _
    by_cases h : k = i
    · simp [h]
    · simp [hcon k h]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_two (a := i) (b := j)
  simp at h1
  omega

theorem scalar_of_commute_alt (hn : 3 ≤ n) (A D : Matrix (Fin n) (Fin n) K)
    (h : ∀ T : Matrix (Fin n) (Fin n) K, Alt T → T * A = D * T) :
    ∃ d : K, A = d • (1 : Matrix (Fin n) (Fin n) K) ∧ D = d • (1 : Matrix (Fin n) (Fin n) K) := by
  have hEq : ∀ i j : Fin n, ∀ a b : Fin n,
      ((if a = i then A j b else 0) - (if a = j then A i b else 0)) =
        D a i * (if b = j then 1 else 0) - D a j * (if b = i then 1 else 0) := by
    intro i j a b
    have := congrFun (congrFun (h (altE i j) (altE_alt i j)) a) b
    rwa [altE_mul_apply, mul_altE_apply] at this
  have hDoff : ∀ a i : Fin n, a ≠ i → D a i = 0 := by
    intro a i hai
    obtain ⟨j, hja, hji⟩ := exists_third hn a i
    have := hEq i j a j
    simp [hai, Ne.symm hja, hji] at this
    exact this.symm
  have hA : ∀ i j : Fin n, i ≠ j → ∀ b, A j b = D i i * (if b = j then 1 else 0) := by
    intro i j hij b
    have := hEq i j i b
    rw [hDoff i j hij] at this
    simp [hij] at this
    simpa using this
  have hn0 : 0 < n := by omega
  let o : Fin n := ⟨0, hn0⟩
  have hDdiag : ∀ i : Fin n, D i i = D o o := by
    intro i
    by_cases hi : i = o
    · rw [hi]
    · obtain ⟨j, hjo, hji⟩ := exists_third hn o i
      have h1 := hA o j (Ne.symm hjo) j
      have h2 := hA i j (Ne.symm hji) j
      simp at h1 h2
      rw [← h2, h1]
  refine ⟨D o o, ?_, ?_⟩
  · ext j b
    obtain ⟨i, hij, -⟩ := exists_third hn j j
    rw [hA i j hij b, hDdiag i]
    by_cases hb : b = j
    · subst hb; simp
    · simp [hb, Matrix.one_apply, Ne.symm hb]
  · ext a b
    by_cases hab : a = b
    · subst hab; simp [hDdiag]
    · simp [hab, hDoff a b hab, Matrix.one_apply]



theorem w0_aux : (fromBlocks 0 1 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
    fromBlocks 0 1 1 0 = 1 := by
  simp [fromBlocks_multiply]

/-- the swap `E ↔ F` -/
@[expose] def w0GL : GL (Fin n ⊕ Fin n) K := ⟨fromBlocks 0 1 1 0, fromBlocks 0 1 1 0, w0_aux, w0_aux⟩

theorem w0GL_mem_iso : (w0GL : GL (Fin n ⊕ Fin n) K) ∈ isoGrp (StatedQuadPlus n K) := by
  rw [mem_isoGrp_iff]
  intro v
  show StatedQuadPlus n K ((fromBlocks 0 1 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ v) = _
  exact (iso_fromBlocks_iff (n := n) (K := K) 0 1 1 0).2 (by
    intro x y
    simp [dotProduct_comm]) v

theorem blocks_w0 (g : GL (Fin n ⊕ Fin n) K) :
    toBlocks₂₁ ((w0GL * g * w0GL⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      toBlocks₁₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hM
  have hMb : M = fromBlocks (toBlocks₁₁ M) (toBlocks₁₂ M) (toBlocks₂₁ M) (toBlocks₂₂ M) :=
    (fromBlocks_toBlocks M).symm
  have e : ((w0GL * g * w0GL⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks 0 1 1 0 * M * fromBlocks 0 1 1 0 := rfl
  rw [e]
  conv_lhs => rw [hMb]
  simp [fromBlocks_multiply]

theorem blocks_low (g : GL (Fin n ⊕ Fin n) K) (T : Matrix (Fin n) (Fin n) K) :
    toBlocks₂₁ ((lowGL T * g * (lowGL T)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      toBlocks₂₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
        T * toBlocks₁₁ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) -
        (toBlocks₂₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) +
          T * toBlocks₁₂ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) * T := by
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hM
  have hMb : M = fromBlocks (toBlocks₁₁ M) (toBlocks₁₂ M) (toBlocks₂₁ M) (toBlocks₂₂ M) :=
    (fromBlocks_toBlocks M).symm
  have e : ((lowGL T * g * (lowGL T)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks 1 0 T 1 * M * fromBlocks 1 0 (-T) 1 := by
    rw [lowGL_inv]; rfl
  rw [e]
  conv_lhs => rw [hMb]
  simp [fromBlocks_multiply]
  abel



/-- A non-scalar isometry has a conjugate (by an isometry) with nonzero lower-left block. -/
theorem exists_conj_rankC_pos (hn : 3 ≤ n) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ isoGrp (StatedQuadPlus n K)) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K) :
    ∃ c ∈ isoGrp (StatedQuadPlus n K),
      0 < (toBlocks₂₁ ((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).rank := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ c ∈ isoGrp (StatedQuadPlus n K),
      toBlocks₂₁ ((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 0 := by
    intro c hc
    have h0 := Nat.le_zero.mp (hcon c hc)
    set X := toBlocks₂₁ ((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    have hr : Module.finrank K (LinearMap.range X.mulVecLin) = 0 := h0
    have hbot : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
    ext i j
    have := LinearMap.range_eq_bot.mp hbot
    have h1 := congrFun (LinearMap.congr_fun this (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using h1
  set M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) with hM
  have hC : toBlocks₂₁ M = 0 := by simpa using hz 1 (Subgroup.one_mem _)
  have hB : toBlocks₁₂ M = 0 := by
    rw [← blocks_w0 g]; exact hz w0GL w0GL_mem_iso
  have hT : ∀ T : Matrix (Fin n) (Fin n) K, Alt T → T * toBlocks₁₁ M = toBlocks₂₂ M * T := by
    intro T hT
    have := hz (lowGL T) (isoGrp_lowGL hT)
    rw [blocks_low] at this
    rw [hC, hB] at this
    simp at this
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using this)
  obtain ⟨d, hA, hD⟩ := scalar_of_commute_alt hn _ _ hT
  have hMb : M = fromBlocks (toBlocks₁₁ M) (toBlocks₁₂ M) (toBlocks₂₁ M) (toBlocks₂₂ M) :=
    (fromBlocks_toBlocks M).symm
  have hd : d ≠ 0 := by
    intro h0
    have hdet := (Matrix.isUnit_iff_isUnit_det M).mp g.isUnit
    haveI : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
    rw [hMb, hA, hD, hB, hC, h0] at hdet
    simp [Matrix.det_zero] at hdet
  apply hgZ
  refine ⟨Units.mk0 d hd, ?_⟩
  ext1
  show _ = M
  rw [hMb, hA, hD, hB, hC]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply, Matrix.fromBlocks, Matrix.diagonal_apply]

end CFSG.LeanEval.Ore
