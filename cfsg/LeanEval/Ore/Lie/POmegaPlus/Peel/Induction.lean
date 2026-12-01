module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.Pivot
public import LeanEval.Ore.Lie.POmegaPlus.Peel.Levi
public import LeanEval.Ore.Lie.POmegaPlus.Two.Frame2

/-!
# The frame lemma for `Ω⁺_{2n}` by induction on `n` (pivot + Levi + base `n = 2`)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

theorem scalar_sq_one {K : Type} [Field K] (n : ℕ) (hn : 1 ≤ n) {u : K}
    (h : ∀ v : Fin n ⊕ Fin n → K, StatedQuadPlus n K (u • v) = StatedQuadPlus n K v) : u * u = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := h (Pi.single (.inl 0) 1 + Pi.single (.inr 0) 1)
  rw [Piv.quad_smul, Piv.quad_add_Bp, Piv.quad_single_inl, Piv.quad_single_inr, Piv.Bp_single_inr] at h1
  simp at h1
  linear_combination h1

theorem omegaPlus_frame_ind (K : Type) [Field K] [Finite K] :
    ∀ n : ℕ, 2 ≤ n → 2 * n + 1 ≤ Nat.card K → ∀ g : GL (Fin n ⊕ Fin n) K,
      g ∈ StatedOmega (StatedQuadPlus n K) → g ∉ StatedScalars (Fin n ⊕ Fin n) K →
      ∃ c ∈ isoGrp (StatedQuadPlus n K),
        (toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)).det = 1 ∧
        (toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 1 ∨
          ∀ a : K, toBlocks₂₂ (((c * g * c⁻¹ : GL (Fin n ⊕ Fin n) K)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ≠ a • 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _ g hg hgZ; exact omegaPlus_frame_two g hg hgZ
  | succ n hn ih =>
    intro hq g hg hgZ
    have hgi : g ∈ isoGrp (StatedQuadPlus (n + 1) K) := statedOmega_le_isoGrp _ hg
    obtain ⟨k, hk, hp, hodd⟩ := pivot_exists n hn K g hgi hgZ
    have hMΩ : k * g * k⁻¹ ∈ StatedOmega (StatedQuadPlus (n + 1) K) := conj_mem_statedOmega _ hk hg
    have hMi : k * g * k⁻¹ ∈ isoGrp (StatedQuadPlus (n + 1) K) := statedOmega_le_isoGrp _ hMΩ
    obtain ⟨g', hg'i, hg'mat⟩ := schur_exists n hMi hp
    have hg'Ω := levi_omega n K hn hq _ hMΩ hp g' hg'mat
    by_cases hsc : g' ∈ StatedScalars (Fin n ⊕ Fin n) K
    · -- scalar Levi part
      obtain ⟨u, hu⟩ := hsc
      have hmat : (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = (u : K) • 1 := by
        rw [← hu, Matrix.GeneralLinearGroup.coe_scalar]
        ext i j
        simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      have hu2 : (u : K) * u = 1 := by
        refine scalar_sq_one n (by omega) fun v => ?_
        have := (mem_isoGrp_iff _ _).1 hg'i v
        rw [hmat] at this
        simpa [Matrix.smul_mulVec] using this
      have hun : (u : K) ^ n = 1 := by
        rcases mul_self_eq_one_iff.1 hu2 with h1 | h1
        · rw [h1]; exact one_pow _
        · by_cases hc : Odd n ∧ (2 : K) ≠ 0
          · exfalso
            apply hodd hc
            rw [← hg'mat, hmat, h1]
          · rcases not_and_or.1 hc with hno | h2
            · rw [h1]; exact (Nat.not_odd_iff_even.1 hno).neg_one_pow
            · have h2' : (2 : K) = 0 := not_not.1 h2
              have : (-1 : K) = 1 := by linear_combination (-1 : K) * h2'
              rw [h1, this]; exact one_pow n
      have hD22 : toBlocks₂₂ (schurP n ((k * g * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
          Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)) = (u : K) • 1 := by
        rw [← hg'mat, hmat]
        ext i j
        simp [Matrix.toBlocks₂₂, Matrix.one_apply]
      refine ⟨k, hk, ?_, ?_⟩
      · rw [det_D_schur n _ hp, hD22, Matrix.det_smul]
        simp [hun]
      · by_cases hs : ∃ a : K, toBlocks₂₂ (((k * g * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)) :
            Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) = a • 1
        · obtain ⟨a, ha⟩ := hs
          exact Or.inl (D_scalar_eq_one n _ hp a ha)
        · exact Or.inr fun a ha => hs ⟨a, ha⟩
    obtain ⟨c', hc', hdet', -⟩ := ih (by omega) g' hg'Ω hsc
    refine ⟨embGLP n c' * k, (isoGrp _).mul_mem (embGLP_mem_iso n hc') hk, ?_⟩
    have hconj : (embGLP n c' * k) * g * (embGLP n c' * k)⁻¹ =
        embGLP n c' * (k * g * k⁻¹) * (embGLP n c')⁻¹ := by group
    obtain ⟨hp2, hs2⟩ := schur_conj n c' (k * g * k⁻¹) hp
    rw [hconj]
    have hdetD : (toBlocks₂₂ (((embGLP n c' * (k * g * k⁻¹) * (embGLP n c')⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)).det = 1 := by
      rw [det_D_schur n _ hp2, hs2, ← hg'mat]
      simpa using hdet'
    refine ⟨hdetD, ?_⟩
    by_cases hs : ∃ a : K, toBlocks₂₂ (((embGLP n c' * (k * g * k⁻¹) * (embGLP n c')⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) = a • 1
    · obtain ⟨a, ha⟩ := hs
      exact Or.inl (D_scalar_eq_one n _ hp2 a ha)
    · exact Or.inr fun a ha => hs ⟨a, ha⟩

end CFSG.LeanEval.Ore
