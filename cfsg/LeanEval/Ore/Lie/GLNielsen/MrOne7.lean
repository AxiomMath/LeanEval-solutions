module

public import LeanEval.Ore.Lie.GLNielsen.MrOne6

/-!
# N5 `mr_one`, part 7: the statement on `Fin n`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem reindex_mul' {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (A B : Matrix m m K) : Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem vecMulVec_mulVec' {ι : Type*} [Fintype ι] (a φ z : ι → K) :
    vecMulVec a φ *ᵥ z = (φ ⬝ᵥ z) • a := by
  ext i
  simp [Matrix.mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm]

theorem mr_one_fin {n : ℕ} {f₁ f₂ g : K[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hg : g.Monic)
    (hfd : (f₁ * f₂).natDegree = n) (hgd : g.natDegree = n)
    (hcop : IsCoprime f₁ f₂) (h1 : 0 < f₁.natDegree) (h2 : 0 < f₂.natDegree)
    (hf0 : (f₁ * f₂).coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) {M : Matrix (Fin n) (Fin n) K} {c : K}
    (hr : (M - c • 1).rank = 1) (hM : ¬ NonPrimary M)
    (hdet : M.det = (f₁ * f₂).coeff 0 * g.coeff 0) :
    ∃ B E : Matrix (Fin n) (Fin n) K, M = B * E ∧ IsCyc B (f₁ * f₂) ∧ IsCyc E g := by
  classical
  have hn : n = f₁.natDegree + f₂.natDegree := by
    rw [← hfd, hf₁.natDegree_mul hf₂]
  have hn2 : 2 ≤ n := by omega
  obtain ⟨a, φ, ha, hφ, hφa, hMe⟩ := rank_one_struct (by simpa using hn2) hr hM
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdetne : M.det ≠ 0 := by rw [hdet]; exact mul_ne_zero hf0 hg0
  have hc : c ≠ 0 := by
    rintro rfl
    apply hdetne
    obtain ⟨z, hz, hMz⟩ : ∃ z, z ≠ 0 ∧ M *ᵥ z = 0 := ⟨a, ha, by
      rw [hMe, Matrix.add_mulVec, vecMulVec_mulVec', hφa]; simp⟩
    exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, hz, hMz⟩
  have hdetM : M.det = c ^ n := by
    have := det_smul_one_add_vecMulVec c hc a φ
    rw [hMe, this, hφa, add_zero]
    simp only [Fintype.card_fin]
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
  obtain ⟨Q, hQc⟩ := exists_isCyc (ι := Fin f₁.natDegree) hf₁ (by simp)
  obtain ⟨R, hRc⟩ := exists_isCyc (ι := Fin f₂.natDegree) hf₂ (by simp)
  haveI : Nonempty (Fin f₁.natDegree) := ⟨⟨0, h1⟩⟩
  haveI : Nonempty (Fin f₂.natDegree) := ⟨⟨0, h2⟩⟩
  have hf0' : f₁.coeff 0 * f₂.coeff 0 ≠ 0 := by rwa [Polynomial.mul_coeff_zero] at hf0
  have hQ0 := left_ne_zero_of_mul hf0'
  have hR0 := right_ne_zero_of_mul hf0'
  obtain ⟨p₁, p₂, hcp, hB1, hY1, hBY1, hE⟩ := block_data hc hQc hRc hQ0 hR0 hcop
  let e2 : Fin f₁.natDegree ⊕ Fin f₂.natDegree ≃ Fin n := finSumFinEquiv.trans (finCongr hn.symm)
  set B0 := Matrix.reindex e2 e2 (fromBlocks Q 0 0 R) with hB0def
  set Y0 := Matrix.reindex e2 e2 (fromBlocks (c • Q⁻¹) 0 0 (c • R⁻¹)) with hY0def
  have hB0 : IsCyc B0 (f₁ * f₂) := isCyc_reindex e2 hB1
  have hY0 : IsCyc Y0 (p₁ * p₂) := isCyc_reindex e2 hY1
  have hreid : ∀ x : K, Matrix.reindex e2 e2 (x • (1 : Matrix (Fin f₁.natDegree ⊕ Fin f₂.natDegree)
      (Fin f₁.natDegree ⊕ Fin f₂.natDegree) K)) = x • (1 : Matrix (Fin n) (Fin n) K) := by
    intro x; ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  have hBY : B0 * Y0 = c • 1 := by
    rw [hB0def, hY0def, ← reindex_mul', hBY1, hreid]
  have hfinal : ∃ (E : Matrix (Fin n) (Fin n) K) (u φ' : Fin n → K), u ≠ 0 ∧ φ' ≠ 0 ∧
      φ' ⬝ᵥ u = 0 ∧ IsCyc E g ∧ B0 * E = c • 1 + vecMulVec u φ' := by
    by_cases hgy : g = p₁ * p₂
    · obtain ⟨E1, hE1c, hE1⟩ := hE ⟨0, h1⟩ ⟨0, h2⟩
      refine ⟨Matrix.reindex e2 e2 E1, (c • Pi.single (Sum.inl ⟨0, h1⟩) (1 : K) :
        Fin f₁.natDegree ⊕ Fin f₂.natDegree → K) ∘ e2.symm,
        (Pi.single (Sum.inr ⟨0, h2⟩) (1 : K) : Fin f₁.natDegree ⊕ Fin f₂.natDegree → K) ∘ e2.symm,
        ?_, ?_, ?_, hgy ▸ isCyc_reindex e2 hE1c, ?_⟩
      · intro h
        have := congrFun h (e2 (Sum.inl ⟨0, h1⟩))
        simp [Pi.single_apply] at this
        exact hc this
      · intro h
        have := congrFun h (e2 (Sum.inr ⟨0, h2⟩))
        simp [Pi.single_apply] at this
      · rw [dotProduct, ← Equiv.sum_comp e2]
        simp [Fintype.sum_sum_type, Pi.single_apply]
      · rw [hB0def, ← reindex_mul', hE1]
        ext i j
        simp [Matrix.reindex_apply, Matrix.one_apply, vecMulVec_apply]
        ring
    · have hdetB : B0.det = (-1) ^ n * (f₁ * f₂).coeff 0 := det_eq_coeff_zero hB0
      have hdetY : Y0.det = (-1) ^ n * (p₁ * p₂).coeff 0 := det_eq_coeff_zero hY0
      have hprod := congrArg Matrix.det hBY
      rw [Matrix.det_mul, hdetB, hdetY, Matrix.det_smul, Matrix.det_one, mul_one,
        Fintype.card_fin] at hprod
      have hsq : ((-1 : K) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      have hco : g.coeff 0 = (p₁ * p₂).coeff 0 := by
        have h3 : (f₁ * f₂).coeff 0 * (p₁ * p₂).coeff 0 = (f₁ * f₂).coeff 0 * g.coeff 0 := by
          rw [← hdet, hdetM, ← hprod]
          linear_combination (-(f₁ * f₂).coeff 0 * (p₁ * p₂).coeff 0) * hsq
        exact (mul_left_cancel₀ hf0 h3).symm
      obtain ⟨E, u, φ', hu, hφ', hφu, hEc, hBE⟩ :=
        generic_case (by omega) B0 Y0 hc hB0 hY0 hBY hg hgd hgy hco
      exact ⟨E, u, φ', hu, hφ', hφu, hEc, hBE⟩
  obtain ⟨E, u, φ', hu, hφ', hφu, hEc, hBE⟩ := hfinal
  exact finish_conj ha hφ hφa hu hφ' hφu hMe hB0 hEc hBE

end CFSG.LeanEval.Ore.GLNielsen
