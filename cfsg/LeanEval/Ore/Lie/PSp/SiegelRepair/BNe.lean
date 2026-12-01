module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Swap
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNe

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- Case `C = 0`, `B ≠ 0`: conjugate by the swap `J`; this gives a cell with `C' = -A B Aᵀ ≠ 0`,
`B' = 0`, `A' = A⁻ᵀ`, to which `repair_C` applies. -/
theorem repair_B (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData g C B A)
    (hbad : ¬ SiegelServable n K (A : Matrix (Fin n) (Fin n) K)) (hC : C = 0) (hB : B ≠ 0): SiegelCell n K g := by
  obtain ⟨-, hBs, hdet, -, k0, hk0⟩ := hD
  subst hC
  let s : StatedSp n K := jSp * k0
  let g' : GL (Fin n ⊕ Fin n) K := (s : GL (Fin n ⊕ Fin n) K) * g * (s : GL (Fin n ⊕ Fin n) K)⁻¹
  have hgg' : g' = ((jSp : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * ((k0 : GL (Fin n ⊕ Fin n) K) * g *
      (k0 : GL (Fin n ⊕ Fin n) K)⁻¹) * ((jSp : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ := by
    simp [g', s, mul_assoc]
  have hg'mat : g'.val = spLow (-((A : Matrix (Fin n) (Fin n) K) * B * (A : Matrix (Fin n) (Fin n) K)ᵀ)) *
      spLev (transInv A) * spUp 0 := by
    rw [hgg', Units.val_mul, Units.val_mul, jSp_coe, jSp_inv_coe, hk0]
    have : (spLow (0 : Matrix (Fin n) (Fin n) K)) = 1 := by
      simp [spLow, Matrix.fromBlocks_one]
    rw [this, Matrix.one_mul]
    exact swap_block A B
  have hg'sp : g' ∈ StatedSp n K := by
    exact mul_mem (mul_mem s.2 hg) (inv_mem s.2)
  have hD0 : SiegelData0 g' (-((A : Matrix (Fin n) (Fin n) K) * B * (A : Matrix (Fin n) (Fin n) K)ᵀ)) 0
      (transInv A) := by
    have hXA : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1 :=
      Units.inv_mul A
    have hdX : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
      have := congrArg Matrix.det hXA
      rwa [Matrix.det_mul, hdet, mul_one, Matrix.det_one] at this
    refine ⟨?_, by simp, ?_, 1, ?_⟩
    · simp [Matrix.transpose_mul, hBs, Matrix.mul_assoc]
    · rw [transInv_val, Matrix.det_transpose, hdX]
    · simpa using hg'mat
  have hC' : (-((A : Matrix (Fin n) (Fin n) K) * B * (A : Matrix (Fin n) (Fin n) K)ᵀ)) ≠ 0 := by
    intro h0
    apply hB
    have hXA : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1 :=
      Units.inv_mul A
    have h1 : (A : Matrix (Fin n) (Fin n) K) * B * (A : Matrix (Fin n) (Fin n) K)ᵀ = 0 := neg_eq_zero.1 h0
    have h2 : (A : Matrix (Fin n) (Fin n) K)ᵀ * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul]; simp
    calc B = (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)) * B *
          ((A : Matrix (Fin n) (Fin n) K)ᵀ * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) := by
            rw [hXA, h2]; simp
      _ = ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          ((A : Matrix (Fin n) (Fin n) K) * B * (A : Matrix (Fin n) (Fin n) K)ᵀ) *
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have hgZ' : g' ∉ StatedScalars (Fin n ⊕ Fin n) K := by
    intro hmem
    apply hgZ
    have := (inferInstance : (StatedScalars (Fin n ⊕ Fin n) K).Normal).conj_mem g' hmem ((s : GL (Fin n ⊕ Fin n) K)⁻¹)
    simpa [g', mul_assoc] using this
  have h2' : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1 := by
    rintro hc ⟨u, v, h⟩
    apply h2 hc
    refine ⟨_, _, conj_vecMulVec (s : GL (Fin n ⊕ Fin n) K).val ((s : GL (Fin n ⊕ Fin n) K)⁻¹).val g.val (-1) u v
      (Units.inv_mul _) (by simp [← Matrix.mul_assoc, Units.inv_mul]) ?_ |>.trans (sub_eq_add_neg _ _).symm⟩
    simpa [g', sub_eq_add_neg, mul_assoc] using h
  have h3' : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1 := by
    intro hc hn3
    obtain ⟨hm, hp⟩ := h3 hc hn3
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, h⟩
      refine hm ⟨_, _, conj_vecMulVec (s : GL (Fin n ⊕ Fin n) K).val ((s : GL (Fin n ⊕ Fin n) K)⁻¹).val g.val (-1) u v
        (Units.inv_mul _) (by simp [← Matrix.mul_assoc, Units.inv_mul]) ?_ |>.trans (sub_eq_add_neg _ _).symm⟩
      simpa [g', sub_eq_add_neg, mul_assoc] using h
    · rintro ⟨u, v, h⟩
      refine hp ⟨_, _, conj_vecMulVec (s : GL (Fin n ⊕ Fin n) K).val ((s : GL (Fin n ⊕ Fin n) K)⁻¹).val g.val 1 u v
        (Units.inv_mul _) (by simp [← Matrix.mul_assoc, Units.inv_mul]) ?_⟩
      simpa [g', mul_assoc] using h
  have hbad' : ¬ SiegelServable n K ((transInv A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
    fun h => hbad (servable_of_transInv (by omega) A h)
  exact cell_of_conj g s (repair_C hn g' hg'sp hgZ' h2' h3' _ 0 (transInv A) hD0 hC' hbad')

end CFSG.LeanEval.Ore
