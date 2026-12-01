module

public import LeanEval.Ore.Lie.GLFactor.Q5Core
public import LeanEval.Ore.Lie.GLFactor.BlockCyc

/-!
# `q = 5`, `n` even: cyclicity and characteristic polynomial of the block triangular towers
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K] [Finite K]

theorem charpoly_submatrix_sum {m : ℕ} (T : Matrix (Fin (m+2)) (Fin (m+2)) K)
    (M : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K)
    (hT : T.submatrix finSumFinEquiv finSumFinEquiv = M) : T.charpoly = M.charpoly := by
  rw [← hT, ← Matrix.charpoly_reindex finSumFinEquiv.symm T]
  rfl

theorem cyc_of_blocks {m : ℕ} (T : Matrix (Fin (m+2)) (Fin (m+2)) K)
    (M : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K)
    (hT : T.submatrix finSumFinEquiv finSumFinEquiv = M) (hM : ∃ v, IsCycVec M v) :
    ∃ v, IsCyclicVec T v := by
  obtain ⟨v, hv⟩ := hM
  have := isCycVec_submatrix finSumFinEquiv.symm hv
  have e : M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm = T := by
    rw [← hT]; ext i j; simp
  rw [e] at this
  exact ⟨_, this⟩

theorem two_by_two_cyc (B : Matrix (Fin 2) (Fin 2) K) (h : B 1 0 ≠ 0) : ∃ v, IsCycVec B v := by
  refine ⟨Pi.single 0 1, fun x => ?_⟩
  refine ⟨C ((x 1) / B 1 0) * X + C (x 0 - (x 1 / B 1 0) * B 0 0), ?_⟩
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply]
    field_simp

theorem charpoly2 (B : Matrix (Fin 2) (Fin 2) K) (htr : B.trace = 3) (hdet : B.det = 4) :
    B.charpoly = psi5 K := by
  rw [Matrix.charpoly_fin_two, htr, hdet]
  unfold psi5
  simp [map_ofNat]

theorem tower_blocks_lower (hK : Nat.card K = 5) {m : ℕ} (T : Matrix (Fin (m+2)) (Fin (m+2)) K)
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin 2) (Fin 2) K) (Cm : Matrix (Fin 2) (Fin m) K)
    (hT : T.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks A 0 Cm B)
    (hA : ∃ a, IsCycVec A a) (hAc : A.charpoly = (X - C 2) ^ m) (hB : B 1 0 ≠ 0)
    (htr : B.trace = 3) (hdet : B.det = 4) :
    (∃ v, IsCyclicVec T v) ∧ T.charpoly = (X - C 2) ^ m * psi5 K := by
  obtain ⟨h5, _⟩ := five_facts hK
  have hBc := charpoly2 B htr hdet
  have hcop : IsCoprime A.charpoly B.charpoly := by
    rw [hAc, hBc]
    refine IsCoprime.pow_left (isCoprime_X_sub_C_of_eval (g := psi5 K) (a := 2) ?_).symm
    simp only [psi5, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    intro h
    have : (1 : K) = 0 := by linear_combination 3 * h - h5
    exact one_ne_zero this
  refine ⟨cyc_of_blocks T _ hT (isCycVec_fromBlocks_lower A B Cm hA (two_by_two_cyc B hB) hcop), ?_⟩
  rw [charpoly_submatrix_sum T _ hT, Matrix.charpoly_fromBlocks_zero₁₂, hAc, hBc]

theorem tower_blocks_upper (hK : Nat.card K = 5) {m : ℕ} (T : Matrix (Fin (m+2)) (Fin (m+2)) K)
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin 2) (Fin 2) K) (E : Matrix (Fin m) (Fin 2) K)
    (hT : T.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks A E 0 B)
    (hA : ∃ a, IsCycVec A a) (hAc : A.charpoly = (X - C 2) ^ m) (hB : B 1 0 ≠ 0)
    (htr : B.trace = 3) (hdet : B.det = 4) :
    (∃ v, IsCyclicVec T v) ∧ T.charpoly = (X - C 2) ^ m * psi5 K := by
  obtain ⟨h5, _⟩ := five_facts hK
  have hBc := charpoly2 B htr hdet
  have hcop : IsCoprime A.charpoly B.charpoly := by
    rw [hAc, hBc]
    refine IsCoprime.pow_left (isCoprime_X_sub_C_of_eval (g := psi5 K) (a := 2) ?_).symm
    simp only [psi5, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    intro h
    have : (1 : K) = 0 := by linear_combination 3 * h - h5
    exact one_ne_zero this
  refine ⟨cyc_of_blocks T _ hT (isCycVec_fromBlocks_upper A B E hA (two_by_two_cyc B hB) hcop), ?_⟩
  rw [charpoly_submatrix_sum T _ hT, Matrix.charpoly_fromBlocks_zero₂₁, hAc, hBc]

end CFSG.LeanEval.Ore
