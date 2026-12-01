module

public import LeanEval.Ore.Lie.GLFactor.Q5Blocks
public import LeanEval.Ore.Lie.GLFactor.TowerBlocks
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycRev
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.TriAlg

/-!
# `q = 5`, `n` even: the generic case `P = L·U`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K] [Finite K]

theorem submatrix_sum_inj {m : ℕ} {X Y : Matrix (Fin (m+2)) (Fin (m+2)) K}
    (h : X.submatrix finSumFinEquiv finSumFinEquiv = Y.submatrix finSumFinEquiv finSumFinEquiv) : X = Y := by
  ext i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  exact congrFun (congrFun h i') j'

theorem submatrix_sum_symm {m : ℕ} (Z : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) K) :
    (Z.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).submatrix finSumFinEquiv finSumFinEquiv = Z := by
  ext i j; simp

/-- the lower block matrix `Mm = L22⁻¹ · M₀` -/
@[expose] def mm5 (l a b c d : K) : Matrix (Fin 2) (Fin 2) K := !![a, b; c - l * a, d - l * b]

/-- the lower right block `U22⁻¹ · Mm` of `s'` -/
@[expose] def bb5 (l u a b c d : K) : Matrix (Fin 2) (Fin 2) K := !![1, -u; 0, 1] * mm5 l a b c d

/-- the upper right block of `s'` -/
@[expose] noncomputable def ee5 {m : ℕ} (Wi : Matrix (Fin m) (Fin m) K) (U12 : Matrix (Fin m) (Fin 2) K)
    (B : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin m) (Fin 2) K :=
  -((2 : K)⁻¹ • (Wi * (U12 * B)))

theorem blocks_alg (h2 : (2 : K) ≠ 0) {m : ℕ} (L11 : Matrix (Fin m) (Fin m) K) (L21 : Matrix (Fin 2) (Fin m) K)
    (U11 Wi W : Matrix (Fin m) (Fin m) K) (U12 : Matrix (Fin m) (Fin 2) K)
    (hW : (2 : K) • W = U11) (hWi : W * Wi = 1) (l u a b c d : K) :
    fromBlocks L11 0 L21 !![1, 0; l, 1] * fromBlocks ((2 : K) • (1 : Matrix (Fin m) (Fin m) K)) 0 0 (mm5 l a b c d) =
      fromBlocks ((2 : K) • L11) 0 ((2 : K) • L21) !![a, b; c, d] ∧
    fromBlocks U11 U12 0 !![1, u; 0, 1] * fromBlocks Wi (ee5 Wi U12 (bb5 l u a b c d)) 0 (bb5 l u a b c d) =
      fromBlocks ((2 : K) • (1 : Matrix (Fin m) (Fin m) K)) 0 0 (mm5 l a b c d) := by
  have h22 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  constructor
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mm5, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, zero_add, add_zero, Matrix.mul_zero]
    have hU : U11 * Wi = (2 : K) • (1 : Matrix (Fin m) (Fin m) K) := by
      rw [← hW, Matrix.smul_mul, hWi]
    have hTR : U11 * ee5 Wi U12 (bb5 l u a b c d) + U12 * bb5 l u a b c d = 0 := by
      unfold ee5
      rw [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, hU, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, h22, one_smul, neg_add_cancel]
    have hBR : !![1, u; 0, 1] * bb5 l u a b c d = mm5 l a b c d := by
      unfold bb5
      rw [← Matrix.mul_assoc]
      have : (!![1, u; 0, 1] * !![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, Matrix.one_mul]
    rw [hU, hTR, hBR]

theorem det_regLower {n : ℕ} {L : Matrix (Fin n) (Fin n) K} (hL : RegUnitLower L) : L.det = 1 := by
  obtain ⟨hL0, hL1, _⟩ := hL
  have : L.BlockTriangular OrderDual.toDual := fun i j h => hL0 i j h
  rw [Matrix.det_of_lowerTriangular L this]; simp [hL1]

theorem det_regUpper {n : ℕ} {U : Matrix (Fin n) (Fin n) K} (hU : RegUnitUpper U) : U.det = 1 := by
  obtain ⟨hU0, hU1, _⟩ := hU
  have : U.BlockTriangular id := fun i j h => hU0 i j h
  rw [Matrix.det_of_upperTriangular this]; simp [hU1]

theorem q5_generic (hK : Nat.card K = 5) (j : ℕ) (hm : Even (j + 1))
    (L U : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) (hL : RegUnitLower L) (hU : RegUnitUpper U) :
    ∃ s g₀ : GL (Fin (j+1+2)) K, WeakReg (s : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) ∧
      IsSquare ((s : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K).det) ∧
      IsSquare ((g₀ : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K).det) ∧
      ((s * (g₀ * s * g₀⁻¹)⁻¹ : GL (Fin (j+1+2)) K) : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) = L * U := by
  classical
  obtain ⟨h5, hns⟩ := five_facts hK
  have h2 : (2 : K) ≠ 0 := by
    intro h; have : (1 : K) = 0 := by linear_combination h5 - 2 * h
    exact one_ne_zero this
  have h4 : (4 : K) ≠ 0 := by
    intro h; have : (1 : K) = 0 := by linear_combination h5 - h
    exact one_ne_zero this
  obtain ⟨L11, L21, l, hL11, hl, hLb⟩ := regLower_blocks L hL
  obtain ⟨U11, U12, u, hU11, hu, hUb⟩ := regUpper_blocks U hU
  obtain ⟨a, b, c, d, hsum, hdet, hc, hgow, hcl⟩ := gow5 hK l u hl hu
  obtain ⟨hU110, hU111, hU112⟩ := hU11
  obtain ⟨hL110, hL111, hL112⟩ := hL11
  have hdU11 : U11.det = 1 := det_regUpper ⟨hU110, hU111, hU112⟩
  have hdL11 : L11.det = 1 := det_regLower ⟨hL110, hL111, hL112⟩
  -- the upper left block of `s'`
  set W : Matrix (Fin (j+1)) (Fin (j+1)) K := (2 : K)⁻¹ • U11 with hWdef
  have hW0 : ∀ i i' : Fin (j+1), i' < i → W i i' = 0 := fun i i' h => by
    simp [hWdef, hU110 i i' h]
  have hWd : ∀ i, W i i = (2 : K)⁻¹ := fun i => by simp [hWdef, hU111]
  have hWs : ∀ i i' : Fin (j+1), (i : ℕ) + 1 = i' → W i i' ≠ 0 := fun i i' h => by
    simp only [hWdef, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero h2) (hU112 i i' h)
  have hdW : W.det = ((2 : K)⁻¹) ^ (j+1) := by
    have : W.BlockTriangular id := fun i i' h => hW0 i i' h
    rw [Matrix.det_of_upperTriangular this]; simp [hWd]
  have hWu : IsUnit W.det := by
    rw [hdW]; exact isUnit_iff_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h2))
  set Wi := W⁻¹ with hWi
  have hWWi : W * Wi = 1 := Matrix.mul_nonsing_inv _ hWu
  have hWsm : (2 : K) • W = U11 := by rw [hWdef, smul_smul, mul_inv_cancel₀ h2, one_smul]
  obtain ⟨hWi0, hWid⟩ := ut_inv hW0 hWu
  obtain ⟨vW, hvW⟩ := isCyclicVec_upper_const W (2 : K)⁻¹ hW0 hWd hWs
  have hvWi := isCyclicVec_inv hvW hWu
  have hWic : Wi.charpoly = (X - C 2) ^ (j+1) := by
    rw [hWi, charpoly_upper _ hWi0]
    simp [hWid, hWd]
  -- the lower left block of `s`
  have hA0 : ∀ i i' : Fin (j+1), i < i' → ((2 : K) • L11) i i' = 0 := fun i i' h => by
    simp [hL110 i i' h]
  have hAd : ∀ i, ((2 : K) • L11) i i = 2 := fun i => by simp [hL111]
  have hAs : ∀ i i' : Fin (j+1), (i' : ℕ) + 1 = i → ((2 : K) • L11) i i' ≠ 0 := fun i i' h => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero h2 (hL112 i i' h)
  have hvA := isCyclicVec_lower_const ((2 : K) • L11) 2 hA0 hAd hAs
  have hAc : ((2 : K) • L11).charpoly = (X - C 2) ^ (j+1) := by
    rw [charpoly_lower _ hA0]
    simp [hAd]
  obtain ⟨hA1, hA2⟩ := blocks_alg h2 L11 L21 U11 Wi W U12 hWsm hWWi l u a b c d
  set σ : Fin (j+1) ⊕ Fin 2 ≃ Fin (j+1+2) := finSumFinEquiv with hσ
  set sb : Matrix (Fin (j+1) ⊕ Fin 2) (Fin (j+1) ⊕ Fin 2) K :=
    fromBlocks ((2 : K) • L11) 0 ((2 : K) • L21) !![a, b; c, d] with hsb
  set sb' : Matrix (Fin (j+1) ⊕ Fin 2) (Fin (j+1) ⊕ Fin 2) K :=
    fromBlocks Wi (ee5 Wi U12 (bb5 l u a b c d)) 0 (bb5 l u a b c d) with hsb'
  set S : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K := sb.submatrix σ.symm σ.symm with hS
  set S' : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K := sb'.submatrix σ.symm σ.symm with hS'
  have hSs : S.submatrix σ σ = sb := submatrix_sum_symm sb
  have hS's : S'.submatrix σ σ = sb' := submatrix_sum_symm sb'
  have hrel : L * U * S' = S := by
    apply submatrix_sum_inj
    rw [← Matrix.submatrix_mul_equiv _ _ σ σ σ, ← Matrix.submatrix_mul_equiv _ _ σ σ σ, hSs, hS's, hLb, hUb,
      Matrix.mul_assoc, hA2, hA1]
  have hdS : S.det = 2 ^ (j+1) * 4 := by
    rw [hS, Matrix.det_submatrix_equiv_self, hsb, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, hdL11,
      Matrix.det_fin_two_of]
    simp only [Fintype.card_fin, mul_one]
    rw [hdet]
  have hdLU : (L * U).det = 1 := by
    rw [Matrix.det_mul, det_regLower hL, det_regUpper hU, one_mul]
  have hdS' : S'.det = S.det := by
    rw [← hrel, Matrix.det_mul, hdLU, one_mul]
  have hne : (2 : K) ^ (j+1) * 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) h4
  have hSU : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).2 (by rw [hdS]; exact isUnit_iff_ne_zero.2 hne)
  have hS'U : IsUnit S' := (Matrix.isUnit_iff_isUnit_det S').2 (by
    rw [hdS', hdS]; exact isUnit_iff_ne_zero.2 hne)
  set sG : GL (Fin (j+1+2)) K := hSU.unit with hsG
  set s'G : GL (Fin (j+1+2)) K := hS'U.unit with hs'G
  have hsGv : (sG : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) = S := rfl
  have hs'Gv : (s'G : Matrix (Fin (j+1+2)) (Fin (j+1+2)) K) = S' := rfl
  have hB0 : (bb5 l u a b c d) 1 0 ≠ 0 := by
    simpa [bb5, mm5] using hcl
  have hBtr : (bb5 l u a b c d).trace = 3 := by
    simp only [bb5, mm5, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hsum + hgow
  have hBdet : (bb5 l u a b c d).det = 4 := by
    simp only [bb5, mm5, Matrix.det_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet
  obtain ⟨⟨v, hv⟩, hcp⟩ := tower_blocks_lower hK S ((2 : K) • L11) !![a, b; c, d] ((2 : K) • L21)
    (by rw [hSs]) ⟨_, hvA⟩ hAc (by simpa using hc) (by simp [Matrix.trace_fin_two, hsum])
    (by rw [Matrix.det_fin_two_of]; exact hdet)
  obtain ⟨⟨w, hw⟩, hcp'⟩ := tower_blocks_upper hK S' Wi (bb5 l u a b c d) (ee5 Wi U12 (bb5 l u a b c d))
    (by rw [hS's]) ⟨_, hvWi⟩ hWic hB0 hBtr hBdet
  obtain ⟨g₀, hg, hgd, hw1, hw2, hsq⟩ := tower_core hK (j+1) hm sG s'G v w hv hw
    (by rw [hsGv]; exact hcp) (by rw [hs'Gv]; exact hcp')
  refine ⟨sG, g₀, hw1, by rw [hg]; exact hw2, hsq, hgd, ?_⟩
  rw [hg, Units.val_mul, Matrix.coe_units_inv, hsGv, hs'Gv, ← hrel, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S').1 hS'U), Matrix.mul_one]

end CFSG.LeanEval.Ore
