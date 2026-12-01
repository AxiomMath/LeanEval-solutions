module

public import LeanEval.Ore.Lie.GLNielsen.Lemma7B
public import LeanEval.Ore.Lie.GLNielsen.Lemma7C
public import LeanEval.Ore.Lie.GLNielsen.AsmAux
public import LeanEval.Ore.Lie.GLNielsen.ETune13
public import LeanEval.Ore.Lie.GLNielsen.BLemma3

/-!
# Lemma 7 assembly (part D): the triangular core
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {m k : ℕ}

theorem lemma7_core (hm : 0 < m) (hk : 0 < k)
    (L₁ U₁ : Matrix (Fin m) (Fin m) K) (L₂ U₂ : Matrix (Fin k) (Fin k) K)
    (hL₁ : ∀ i j, i < j → L₁ i j = 0) (hU₁ : ∀ i j, j < i → U₁ i j = 0)
    (hL₁d : ∀ i, L₁ i i ≠ 0) (hU₁d : ∀ i, U₁ i i ≠ 0)
    (hL₂ : ∀ i j, i < j → L₂ i j = 0) (hU₂ : ∀ i j, j < i → U₂ i j = 0)
    (hL₂d : ∀ i, L₂ i i ≠ 0) (hU₂d : ∀ i, U₂ i i ≠ 0)
    (hd1 : (L₁ * U₁).det ≠ 0) (hd2 : (L₂ * U₂).det ≠ 0)
    {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hfd : f.natDegree = m + k)
    (hgd : g.natDegree = m + k) (hdet : (L₁ * U₁).det * (L₂ * U₂).det = f.coeff 0 * g.coeff 0) :
    ∃ (C : Matrix (Fin m) (Fin k) K) (B E : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K),
      fromBlocks (L₁ * U₁) C 0 (L₂ * U₂) = B * E ∧ IsCyc B f ∧ IsCyc E g := by
  simp only [Matrix.det_mul] at hd1 hd2 hdet
  have hU1 : U₁.det ≠ 0 := right_ne_zero_of_mul hd1
  have hU2 : U₂.det ≠ 0 := right_ne_zero_of_mul hd2
  have hfg : f.coeff 0 * g.coeff 0 ≠ 0 := by rw [← hdet]; exact mul_ne_zero hd1 hd2
  have hg0 : g.coeff 0 ≠ 0 := right_ne_zero_of_mul hfg
  have hc : -g.coeff 0 / (U₁.det * U₂.det) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hg0) (mul_ne_zero hU1 hU2)
  obtain ⟨L₁', U₁', hLU, hdU, hL', hU', hLd', hUd'⟩ :=
    rescale hm L₁ U₁ hc hL₁ hU₁ hL₁d hU₁d
  have hdetΛ : (reix (fromBlocks L₁' 0 0 L₂)).det = L₁'.det * L₂.det := by
    rw [det_reix, det_fromBlocks_zero₂₁]
  have hdetU : (reix (fromBlocks U₁' 0 0 U₂)).det = U₁'.det * U₂.det := by
    rw [det_reix, det_fromBlocks_zero₂₁]
  have hUU : U₁'.det * U₂.det = -g.coeff 0 := by
    rw [hdU]; field_simp
  have hLL : L₁'.det * L₂.det = - f.coeff 0 := by
    have h1 : L₁'.det * U₁'.det = L₁.det * U₁.det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, hLU]
    have h2 : (L₁'.det * L₂.det) * (-g.coeff 0) = f.coeff 0 * g.coeff 0 := by
      rw [← hdet, ← h1, ← hUU]; ring
    apply mul_right_cancel₀ hg0
    linear_combination (-1 : K) * h2
  haveI : NeZero (m + k) := ⟨by omega⟩
  obtain ⟨U', hU'agree, hUcyc⟩ := exists_Z_cyc (s := m + k) m hm (by omega)
    (reix (fromBlocks U₁' 0 0 U₂)) (upp_low U₁' U₂ hU' hU₂) (lam_diag U₁' U₂ hUd' hU₂d) hg hgd
    (by rw [hdetU, hUU]; ring)
  obtain ⟨Λ', hΛagree, hΛcyc⟩ := exists_X_cyc (s := m + k) m hm (by omega)
    (reix (fromBlocks L₁' 0 0 L₂)) (lam_low L₁' L₂ hL' hL₂) (lam_blk L₁' L₂)
    (lam_diag L₁' L₂ hLd' hL₂d) hf hfd (by rw [hdetΛ, hLL]; ring)
  obtain ⟨C, hC⟩ := prod_blocks L₁' U₁' L₂ U₂ Λ' U' hΛagree hU'agree
  refine ⟨C, (Λ' * (cycS K (m + k)).transpose).submatrix finSumFinEquiv finSumFinEquiv,
    (cycS K (m + k) * U').submatrix finSumFinEquiv finSumFinEquiv, ?_, ?_, ?_⟩
  · have hmul : Λ' * (cycS K (m + k)).transpose * (cycS K (m + k) * U') = Λ' * U' := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cycS K (m + k)).transpose, cycS_transpose_mul,
        Matrix.one_mul]
    rw [← hLU, ← hC, ← hmul]
    exact (Matrix.submatrix_mul_equiv _ _ finSumFinEquiv finSumFinEquiv finSumFinEquiv).symm
  · have := isCyc_reindex finSumFinEquiv.symm hΛcyc
    simpa [Matrix.reindex_apply] using this
  · have := isCyc_reindex finSumFinEquiv.symm hUcyc
    simpa [Matrix.reindex_apply] using this

end CFSG.LeanEval.Ore.GLNielsen
