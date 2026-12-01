module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Main
public import CFSG.LieType.Universal.Unitary.Comparison

/-!
# `UH σ (Fin m) ≃* SU σ (m + m)` and the corpus models (node `wSU-transport`)

`SU σ n` (corpus) uses the anti-diagonal Gram matrix.  With
`e : Fin (m+m) ≃ Fin m ⊕ Fin m` (`finSumFinEquiv.symm`, then `Fin.revPerm` on the second summand),
`antidiag (m+m) i j = J (e i) (e j)`, so reindexing by `e` is an isomorphism.
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F}

/-- reindexing equivalence -/
@[expose] def evenEquiv (m : ℕ) : Fin (m + m) ≃ Fin m ⊕ Fin m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) Fin.revPerm)

theorem antidiag_eq (m : ℕ) (i j : Fin (m + m)) :
    (antidiag (m + m) : Matrix (Fin (m + m)) (Fin (m + m)) F) i j =
      (J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) (evenEquiv m i) (evenEquiv m j) := by
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b =>
      simp only [antidiag, of_apply, evenEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, J, fromBlocks_apply₁₁, Matrix.zero_apply]
      rw [if_neg]
      simp [Fin.ext_iff]; omega
    | right b =>
      simp only [antidiag, of_apply, evenEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, J,
        fromBlocks_apply₁₂, Matrix.one_apply, Equiv.refl_apply, Fin.revPerm_apply]
      congr 1
      apply propext
      simp [Fin.ext_iff]; omega
  | right a =>
    induction j using Fin.addCases with
    | left b =>
      simp only [antidiag, of_apply, evenEquiv, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, J,
        fromBlocks_apply₂₁, Matrix.one_apply, Equiv.refl_apply, Fin.revPerm_apply]
      congr 1
      apply propext
      simp [Fin.ext_iff]; omega
    | right b =>
      simp only [antidiag, of_apply, evenEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, J, fromBlocks_apply₂₂, Matrix.zero_apply]
      rw [if_neg]
      simp [Fin.ext_iff]; omega

/-- the reindexing isomorphism `GL_{2m} ≃ GL_{m ⊕ m}` -/
@[expose] noncomputable def reindexGL (σ : F ≃+* F) (m : ℕ) :
    GL (Fin (m + m)) F ≃* GL (Fin m ⊕ Fin m) F :=
  Units.mapEquiv (Matrix.reindexAlgEquiv F F (evenEquiv m)).toMulEquiv

theorem reindexGL_coe (σ : F ≃+* F) (m : ℕ) (g : GL (Fin (m + m)) F) :
    ((reindexGL σ m g : GL (Fin m ⊕ Fin m) F) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) =
      Matrix.reindex (evenEquiv m) (evenEquiv m) (g : Matrix (Fin (m + m)) (Fin (m + m)) F) := rfl

theorem reindex_antidiag (m : ℕ) :
    Matrix.reindex (evenEquiv m) (evenEquiv m)
      (antidiag (m + m) : Matrix (Fin (m + m)) (Fin (m + m)) F) = J := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [antidiag_eq]; simp

theorem reindex_cj (σ : F ≃+* F) (m : ℕ) (M : Matrix (Fin (m + m)) (Fin (m + m)) F) :
    Matrix.reindex (evenEquiv m) (evenEquiv m) (conjTr σ M) =
      cj σ (Matrix.reindex (evenEquiv m) (evenEquiv m) M) := by
  ext x y; simp [conjTr, cj]

theorem reindex_mul' (m : ℕ) (A B : Matrix (Fin (m + m)) (Fin (m + m)) F) :
    Matrix.reindex (evenEquiv m) (evenEquiv m) (A * B) =
      Matrix.reindex (evenEquiv m) (evenEquiv m) A * Matrix.reindex (evenEquiv m) (evenEquiv m) B :=
        by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem mem_SU_iff (σ : F ≃+* F) (m : ℕ) (g : GL (Fin (m + m)) F) :
    g ∈ SU σ (m + m) ↔ reindexGL σ m g ∈ UH σ (Fin m) := by
  rw [mem_SU, mem_UH, reindexGL_coe, det_reindex_self]
  refine and_comm.trans (and_congr_left fun _ => ?_)
  constructor
  · intro h2
    rw [← reindex_cj, ← reindex_antidiag, ← reindex_mul', ← reindex_mul', h2]
  · intro h
    rw [← reindex_cj, ← reindex_antidiag, ← reindex_mul', ← reindex_mul'] at h
    exact (Matrix.reindex (evenEquiv m) (evenEquiv m)).injective h

/-- (`wSU-transport-equiv`) -/
noncomputable def uhEquivSU (σ : F ≃+* F) (m : ℕ) :
    UH σ (Fin m) ≃* CFSG.LieType.Universal.Unitary.SU σ (m + m) where
  toFun u := ⟨(reindexGL σ m).symm u.1, (mem_SU_iff σ m _).2 (by simpa using u.2)⟩
  invFun g := ⟨reindexGL σ m g.1, (mem_SU_iff σ m _).1 g.2⟩
  left_inv u := by ext1; simp
  right_inv g := by ext1; simp
  map_mul' u v := by ext1; simp

/-- (`wSU-transport-even`) Every element of the corpus `SU σ (2m)`, `m ≥ 3`, is a product of
32 commutators. -/
theorem su_even_isCommProd (hσ : IsUnitaryInvolution σ) {m : ℕ} (hm : 3 ≤ m)
    (g : CFSG.LieType.Universal.Unitary.SU σ (m + m)) : Width.IsCommProd 32 g := by
  have h := isCommProd_UH hσ (ι := Fin m) (by simpa using hm) ((uhEquivSU σ m).symm g)
  have := h.map (uhEquivSU σ m).toMonoidHom
  simpa using this

end NikolovSegal.Quasisimple.Width.SU
