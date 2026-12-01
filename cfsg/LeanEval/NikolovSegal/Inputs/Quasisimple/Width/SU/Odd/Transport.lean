module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Odd.Main

/-!
# `UHo σ (Fin m) ≃* SU σ (m + 1 + m)` (node `wSU-odd-transport`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {F : Type*} [Field F]

/-- The reindexing `Fin (m+1+m) ≃ Fin m ⊕ Unit ⊕ Fin m` (reversing the last block). -/
@[expose] def oddEquiv (m : ℕ) : Fin (m + 1 + m) ≃ Fin m ⊕ Unit ⊕ Fin m where
  toFun i :=
    if h : i.val < m then .inl ⟨i.val, h⟩
    else if h2 : i.val = m then .inr (.inl ())
    else .inr (.inr ⟨2 * m - i.val, by have := i.isLt; omega⟩)
  invFun x :=
    match x with
    | .inl j => ⟨j.val, by omega⟩
    | .inr (.inl _) => ⟨m, by omega⟩
    | .inr (.inr j) => ⟨2 * m - j.val, by have := j.isLt; omega⟩
  left_inv i := by
    by_cases h : i.val < m
    · simp [h]
    · by_cases h2 : i.val = m
      · simp [h, h2]; ext; simp [h2]
      · simp [h, h2]; ext; simp; have := i.isLt; omega
  right_inv x := by
    rcases x with j | u | j
    · simp
    · cases u; simp
    · have := j.isLt
      have h1 : ¬ (2 * m - j.val < m) := by omega
      have h2 : ¬ (2 * m - j.val = m) := by omega
      simp [h1, h2]; ext; simp; omega

theorem antidiag_eq_odd (m : ℕ) (i j : Fin (m + 1 + m)) :
    (antidiag (m + 1 + m) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) F) i j =
      (Jo : Matrix (Fin m ⊕ Unit ⊕ Fin m) (Fin m ⊕ Unit ⊕ Fin m) F) (oddEquiv m i) (oddEquiv m j) :=
        by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h1 : i.val < m <;> by_cases h2 : i.val = m <;> by_cases h3 : j.val < m <;>
    by_cases h4 : j.val = m <;>
    simp [antidiag, oddEquiv, Jo, blk3, Fin.ext_iff, Fin.val_rev, Matrix.one_apply, Fin.val_mk, h1,
      h2, h3, h4] <;> first | omega | (split_ifs <;> first | rfl | omega)

/-- the reindexing isomorphism `GL_{2m+1} ≃ GL_{m ⊕ 1 ⊕ m}` -/
@[expose] noncomputable def reindexGLo (σ : F ≃+* F) (m : ℕ) :
    GL (Fin (m + 1 + m)) F ≃* GL (Fin m ⊕ Unit ⊕ Fin m) F :=
  Units.mapEquiv (Matrix.reindexAlgEquiv F F (oddEquiv m)).toMulEquiv

theorem reindexGLo_coe (σ : F ≃+* F) (m : ℕ) (g : GL (Fin (m + 1 + m)) F) :
    ((reindexGLo σ m g : GL (Fin m ⊕ Unit ⊕ Fin m) F) : Matrix _ _ F) =
      Matrix.reindex (oddEquiv m) (oddEquiv m) (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) F) :=
        rfl

theorem reindex_antidiag_odd (m : ℕ) :
    Matrix.reindex (oddEquiv m) (oddEquiv m)
      (antidiag (m + 1 + m) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) F) = Jo := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [antidiag_eq_odd]; simp

theorem reindex_cj_odd (σ : F ≃+* F) (m : ℕ) (M : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) F) :
    Matrix.reindex (oddEquiv m) (oddEquiv m) (conjTr σ M) =
      cj σ (Matrix.reindex (oddEquiv m) (oddEquiv m) M) := by
  ext x y; simp [conjTr, cj]

theorem reindex_mul_odd (m : ℕ) (A B : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) F) :
    Matrix.reindex (oddEquiv m) (oddEquiv m) (A * B) =
      Matrix.reindex (oddEquiv m) (oddEquiv m) A * Matrix.reindex (oddEquiv m) (oddEquiv m) B := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem mem_SU_iff_odd (σ : F ≃+* F) (m : ℕ) (g : GL (Fin (m + 1 + m)) F) :
    g ∈ SU σ (m + 1 + m) ↔ reindexGLo σ m g ∈ UHo σ (Fin m) := by
  show _ ↔ (cj σ _ * Jo * _ = Jo ∧ _ = 1)
  rw [mem_SU, reindexGLo_coe, det_reindex_self]
  refine and_comm.trans (and_congr_left fun _ => ?_)
  constructor
  · intro h2
    rw [← reindex_cj_odd, ← reindex_antidiag_odd, ← reindex_mul_odd, ← reindex_mul_odd, h2]
  · intro h
    rw [← reindex_cj_odd, ← reindex_antidiag_odd, ← reindex_mul_odd, ← reindex_mul_odd] at h
    exact (Matrix.reindex (oddEquiv m) (oddEquiv m)).injective h

/-- `UHo σ (Fin m) ≃* SU σ (m + 1 + m)`. -/
noncomputable def uhoEquivSU (σ : F ≃+* F) (m : ℕ) :
    UHo σ (Fin m) ≃* SU σ (m + 1 + m) where
  toFun u := ⟨(reindexGLo σ m).symm u.1, (mem_SU_iff_odd σ m _).2 (by simpa using u.2)⟩
  invFun g := ⟨reindexGLo σ m g.1, (mem_SU_iff_odd σ m _).1 g.2⟩
  left_inv u := by ext1; simp
  right_inv g := by ext1; simp
  map_mul' u v := by ext1; simp

theorem su_odd_isCommProd_aux {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) {m : ℕ} (hm : 3 ≤ m)
    (g : SU σ (m + 1 + m)) : Width.IsCommProd 43 g := by
  have h := isCommProd_UHo hσ (ι := Fin m) (by simpa using hm) ((uhoEquivSU σ m).symm g)
  have := h.map (uhoEquivSU σ m).toMonoidHom
  simpa using this

end NikolovSegal.Quasisimple.Width.SU
