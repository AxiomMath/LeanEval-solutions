module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Pair
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Transvection

/-!
# The model index-2 element and its commutator width (node `w-idx2`, step C)

Index type `Kap s ε z = ((B ⊕ B) ⊕ (B ⊕ B)) ⊕ ((E ⊕ E) ⊕ C)` with `|B| = s`, `|E| = ε ≤ 1`, `|C| = z`.
The model element is `diag(J, J, J_E, 1)` with `J = [[1,0],[1,1]]` on `B ⊕ B`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {K : Type*} [Field K]

/-- The index type of the model. -/
abbrev Kap (s ε z : ℕ) := ((Fin s ⊕ Fin s) ⊕ (Fin s ⊕ Fin s)) ⊕ ((Fin ε ⊕ Fin ε) ⊕ Fin z)

/-- `diag(J, J)` on `(B ⊕ B) ⊕ (B ⊕ B)`. -/
@[expose] def modelEven (s : ℕ) : SpecialLinearGroup ((Fin s ⊕ Fin s) ⊕ (Fin s ⊕ Fin s)) K :=
  diag2 (blockLower 1, blockLower 1)

/-- `diag(J_E, 1)` on `(E ⊕ E) ⊕ C`. -/
@[expose] def modelOdd (ε z : ℕ) : SpecialLinearGroup ((Fin ε ⊕ Fin ε) ⊕ Fin z) K :=
  diag2 (blockLower 1, 1)

/-- The model element. -/
@[expose] def model (s ε z : ℕ) : SpecialLinearGroup (Kap s ε z) K :=
  diag2 (modelEven s, modelOdd ε z)

theorem blockLower_inv {B : Type*} [Fintype B] [DecidableEq B] (c : Matrix B B K) :
    (blockLower c : SpecialLinearGroup (B ⊕ B) K)⁻¹ = blockLower (-c) := by
  rw [inv_eq_iff_mul_eq_one]
  apply Subtype.ext
  change fromBlocks (1 : Matrix B B K) 0 c 1 * fromBlocks 1 0 (-c) 1 = 1
  simp [fromBlocks_multiply, fromBlocks_one]

/-- `diag(1,-1)` on `B ⊕ B`. -/
@[expose] def unitSign (B : Type*) [Fintype B] [DecidableEq B] : (Matrix (B ⊕ B) (B ⊕ B) K)ˣ where
  val := fromBlocks 1 0 0 (-1)
  inv := fromBlocks 1 0 0 (-1)
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

theorem slConj_unitSign_blockLower {B : Type*} [Fintype B] [DecidableEq B] :
    slConj (unitSign B) (blockLower (-1 : Matrix B B K)) = blockLower 1 := by
  apply Subtype.ext
  change fromBlocks (1 : Matrix B B K) 0 0 (-1) * fromBlocks 1 0 (-1) 1 * fromBlocks 1 0 0 (-1) =
    fromBlocks 1 0 1 1
  simp [fromBlocks_multiply]

theorem isCommProd_modelEven (s : ℕ) : IsCommProd 1 (modelEven s : SpecialLinearGroup _ K) := by
  unfold modelEven
  refine isCommProd_diag2_of_conj _ _ (unitSign (Fin s)) ?_
  rw [blockLower_inv, slConj_unitSign_blockLower]

theorem modelOdd_zero (z : ℕ) : (modelOdd 0 z : SpecialLinearGroup _ K) = 1 := by
  apply Subtype.ext
  ext i j
  rcases i with (i | i) | i
  · exact i.elim0
  · exact i.elim0
  · rcases j with (j | j) | j
    · exact j.elim0
    · exact j.elim0
    · simp [modelOdd, diag2_coe, Matrix.one_apply]

theorem diag2_one_modelOdd_one (s z : ℕ) :
    (diag2 (1, modelOdd 1 z) : SpecialLinearGroup (Kap s 1 z) K) =
      trSL (Sum.inr (Sum.inl (Sum.inr 0)) : Kap s 1 z) (Sum.inr (Sum.inl (Sum.inl 0)))
        (by simp) 1 := by
  apply Subtype.ext
  ext i j
  rcases i with ((i | i) | (i | i)) | ((i | i) | i) <;>
  rcases j with ((j | j) | (j | j)) | ((j | j) | j) <;>
  simp [trSL_coe, modelOdd, diag2_coe, blockLower_coe, Matrix.one_apply, Matrix.single_apply,
    Fin.fin_one_eq_zero]

theorem isCommProd_model (s ε z : ℕ) (hε : ε ≤ 1) (hcard : 3 ≤ Fintype.card (Kap s ε z)) :
    IsCommProd 2 (model s ε z : SpecialLinearGroup _ K) := by
  have e1 : (model s ε z : SpecialLinearGroup _ K) =
      diag2 (modelEven s, 1) * diag2 (1, modelOdd ε z) := by
    unfold model
    rw [← map_mul]; simp
  rw [e1]
  have h1 : IsCommProd 1 (diag2 (modelEven s, 1) : SpecialLinearGroup (Kap s ε z) K) :=
    (isCommProd_modelEven s).map ((diag2 : _ →* SpecialLinearGroup (Kap s ε z) K).comp
      (MonoidHom.inl _ _))
  have h2 : IsCommProd 1 (diag2 (1, modelOdd ε z) : SpecialLinearGroup (Kap s ε z) K) := by
    interval_cases ε
    · rw [modelOdd_zero]
      have h : (diag2 ((1 : SpecialLinearGroup ((Fin s ⊕ Fin s) ⊕ (Fin s ⊕ Fin s)) K),
          (1 : SpecialLinearGroup ((Fin 0 ⊕ Fin 0) ⊕ Fin z) K)) :
          SpecialLinearGroup (Kap s 0 z) K) = 1 := map_one _
      rw [h]; exact isCommProd_one_any 1
    · rw [diag2_one_modelOdd_one]; exact isCommProd_trSL hcard _ _ _ _
  exact h1.mul h2

end NikolovSegal.Quasisimple.Width
