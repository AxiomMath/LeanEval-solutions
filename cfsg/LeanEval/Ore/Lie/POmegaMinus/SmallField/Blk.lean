module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Regular

/-!
# 3×3 block matrices over `Idx m = E ⊕ F ⊕ A` (block order of the rows/columns: `E, A, F`)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- Vector with `E`-part `x`, `F`-part `y`, `A`-part `z`. -/
@[expose] def vec (x y : Fin m → K) (z : Fin 2 → K) : Idx m → K := Sum.elim x (Sum.elim y z)

/-- Block matrix, rows/columns in the order `E, A, F`. -/
@[expose] def blk3 (EE : Matrix (Fin m) (Fin m) K) (EA : Matrix (Fin m) (Fin 2) K)
    (EF : Matrix (Fin m) (Fin m) K) (AE : Matrix (Fin 2) (Fin m) K) (AA : Matrix (Fin 2) (Fin 2) K)
    (AF : Matrix (Fin 2) (Fin m) K) (FE : Matrix (Fin m) (Fin m) K) (FA : Matrix (Fin m) (Fin 2) K)
    (FF : Matrix (Fin m) (Fin m) K) : Matrix (Idx m) (Idx m) K :=
  fun a b => match a, b with
  | .inl i, .inl j => EE i j
  | .inl i, .inr (.inr j) => EA i j
  | .inl i, .inr (.inl j) => EF i j
  | .inr (.inr i), .inl j => AE i j
  | .inr (.inr i), .inr (.inr j) => AA i j
  | .inr (.inr i), .inr (.inl j) => AF i j
  | .inr (.inl i), .inl j => FE i j
  | .inr (.inl i), .inr (.inr j) => FA i j
  | .inr (.inl i), .inr (.inl j) => FF i j

/-- The blocks of an arbitrary matrix. -/
@[expose] def tEE (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => M (.inl i) (.inl j)
@[expose] def tEA (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin m) (Fin 2) K := Matrix.of fun i j => M (.inl i) (.inr (.inr j))
@[expose] def tEF (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => M (.inl i) (.inr (.inl j))
@[expose] def tAE (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin 2) (Fin m) K := Matrix.of fun i j => M (.inr (.inr i)) (.inl j)
@[expose] def tAA (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => M (.inr (.inr i)) (.inr (.inr j))
@[expose] def tAF (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin 2) (Fin m) K := Matrix.of fun i j => M (.inr (.inr i)) (.inr (.inl j))
@[expose] def tFE (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => M (.inr (.inl i)) (.inl j)
@[expose] def tFA (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin m) (Fin 2) K := Matrix.of fun i j => M (.inr (.inl i)) (.inr (.inr j))
@[expose] def tFF (M : Matrix (Idx m) (Idx m) K) : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => M (.inr (.inl i)) (.inr (.inl j))

theorem blk3_toBlk (M : Matrix (Idx m) (Idx m) K) :
    blk3 (tEE M) (tEA M) (tEF M) (tAE M) (tAA M) (tAF M) (tFE M) (tFA M) (tFF M) = M := by
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;> rfl

theorem blk3_mulVec (EE EA EF AE AA AF FE FA FF) (x y : Fin m → K) (z : Fin 2 → K) :
    (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) *ᵥ vec x y z =
      vec (EE *ᵥ x + EA *ᵥ z + EF *ᵥ y) (FE *ᵥ x + FA *ᵥ z + FF *ᵥ y) (AE *ᵥ x + AA *ᵥ z + AF *ᵥ y) := by
  funext a
  rcases a with i | i | i <;>
    simp only [blk3, vec, Matrix.mulVec, dotProduct, Pi.add_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr] <;>
    first | abel | (rw [add_comm, add_assoc, add_comm]; abel) | ring

theorem mulVec_vec (M : Matrix (Idx m) (Idx m) K) (x y : Fin m → K) (z : Fin 2 → K) :
    M *ᵥ vec x y z = vec (tEE M *ᵥ x + tEA M *ᵥ z + tEF M *ᵥ y) (tFE M *ᵥ x + tFA M *ᵥ z + tFF M *ᵥ y)
      (tAE M *ᵥ x + tAA M *ᵥ z + tAF M *ᵥ y) := by
  conv_lhs => rw [← blk3_toBlk M]
  exact blk3_mulVec _ _ _ _ _ _ _ _ _ x y z

theorem tEE_blk3 (EE EA EF AE AA AF FE FA FF) :
    tEE (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = EE := rfl
theorem tEA_blk3 (EE EA EF AE AA AF FE FA FF) :
    tEA (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = EA := rfl
theorem tEF_blk3 (EE EA EF AE AA AF FE FA FF) :
    tEF (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = EF := rfl
theorem tAE_blk3 (EE EA EF AE AA AF FE FA FF) :
    tAE (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = AE := rfl
theorem tAA_blk3 (EE EA EF AE AA AF FE FA FF) :
    tAA (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = AA := rfl
theorem tAF_blk3 (EE EA EF AE AA AF FE FA FF) :
    tAF (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = AF := rfl
theorem tFE_blk3 (EE EA EF AE AA AF FE FA FF) :
    tFE (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = FE := rfl
theorem tFA_blk3 (EE EA EF AE AA AF FE FA FF) :
    tFA (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = FA := rfl
theorem tFF_blk3 (EE EA EF AE AA AF FE FA FF) :
    tFF (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) = FF := rfl

/-- Product of two block matrices (blocks of `M * N` for arbitrary `M N`). -/
theorem mul_blocks (M N : Matrix (Idx m) (Idx m) K) :
    M * N = blk3 (tEE M * tEE N + tEA M * tAE N + tEF M * tFE N)
      (tEE M * tEA N + tEA M * tAA N + tEF M * tFA N)
      (tEE M * tEF N + tEA M * tAF N + tEF M * tFF N)
      (tAE M * tEE N + tAA M * tAE N + tAF M * tFE N)
      (tAE M * tEA N + tAA M * tAA N + tAF M * tFA N)
      (tAE M * tEF N + tAA M * tAF N + tAF M * tFF N)
      (tFE M * tEE N + tFA M * tAE N + tFF M * tFE N)
      (tFE M * tEA N + tFA M * tAA N + tFF M * tFA N)
      (tFE M * tEF N + tFA M * tAF N + tFF M * tFF N) := by
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, blk3, tEE, tEA, tEF, tAE, tAA, tAF, tFE, tFA,
      tFF, Matrix.add_apply, Matrix.of_apply] <;> ring

/-- The quadratic form on the anisotropic plane. -/
@[expose] def QA (b c : K) (z : Fin 2 → K) : K := z 0 ^ 2 + b * z 0 * z 1 + c * z 1 ^ 2

/-- Gram matrix of the polar form on the anisotropic plane. -/
@[expose] def JA (b c : K) : Matrix (Fin 2) (Fin 2) K := !![2, b; b, 2 * c]

theorem QA_add (b c : K) (z w : Fin 2 → K) :
    QA b c (z + w) = QA b c z + QA b c w + z ⬝ᵥ (JA b c *ᵥ w) := by
  simp [QA, JA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem Q_vec (b c : K) (x y : Fin m → K) (z : Fin 2 → K) :
    Q m K b c (vec x y z) = x ⬝ᵥ y + QA b c z := by
  simp [Q, CFSG.MatrixModel.minusQuadCore, vec, dotProduct, QA, add_assoc]

/-- Isometry in block coordinates. -/
theorem iso_blocks (b c : K) (g : GL (Idx m) K) :
    g ∈ Iso m K b c ↔ ∀ (x y : Fin m → K) (z : Fin 2 → K),
      (tEE (g : Matrix (Idx m) (Idx m) K) *ᵥ x + tEA (g : Matrix (Idx m) (Idx m) K) *ᵥ z + tEF (g : Matrix (Idx m) (Idx m) K) *ᵥ y) ⬝ᵥ
        (tFE (g : Matrix (Idx m) (Idx m) K) *ᵥ x + tFA (g : Matrix (Idx m) (Idx m) K) *ᵥ z + tFF (g : Matrix (Idx m) (Idx m) K) *ᵥ y) +
      QA b c (tAE (g : Matrix (Idx m) (Idx m) K) *ᵥ x + tAA (g : Matrix (Idx m) (Idx m) K) *ᵥ z + tAF (g : Matrix (Idx m) (Idx m) K) *ᵥ y)
        = x ⬝ᵥ y + QA b c z := by
  rw [mem_Iso_iff]
  constructor
  · intro h x y z
    have := h (vec x y z)
    rw [mulVec_vec, Q_vec, Q_vec] at this
    exact this
  · intro h v
    have hv : v = vec (fun i => v (.inl i)) (fun i => v (.inr (.inl i))) (fun i => v (.inr (.inr i))) := by
      funext a; rcases a with i | i | i <;> rfl
    rw [hv, mulVec_vec, Q_vec, Q_vec]
    exact h _ _ _

end CFSG.LeanEval.Ore.OmegaMinus
