module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Cell lemma, core linear algebra (S-P1)

Given `B, D` over a field with an involution `σ`, `(B;D)` of full column rank and
`B^† D + D^† B = 0`, there is a skew-hermitian `S` with `D + S B` invertible.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] (σ : K →+* K)

/-- conjugate transpose (generic index types) -/
@[expose] def adjM {m n : Type} (M : Matrix m n K) : Matrix n m K := (M.map σ).transpose

variable {σ}

theorem adjM_mul {l m n : Type} [Fintype m] (A : Matrix l m K) (B : Matrix m n K) :
    adjM σ (A * B) = adjM σ B * adjM σ A := by
  have : (A * B).map σ = A.map σ * B.map σ := by
    ext i j; simp [Matrix.mul_apply, map_sum]
  simp [adjM, this, Matrix.transpose_mul]

theorem adjM_add {m n : Type} (A B : Matrix m n K) : adjM σ (A + B) = adjM σ A + adjM σ B := by
  ext i j; simp [adjM]

theorem adjM_neg {m n : Type} (A : Matrix m n K) : adjM σ (-A) = - adjM σ A := by
  ext i j; simp [adjM]

theorem adjM_sub {m n : Type} (A B : Matrix m n K) : adjM σ (A - B) = adjM σ A - adjM σ B := by
  ext i j; simp [adjM]

theorem adjM_zero {m n : Type} : adjM σ (0 : Matrix m n K) = 0 := by
  ext i j; simp [adjM]

theorem adjM_smul {m n : Type} (c : K) (A : Matrix m n K) :
    adjM σ (c • A) = σ c • adjM σ A := by
  ext i j; simp [adjM]

theorem adjM_one {m : Type} [DecidableEq m] : adjM σ (1 : Matrix m m K) = 1 := by
  ext i j; simp [adjM, Matrix.one_apply, eq_comm]

theorem adjM_adjM (hσ : ∀ x, σ (σ x) = x) {m n : Type} (A : Matrix m n K) :
    adjM σ (adjM σ A) = A := by
  ext i j; simp [adjM, hσ]

theorem adjM_fromBlocks {a b c d : Type} (A : Matrix a c K) (B : Matrix a d K)
    (C : Matrix b c K) (D : Matrix b d K) :
    adjM σ (fromBlocks A B C D) = fromBlocks (adjM σ A) (adjM σ C) (adjM σ B) (adjM σ D) := by
  simp [adjM, fromBlocks_map, fromBlocks_transpose]

/-- the rank normal form `diag(1,0)` -/
@[expose] def Nrm (K : Type) [Field K] (α β : Type) [DecidableEq α] : Matrix (α ⊕ β) (α ⊕ β) K :=
  fromBlocks 1 0 0 0

/-- the reduced statement: `B = diag(1,0)` -/
theorem core_normal {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hσ : ∀ x, σ (σ x) = x) (c : K) (hc0 : c ≠ 0) (hc : σ c = -c)
    (D : Matrix (α ⊕ β) (α ⊕ β) K)
    (hskew : adjM σ (Nrm K α β) * D + adjM σ D * Nrm K α β = 0)
    (hfull : ∀ x : α ⊕ β → K, (Nrm K α β).mulVec x = 0 → D.mulVec x = 0 → x = 0) :
    ∃ S : Matrix (α ⊕ β) (α ⊕ β) K, adjM σ S = -S ∧ IsUnit (D + S * Nrm K α β) := by
  obtain ⟨D11, D12, D21, D22, rfl⟩ : ∃ D11 D12 D21 D22, D = fromBlocks D11 D12 D21 D22 :=
    ⟨D.toBlocks₁₁, D.toBlocks₁₂, D.toBlocks₂₁, D.toBlocks₂₂, (fromBlocks_toBlocks D).symm⟩
  have h1 : adjM σ (Nrm K α β) = Nrm K α β := by
    rw [Nrm, adjM_fromBlocks]; simp [adjM_one, adjM]
  rw [h1] at hskew
  simp only [Nrm, adjM_fromBlocks, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, adjM_one] at hskew
  rw [← fromBlocks_zero, fromBlocks_inj] at hskew
  obtain ⟨hs11, hD12, -, -⟩ := hskew
  have hD22 : IsUnit D22 := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro y y' h
    have hx : (Sum.elim (0 : α → K) (y - y')) = 0 := by
      apply hfull
      · ext (i | j) <;> simp [Nrm, fromBlocks_mulVec]
      · ext (i | j)
        · simp [fromBlocks_mulVec, hD12, ← mulVec_sub]
        · simp [fromBlocks_mulVec, mulVec_sub, h]
    ext j
    have := congrFun hx (Sum.inr j)
    simpa [sub_eq_zero] using this
  refine ⟨fromBlocks (c • 1 - D11) (adjM σ D21) (-D21) 0, ?_, ?_⟩
  · have hn : ∀ (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K),
        -fromBlocks A B C D = fromBlocks (-A) (-B) (-C) (-D) := by
      intros; ext (i | i) (j | j) <;> simp
    rw [adjM_fromBlocks, hn, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [adjM_sub, adjM_smul, adjM_one, hc, neg_sub, neg_smul, eq_neg_of_add_eq_zero_right hs11]
      abel
    · simp [adjM_neg]
    · simp [adjM_neg, adjM_adjM hσ]
    · simp [adjM_zero]
  · have : D12 = 0 := hD12
    subst this
    have e : fromBlocks D11 0 D21 D22 + fromBlocks (c • 1 - D11) (adjM σ D21) (-D21) 0 *
        Nrm K α β = fromBlocks (c • (1 : Matrix α α K)) 0 0 D22 := by
      simp only [Nrm, fromBlocks_multiply, fromBlocks_add]
      simp
    rw [e, isUnit_iff_isUnit_det, det_fromBlocks_zero₁₂]
    refine IsUnit.mul ?_ ((isUnit_iff_isUnit_det _).1 hD22)
    simp [hc0]

end CFSG.LeanEval.Ore.SUn.Cell
