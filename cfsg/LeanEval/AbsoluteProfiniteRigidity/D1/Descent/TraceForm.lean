module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# D1 node FNL, F3: the trace form on `M₂(L)`

Four matrices in `M₂(L)` are linearly independent iff their Gram matrix for the (nondegenerate,
symmetric) trace form `(X, Y) ↦ tr (X Y)` is invertible; then they form a basis and the
coordinates of `Y` are given by `Gram⁻¹ · (tr (Y Xⱼ))ⱼ`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- The Gram matrix of four matrices for the trace form. -/
def gram {L : Type} [Field L] (X : Fin 4 → Matrix (Fin 2) (Fin 2) L) : Matrix (Fin 4) (Fin 4) L :=
  Matrix.of fun i j => (X i * X j).trace

/-- The index equivalence `Fin 2 × Fin 2 ≃ Fin 4`. -/
def e4 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- Flattening of a `2 × 2` matrix into `Fin 4 → L`. -/
def flatL (L : Type) [Field L] : Matrix (Fin 2) (Fin 2) L →ₗ[L] (Fin 4 → L) where
  toFun Y a := Y (e4.symm a).1 (e4.symm a).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate formula for `flatL`: the `a`-th coordinate of `Y` is the corresponding entry. -/
@[simp] theorem flatL_apply (L : Type) [Field L] (Y : Matrix (Fin 2) (Fin 2) L) (a : Fin 4) :
    flatL L Y a = Y (e4.symm a).1 (e4.symm a).2 := rfl

/-- `flatL L` is injective. -/
theorem flatL_injective (L : Type) [Field L] : Function.Injective (flatL L) := by
  intro Y Z h
  ext p q
  have := congrFun h (e4 (p, q))
  simpa using this

/-- The matrix whose columns are the flattened `X i`. -/
def flat {L : Type} [Field L] (X : Fin 4 → Matrix (Fin 2) (Fin 2) L) : Matrix (Fin 4) (Fin 4) L :=
  Matrix.of fun a i => flatL L (X i) a

/-- Transposition of the flattened index. -/
def flatSwap : Equiv.Perm (Fin 4) :=
  e4.symm.trans ((Equiv.prodComm (Fin 2) (Fin 2)).trans e4)

/-- The Gram matrix factors as `(flat X)ᵀ * (flat X).submatrix flatSwap id`. -/
theorem gram_eq {L : Type} [Field L] (X : Fin 4 → Matrix (Fin 2) (Fin 2) L) :
    gram X = (flat X)ᵀ * (flat X).submatrix flatSwap id := by
  ext i j
  simp only [gram, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, flat, flatSwap,
    Matrix.transpose_apply, Matrix.submatrix_apply, id, flatL_apply]
  rw [← e4.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, mul_comm, Equiv.trans_apply]

/-- `det (gram X) = ± (det (flat X))²`, with the sign that of `flatSwap`. -/
theorem det_gram_eq {L : Type} [Field L] (X : Fin 4 → Matrix (Fin 2) (Fin 2) L) :
    (gram X).det = (Equiv.Perm.sign flatSwap : ℤ) * (flat X).det ^ 2 := by
  rw [gram_eq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute]
  ring

/-- Four matrices in `M₂(L)` are linearly independent iff the determinant of their Gram matrix is nonzero. -/
theorem linearIndependent_iff_det_gram {L : Type} [Field L] (X : Fin 4 → Matrix (Fin 2) (Fin 2) L) :
    LinearIndependent L X ↔ (gram X).det ≠ 0 := by
  have h1 : LinearIndependent L X ↔ LinearIndependent L (fun i => (flat X).col i) := by
    constructor
    · intro h
      exact h.map' (flatL L) (LinearMap.ker_eq_bot.2 (flatL_injective L))
    · intro h
      exact LinearIndependent.of_comp (flatL L) h
  rw [h1, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, det_gram_eq]
  have : ((Equiv.Perm.sign flatSwap : ℤ) : L) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign flatSwap) with h | h <;> simp [h]
  simp [this, pow_eq_zero_iff]

/-- If the Gram matrix is invertible, `Y` expands in the basis `X` with coefficients `Gram⁻¹ · (tr (Y Xⱼ))ⱼ`. -/
theorem expand_gram {L : Type} [Field L] (X : Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (hX : (gram X).det ≠ 0) (Y : Matrix (Fin 2) (Fin 2) L) :
    Y = ∑ i, (∑ j, (gram X)⁻¹ i j * (Y * X j).trace) • X i := by
  have hli := (linearIndependent_iff_det_gram X).2 hX
  have hspan : Submodule.span L (Set.range X) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    simp [Module.finrank_matrix]
  set G := gram X with hG
  have hGs : ∀ i k, G i k = G k i := fun i k => by
    simp only [hG, gram, Matrix.of_apply]
    exact Matrix.trace_mul_comm _ _
  have hGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_ne_zero).2 hX)
  set Z : Matrix (Fin 2) (Fin 2) L := ∑ i, (∑ j, G⁻¹ i j * (Y * X j).trace) • X i with hZ
  have hk : ∀ k, ((Y - Z) * X k).trace = 0 := by
    intro k
    have h1 : (Z * X k).trace = ∑ i, (∑ j, G⁻¹ i j * (Y * X j).trace) * G i k := by
      simp only [hZ, Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul,
        smul_eq_mul]
      rfl
    have h2 : ∑ i, (∑ j, G⁻¹ i j * (Y * X j).trace) * G i k = (Y * X k).trace := by
      simp_rw [Finset.sum_mul, hGs _ k]
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i, G⁻¹ i j * (Y * X j).trace * G k i = (G * G⁻¹) k j * (Y * X j).trace := by
        intro j
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [this, hGinv, Matrix.one_apply]
      simp
    rw [sub_mul, Matrix.trace_sub, h1, h2, sub_self]
  let f : Matrix (Fin 2) (Fin 2) L →ₗ[L] L :=
    (Matrix.traceLinearMap (Fin 2) L L) ∘ₗ (LinearMap.mulLeft L (Y - Z))
  have hf : Submodule.span L (Set.range X) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hk k
  rw [hspan] at hf
  have hW : Y - Z = 0 := by
    ext p q
    have := hf (Submodule.mem_top (x := Matrix.single q p (1 : L)))
    fin_cases p <;> fin_cases q <;>
      simpa [f, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply] using this
  exact sub_eq_zero.1 hW

end AbsoluteProfiniteRigidity.Submission.D1
