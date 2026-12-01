module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Basic
public import CFSG.Open.StatedDefs

/-!
# The symplectic group `StatedSp n K`: parabolic elements (node `wSp-basic`)

`u S = [[1,S],[0,1]]`, `l S = [[1,0],[S,1]]` (`S` symmetric) and `d a = diag(a, a⁻ᵀ)`, as elements
of `CFSG.Open.StatedSp n K`, with the conjugation relations of the Siegel parabolic.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Sp

open Matrix CFSG.Open

variable {n : ℕ} {K : Type} [Field K]

/-- The Gram matrix of `StatedSp`. -/
@[expose] def Jm (n : ℕ) (K : Type) [Field K] : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks 0 1 (-1) 0

/-- `Mᵀ J M = J`. -/
@[expose] def IsSympM (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  Mᵀ * Jm n K * M = Jm n K

theorem IsSympM.mul {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hM : IsSympM M)
    (hN : IsSympM N) : IsSympM (M * N) := by
  unfold IsSympM at *
  rw [transpose_mul]
  calc Nᵀ * Mᵀ * Jm n K * (M * N) = Nᵀ * (Mᵀ * Jm n K * M) * N := by simp only [Matrix.mul_assoc]
    _ = Jm n K := by rw [hM, hN]

theorem IsSympM.of_mul_eq_one {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (h1 : M * N = 1)
    (h2 : N * M = 1) (hM : IsSympM M) : IsSympM N := by
  unfold IsSympM at *
  have e : Nᵀ * (Mᵀ * Jm n K * M) * N = Nᵀ * Jm n K * N := by rw [hM]
  have e2 : Nᵀ * (Mᵀ * Jm n K * M) * N = (Nᵀ * Mᵀ) * Jm n K * (M * N) := by
    simp only [Matrix.mul_assoc]
  rw [e2, ← transpose_mul, h1, transpose_one] at e
  simpa using e.symm

/-- The group of matrices `A` (units) with `Aᵀ J A = J`. -/
@[expose] def spSub (n : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n ⊕ Fin n) K) where
  carrier := {A | IsSympM (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)}
  mul_mem' := fun hA hB => IsSympM.mul hA hB
  one_mem' := by
    show IsSympM (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    unfold IsSympM; simp
  inv_mem' := by
    intro A hA
    exact IsSympM.of_mul_eq_one (by rw [← Units.val_mul]; simp) (by rw [← Units.val_mul]; simp) hA

theorem mem_spSub {A : GL (Fin n ⊕ Fin n) K} :
    A ∈ spSub n K ↔ IsSympM (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :=
  Iff.rfl

theorem statedSp_eq : StatedSp n K = spSub n K := by
  unfold StatedSp
  exact Subgroup.closure_eq (spSub n K)


section blocks

variable (A B C D : Matrix (Fin n) (Fin n) K)

theorem isSympM_fromBlocks (h1 : Aᵀ * C = Cᵀ * A) (h2 : Bᵀ * D = Dᵀ * B)
    (h3 : Aᵀ * D - Cᵀ * B = 1) : IsSympM (fromBlocks A B C D) := by
  unfold IsSympM Jm
  rw [fromBlocks_transpose]
  simp only [fromBlocks_multiply]
  rw [fromBlocks_inj]
  have h3t : Dᵀ * A - Bᵀ * C = 1 := by
    have := congrArg transpose h3
    simpa [transpose_sub, transpose_mul] using this
  have e3 := sub_eq_iff_eq_add.mp h3
  have e3t := sub_eq_iff_eq_add.mp h3t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h1]
  · simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero]
    rw [neg_mul, e3]; abel
  · simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero, neg_mul]
    rw [e3t]; abel
  · simp [h2]

theorem Jm_mul_Jm : Jm n K * Jm n K = -1 := by
  unfold Jm
  rw [fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul]
  rw [← fromBlocks_one, fromBlocks_neg]
  simp

theorem IsSympM.mul_J_transpose {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K}
    (hM : IsSympM M) : M * Jm n K * Mᵀ = Jm n K := by
  have hJ := Jm_mul_Jm (n := n) (K := K)
  have h1 : (-(Jm n K) * Mᵀ * Jm n K) * M = 1 := by
    have : (-(Jm n K) * Mᵀ * Jm n K) * M = -(Jm n K) * (Mᵀ * Jm n K * M) := by
      simp only [Matrix.mul_assoc]
    rw [this, hM, Matrix.neg_mul, hJ]; simp
  have h2 := mul_eq_one_comm.mp h1
  have h3 : M * (-(Jm n K) * Mᵀ * Jm n K) * (-(Jm n K)) = -(Jm n K) := by
    rw [h2, Matrix.one_mul]
  have h4 : M * (-(Jm n K) * Mᵀ * Jm n K) * (-(Jm n K)) = M * Jm n K * Mᵀ * (Jm n K * Jm n K) := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [h4, hJ, Matrix.mul_neg, Matrix.mul_one] at h3
  exact neg_injective h3

theorem sympM_blocks (h : IsSympM (fromBlocks A B C D)) :
    Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 ∧
      A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = 1 := by
  have h' := h.mul_J_transpose
  unfold IsSympM Jm at h
  unfold Jm at h'
  rw [fromBlocks_transpose] at h h'
  simp only [fromBlocks_multiply, fromBlocks_inj] at h h'
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero, neg_mul,
    Matrix.zero_mul, Matrix.one_mul] at h h'
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (neg_add_eq_zero.mp a1).symm
  · exact (neg_add_eq_zero.mp a4).symm
  · rw [sub_eq_neg_add]; exact a2
  · exact (neg_add_eq_zero.mp b1).symm
  · exact (neg_add_eq_zero.mp b4).symm
  · rw [sub_eq_neg_add]; exact b2

end blocks

/-- Build an element of `StatedSp` from a symplectic matrix with a two-sided inverse. -/
@[expose] def mkSp (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (h1 : M * N = 1)
    (h2 : N * M = 1) (hM : IsSympM M) : StatedSp n K :=
  ⟨⟨M, N, h1, h2⟩, by rw [statedSp_eq]; exact hM⟩

@[simp] theorem mkSp_coe (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (h1 : M * N = 1)
    (h2 : N * M = 1) (hM : IsSympM M) :
    (((mkSp M N h1 h2 hM : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = M := rfl

/-- The matrix of an element of `StatedSp`. -/
@[expose] def mat (g : StatedSp n K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  ((g : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)

@[simp] theorem mat_mkSp (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (h1 : M * N = 1)
    (h2 : N * M = 1) (hM : IsSympM M) : mat (mkSp M N h1 h2 hM) = M := rfl

theorem mat_mul (g h : StatedSp n K) : mat (g * h) = mat g * mat h := rfl

theorem mat_one : mat (1 : StatedSp n K) = 1 := rfl

theorem mat_injective : Function.Injective (mat : StatedSp n K → _) := by
  intro g h e
  exact Subtype.ext (Units.ext e)

theorem isSympM_mat (g : StatedSp n K) : IsSympM (mat g) := by
  have : (g : GL (Fin n ⊕ Fin n) K) ∈ spSub n K := by rw [← statedSp_eq]; exact g.2
  exact this

theorem mat_inv_mul (g : StatedSp n K) : mat g⁻¹ * mat g = 1 := by
  rw [← mat_mul]; simp [mat_one]

theorem mul_mat_inv (g : StatedSp n K) : mat g * mat g⁻¹ = 1 := by
  rw [← mat_mul]; simp [mat_one]

section elements

variable (S T : Matrix (Fin n) (Fin n) K)

/-- `u S = [[1,S],[0,1]]`. -/
@[expose] def uSp (S : Matrix (Fin n) (Fin n) K) (hS : Sᵀ = S) : StatedSp n K :=
  mkSp (fromBlocks 1 S 0 1) (fromBlocks 1 (-S) 0 1)
    (by rw [fromBlocks_multiply]; simp [fromBlocks_one])
    (by rw [fromBlocks_multiply]; simp [fromBlocks_one])
    (isSympM_fromBlocks _ _ _ _ (by simp) (by simp [hS]) (by simp))

/-- `l S = [[1,0],[S,1]]`. -/
@[expose] def lSp (S : Matrix (Fin n) (Fin n) K) (hS : Sᵀ = S) : StatedSp n K :=
  mkSp (fromBlocks 1 0 S 1) (fromBlocks 1 0 (-S) 1)
    (by rw [fromBlocks_multiply]; simp [fromBlocks_one])
    (by rw [fromBlocks_multiply]; simp [fromBlocks_one])
    (isSympM_fromBlocks _ _ _ _ (by simp [hS]) (by simp) (by simp))

theorem mat_uSp (hS : Sᵀ = S) : mat (uSp S hS) = fromBlocks 1 S 0 1 := rfl
theorem mat_lSp (hS : Sᵀ = S) : mat (lSp S hS) = fromBlocks 1 0 S 1 := rfl

theorem uSp_mul (hS : Sᵀ = S) (hT : Tᵀ = T) :
    uSp S hS * uSp T hT = uSp (S + T) (by rw [transpose_add, hS, hT]) := by
  apply mat_injective
  rw [mat_mul, mat_uSp, mat_uSp, mat_uSp, fromBlocks_multiply]
  simp [add_comm]

theorem lSp_mul (hS : Sᵀ = S) (hT : Tᵀ = T) :
    lSp S hS * lSp T hT = lSp (S + T) (by rw [transpose_add, hS, hT]) := by
  apply mat_injective
  rw [mat_mul, mat_lSp, mat_lSp, mat_lSp, fromBlocks_multiply]
  simp

theorem uSp_zero : uSp (0 : Matrix (Fin n) (Fin n) K) (by simp) = 1 := by
  apply mat_injective
  rw [mat_uSp, mat_one]; simp [fromBlocks_one]

theorem lSp_zero : lSp (0 : Matrix (Fin n) (Fin n) K) (by simp) = 1 := by
  apply mat_injective
  rw [mat_lSp, mat_one]; simp [fromBlocks_one]

theorem uSp_inv (hS : Sᵀ = S) : (uSp S hS)⁻¹ = uSp (-S) (by rw [transpose_neg, hS]) := by
  rw [inv_eq_iff_mul_eq_one, uSp_mul]
  convert uSp_zero using 2 <;> simp

theorem lSp_inv (hS : Sᵀ = S) : (lSp S hS)⁻¹ = lSp (-S) (by rw [transpose_neg, hS]) := by
  rw [inv_eq_iff_mul_eq_one, lSp_mul]
  convert lSp_zero using 2 <;> simp

/-- `d a = diag(a, a⁻ᵀ)`. -/
@[expose] def dSp : GL (Fin n) K →* StatedSp n K where
  toFun a := mkSp (fromBlocks (a : Matrix (Fin n) (Fin n) K) 0 0 ((a⁻¹ : GL (Fin n) K) :
    Matrix (Fin n) (Fin n) K)ᵀ)
    (fromBlocks ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) 0 0 (a :
      Matrix (Fin n) (Fin n) K)ᵀ)
    (by
      rw [fromBlocks_multiply]
      simp [← transpose_mul, ← Units.val_mul, fromBlocks_one])
    (by
      rw [fromBlocks_multiply]
      simp [← transpose_mul, ← Units.val_mul, fromBlocks_one])
    (isSympM_fromBlocks _ _ _ _ (by simp) (by simp) (by
      simp [← transpose_mul, ← Units.val_mul]))
  map_one' := by
    apply mat_injective
    simp [mat_one, fromBlocks_one]
  map_mul' a b := by
    apply mat_injective
    rw [mat_mul]
    simp [fromBlocks_multiply, _root_.mul_inv_rev, transpose_mul]

theorem mat_dSp (a : GL (Fin n) K) : mat (dSp a) = fromBlocks (a : Matrix (Fin n) (Fin n) K) 0 0
    ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl

theorem GL_mul_inv (a : GL (Fin n) K) :
    (a : Matrix (Fin n) (Fin n) K) * ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul]; simp

theorem GL_inv_mul (a : GL (Fin n) K) :
    ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (a : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul]; simp

theorem dSp_mul_uSp (a : GL (Fin n) K) (hS : Sᵀ = S) :
    dSp a * uSp S hS = uSp ((a : Matrix (Fin n) (Fin n) K) * S * (a : Matrix (Fin n) (Fin n) K)ᵀ)
      (by rw [transpose_mul, transpose_mul, hS, transpose_transpose, Matrix.mul_assoc]) *
        dSp a := by
  apply mat_injective
  rw [mat_mul, mat_mul, mat_dSp, mat_uSp, mat_uSp, fromBlocks_multiply, fromBlocks_multiply]
  have h1 := GL_mul_inv a
  have h2 : (a : Matrix (Fin n) (Fin n) K)ᵀ * ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      = 1 := by rw [← transpose_mul, GL_inv_mul, transpose_one]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h2]
  simp

theorem dSp_mul_lSp (a : GL (Fin n) K) (hS : Sᵀ = S) :
    dSp a * lSp S hS = lSp (((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * S *
        ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
      (by rw [transpose_mul, transpose_mul, hS, transpose_transpose, Matrix.mul_assoc]) *
        dSp a := by
  apply mat_injective
  rw [mat_mul, mat_mul, mat_dSp, mat_lSp, mat_lSp, fromBlocks_multiply, fromBlocks_multiply]
  have h1 := GL_inv_mul a
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero]
  congr 1
  rw [Matrix.mul_assoc _ _ (a : Matrix (Fin n) (Fin n) K), h1, Matrix.mul_one]

end elements

end NikolovSegal.Quasisimple.Width.Sp
