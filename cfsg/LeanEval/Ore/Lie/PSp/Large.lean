module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Lie.EllersGordeev
public import LeanEval.Ore.Lie.PSp.Torus
public import LeanEval.Ore.Lie.PSp.Gauss

public section

namespace CFSG.LeanEval.Ore.PSpTorus

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

lemma uU_mul (b b' : Matrix (Fin n) (Fin n) K) : uU b * uU b' = uU (b + b') := by
  simp [uU, Matrix.fromBlocks_multiply, add_comm]

lemma uL_mul (c c' : Matrix (Fin n) (Fin n) K) : uL c * uL c' = uL (c + c') := by
  simp [uL, Matrix.fromBlocks_multiply, add_comm]

lemma uU_zero : uU (0 : Matrix (Fin n) (Fin n) K) = 1 := by
  simp [uU, Matrix.fromBlocks_one]

lemma uL_zero : uL (0 : Matrix (Fin n) (Fin n) K) = 1 := by
  simp [uL, Matrix.fromBlocks_one]

lemma spGL_one : spGL (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (by simp [IsSp]) = 1 := by
  apply Subtype.ext; apply Units.ext; rfl

lemma spGL_uU_inv {b : Matrix (Fin n) (Fin n) K} (hb : bᵀ = b) :
    (spGL (uU b) (isSp_uU hb))⁻¹ = spGL (uU (-b)) (isSp_uU (by simp [hb])) :=
  spGL_inv _ _ (by rw [uU_mul]; simp [uU_zero])

lemma spGL_uL_inv {c : Matrix (Fin n) (Fin n) K} (hc : cᵀ = c) :
    (spGL (uL c) (isSp_uL hc))⁻¹ = spGL (uL (-c)) (isSp_uL (by simp [hc])) :=
  spGL_inv _ _ (by rw [uL_mul]; simp [uL_zero])

/-- Upper unipotent radical of the Siegel parabolic. -/
@[expose] def Usub (n : ℕ) (K : Type) [Field K] : Subgroup (StatedSp n K) where
  carrier := {g | ∃ b, ∃ hb : bᵀ = b, g = spGL (uU b) (isSp_uU hb)}
  one_mem' := ⟨0, by simp, by rw [← spGL_one]; exact spGL_ext _ _ uU_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
    exact ⟨b + b', by simp [hb, hb'], by rw [spGL_mul]; exact spGL_ext _ _ (uU_mul _ _)⟩
  inv_mem' := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨-b, by simp [hb], spGL_uU_inv hb⟩

/-- Lower unipotent radical. -/
@[expose] def Vsub (n : ℕ) (K : Type) [Field K] : Subgroup (StatedSp n K) where
  carrier := {g | ∃ c, ∃ hc : cᵀ = c, g = spGL (uL c) (isSp_uL hc)}
  one_mem' := ⟨0, by simp, by rw [← spGL_one]; exact spGL_ext _ _ uL_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
    exact ⟨b + b', by simp [hb, hb'], by rw [spGL_mul]; exact spGL_ext _ _ (uL_mul _ _)⟩
  inv_mem' := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨-b, by simp [hb], spGL_uL_inv hb⟩


section diag
variable {l : Fin n → K} (hl : ∀ i, l i ≠ 0)
include hl

lemma diag_inv_mul : Matrix.diagonal l * Matrix.diagonal (fun i => (l i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; simp [hl i]

lemma diag_inv_mul' : Matrix.diagonal (fun i => (l i)⁻¹) * Matrix.diagonal l = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; simp [hl i]

lemma conjU (b' : Matrix (Fin n) (Fin n) K) :
    uU (-b') * dm l * uU b' * dm (fun i => (l i)⁻¹) =
      uU (Matrix.diagonal l * b' * Matrix.diagonal l - b') := by
  have h1 := diag_inv_mul hl
  have h2 := diag_inv_mul' hl
  simp only [uU, dm, Matrix.fromBlocks_multiply, inv_inv, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
    h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simp only [h2, Matrix.mul_one, sub_eq_add_neg]
  congr 2
  rw [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc b', h2, Matrix.mul_one, Matrix.mul_assoc]

lemma conjL (c' : Matrix (Fin n) (Fin n) K) :
    dm l * uL c' * dm (fun i => (l i)⁻¹) * uL (-c') =
      uL (Matrix.diagonal (fun i => (l i)⁻¹) * c' * Matrix.diagonal (fun i => (l i)⁻¹) - c') := by
  have h1 := diag_inv_mul hl
  have h2 := diag_inv_mul' hl
  simp only [uL, dm, Matrix.fromBlocks_multiply, inv_inv, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
    h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [sub_eq_add_neg]; simp

lemma dm_mul_dm : dm l * dm (fun i => (l i)⁻¹) = 1 := by
  have h1 := diag_inv_mul hl
  have h2 := diag_inv_mul' hl
  simp only [dm, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, inv_inv, h1, h2, Matrix.fromBlocks_one]

/-- the torus element -/
@[expose] def Hel : StatedSp n K := spGL (dm l) (isSp_dm hl)

lemma Hel_inv : (Hel hl)⁻¹ = spGL (dm (fun i => (l i)⁻¹)) (isSp_dm (by simpa using hl)) :=
  spGL_inv _ _ (dm_mul_dm hl)

variable (hll : ∀ i j, l i * l j ≠ 1)
include hll

lemma hU_G {b : Matrix (Fin n) (Fin n) K} (hb : bᵀ = b) :
    ∃ b', ∃ hb' : b'ᵀ = b', (spGL (uU b') (isSp_uU hb'))⁻¹ * Hel hl * spGL (uU b') (isSp_uU hb') *
      (Hel hl)⁻¹ = spGL (uU b) (isSp_uU hb) := by
  have hb' : (Matrix.of fun i j => b i j / (l i * l j - 1))ᵀ =
      Matrix.of fun i j => b i j / (l i * l j - 1) := by
    ext i j
    have := congrFun (congrFun hb i) j
    simp only [Matrix.transpose_apply, Matrix.of_apply] at this ⊢
    rw [this, mul_comm (l j)]
  refine ⟨_, hb', ?_⟩
  rw [spGL_uU_inv hb', Hel_inv, Hel, spGL_mul, spGL_mul, spGL_mul]
  refine spGL_ext _ _ ((conjU hl _).trans (congrArg uU ?_))
  ext i j
  have h0 : l i * l j - 1 ≠ 0 := sub_ne_zero.2 (hll i j)
  have key : l i * (b i j / (l i * l j - 1)) * l j - b i j / (l i * l j - 1) = b i j := by
    field_simp
    try ring
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  linear_combination key

lemma hV_G {c : Matrix (Fin n) (Fin n) K} (hc : cᵀ = c) :
    ∃ c', ∃ hc' : c'ᵀ = c', Hel hl * spGL (uL c') (isSp_uL hc') * (Hel hl)⁻¹ *
      (spGL (uL c') (isSp_uL hc'))⁻¹ = spGL (uL c) (isSp_uL hc) := by
  have hc' : (Matrix.of fun i j => c i j / ((l i)⁻¹ * (l j)⁻¹ - 1))ᵀ =
      Matrix.of fun i j => c i j / ((l i)⁻¹ * (l j)⁻¹ - 1) := by
    ext i j
    have := congrFun (congrFun hc i) j
    simp only [Matrix.transpose_apply, Matrix.of_apply] at this ⊢
    rw [this, mul_comm (l j)⁻¹]
  refine ⟨_, hc', ?_⟩
  rw [spGL_uL_inv hc', Hel_inv, Hel, spGL_mul, spGL_mul, spGL_mul]
  refine spGL_ext _ _ ((conjL hl _).trans (congrArg uL ?_))
  ext i j
  have h0 : (l i)⁻¹ * (l j)⁻¹ - 1 ≠ 0 := by
    intro h
    apply hll i j
    have hi := hl i
    have hj := hl j
    field_simp at h
    linear_combination -h
  have key : (l i)⁻¹ * (c i j / ((l i)⁻¹ * (l j)⁻¹ - 1)) * (l j)⁻¹ -
      c i j / ((l i)⁻¹ * (l j)⁻¹ - 1) = c i j := by
    rw [show (l i)⁻¹ * (c i j / ((l i)⁻¹ * (l j)⁻¹ - 1)) * (l j)⁻¹ =
      ((l i)⁻¹ * (l j)⁻¹) * (c i j / ((l i)⁻¹ * (l j)⁻¹ - 1)) by ring]
    generalize (l i)⁻¹ * (l j)⁻¹ = a at h0 ⊢
    field_simp
    try ring
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  linear_combination key

end diag

end CFSG.LeanEval.Ore.PSpTorus
