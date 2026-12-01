module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Diagonalisation and triangular factorisation

A matrix with `n` distinct eigenvalues is diagonalisable (with an eigenbasis of determinant `1`),
and an `L U` product with diagonal `β` is a commutator in `SL`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix
open scoped commutatorElement

variable {K : Type*} [Field K]

/-- A matrix with `n` distinct eigenvalues `β i` is diagonalisable. -/
theorem exists_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (β : ι → K)
    (hβ : Function.Injective β) (h : ∀ i, (M - scalar ι (β i)).det = 0) :
    ∃ X : (Matrix ι ι K)ˣ, M * (X : Matrix ι ι K) = (X : Matrix ι ι K) * diagonal β := by
  have h1 : ∀ i, ∃ v : ι → K, v ≠ 0 ∧ M *ᵥ v = β i • v := by
    intro i
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 (h i)
    refine ⟨v, hv0, ?_⟩
    have : (M - scalar ι (β i)) *ᵥ v = M *ᵥ v - β i • v := by
      rw [Matrix.sub_mulVec]; simp
    rw [this] at hv
    exact sub_eq_zero.1 hv
  choose v hv0 hv using h1
  have hli : LinearIndependent K v := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) β hβ v ?_
    intro i
    refine ⟨?_, hv0 i⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa using hv i
  let X : Matrix ι ι K := Matrix.of fun r i => v i r
  have hX : LinearIndependent K X.col := by
    have : X.col = v := by ext i r; rfl
    rw [this]; exact hli
  have hu : IsUnit X := Matrix.linearIndependent_cols_iff_isUnit.1 hX
  refine ⟨hu.unit, ?_⟩
  ext r i
  simp only [IsUnit.unit_spec]
  have e1 : (M * X) r i = (M *ᵥ v i) r := by
    simp [X, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e1, hv i]
  simp [X, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]


/-- Eigenbasis with `det X = 1`. -/
theorem exists_eigenbasis_det_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι K) (β : ι → K)
    (hβ : Function.Injective β) (h : ∀ i, (M - scalar ι (β i)).det = 0) :
    ∃ X : Matrix ι ι K, X.det = 1 ∧ M * X = X * diagonal β := by
  obtain ⟨X, hX⟩ := exists_eigenbasis M β hβ h
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hdet : (X : Matrix ι ι K).det ≠ 0 := by
    have := X.isUnit
    exact (Matrix.isUnit_iff_isUnit_det _).1 this |>.ne_zero
  set s : K := (X : Matrix ι ι K).det⁻¹ with hs
  let u : ι → K := Function.update 1 i0 s
  have hu : (diagonal u).det = s := by
    rw [det_diagonal]
    rw [Finset.prod_eq_single i0]
    · simp [u]
    · intro b _ hb; simp [u, Function.update_of_ne hb]
    · simp
  refine ⟨(X : Matrix ι ι K) * diagonal u, ?_, ?_⟩
  · rw [det_mul, hu, hs]; field_simp
  · rw [← mul_assoc, hX, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext i; exact mul_comm _ _

theorem M_eq_of_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (M X D : Matrix ι ι K)
    (hX : X.det = 1) (h : M * X = X * D) : M = X * D * X.adjugate := by
  have : X * X.adjugate = 1 := by rw [mul_adjugate, hX]; simp
  calc M = M * (X * X.adjugate) := by rw [this, mul_one]
    _ = (M * X) * X.adjugate := by rw [mul_assoc]
    _ = X * D * X.adjugate := by rw [h]

theorem det_sub_scalar_lower {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (M : Matrix ι ι K) (hM : M.IsLowerTriangular) (β : ι → K) (hd : ∀ i, M i i = β i) (i : ι) :
    (M - scalar ι (β i)).det = 0 := by
  have hT : (M - scalar ι (β i)).IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := hab
    simp [hM hab, scalar_apply, diagonal_apply_ne _ (ne_of_lt hab')]
  rw [det_of_isLowerTriangular _ hT]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hd])

theorem det_sub_scalar_upper {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (M : Matrix ι ι K) (hM : M.IsUpperTriangular) (β : ι → K) (hd : ∀ i, M i i = β i) (i : ι) :
    (M - scalar ι (β i)).det = 0 := by
  have hT : (M - scalar ι (β i)).IsUpperTriangular := by
    intro a b hab
    have hab' : b < a := hab
    simp [hM hab, scalar_apply, diagonal_apply_ne _ (ne_of_gt hab')]
  rw [det_of_upperTriangular hT]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hd])

/-- `L U` is a commutator in `SL`, when `L` is lower triangular with diagonal `β` and `U` upper
triangular with diagonal `β⁻¹`, `β` injective with product one. -/
theorem exists_comm_of_lower_upper {n : ℕ} [NeZero n] (β : Fin n → K)
    (hβ : Function.Injective β) (hβ0 : ∀ i, β i ≠ 0) (hprod : ∏ i, β i = 1)
    (L U : Matrix (Fin n) (Fin n) K) (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hLd : ∀ i, L i i = β i) (hUd : ∀ i, U i i = (β i)⁻¹) :
    ∃ g h : Matrix.SpecialLinearGroup (Fin n) K,
      ((⁅g, h⁆ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = L * U := by
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hinv : Function.Injective (fun i => (β i)⁻¹) := fun a b hab => hβ (inv_injective hab)
  obtain ⟨X, hXd, hX⟩ := exists_eigenbasis_det_one L β hβ (det_sub_scalar_lower L hL β hLd)
  obtain ⟨Y, hYd, hY⟩ := exists_eigenbasis_det_one U (fun i => (β i)⁻¹) hinv
    (det_sub_scalar_upper U hU _ hUd)
  have hLe := M_eq_of_eigen L X _ hXd hX
  have hUe := M_eq_of_eigen U Y _ hYd hY
  let Xs : Matrix.SpecialLinearGroup (Fin n) K := ⟨X, hXd⟩
  let Ys : Matrix.SpecialLinearGroup (Fin n) K := ⟨Y, hYd⟩
  let Ds : Matrix.SpecialLinearGroup (Fin n) K := ⟨diagonal β, by simp [det_diagonal, hprod]⟩
  let Dis : Matrix.SpecialLinearGroup (Fin n) K :=
    ⟨diagonal (fun i => (β i)⁻¹), by simp [det_diagonal, Finset.prod_inv_distrib, hprod]⟩
  have hDi : Ds⁻¹ = Dis := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    show diagonal β * diagonal (fun i => (β i)⁻¹) = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hβ0 i)
  refine ⟨Xs * Ds * Xs⁻¹, Ys * Xs⁻¹, ?_⟩
  have key : (⁅Xs * Ds * Xs⁻¹, Ys * Xs⁻¹⁆ : Matrix.SpecialLinearGroup (Fin n) K) =
      (Xs * Ds * Xs⁻¹) * (Ys * Ds⁻¹ * Ys⁻¹) := by
    rw [commutatorElement_def]; group
  rw [key, hDi]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  rw [hLe, hUe]

end CFSG.LeanEval.Ore
