module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ConjUOdd
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Rank-one algebra for the odd Heisenberg moves (leaf (II))
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the Hermitian pairing of two columns -/
@[expose] def sp (σ : K →+* K) (a b : Matrix (Fin m) (Fin 1) K) : K := (adjM σ a * b) 0 0

theorem adjM_apply00 (N : Matrix (Fin 1) (Fin 1) K) : adjM σ N 0 0 = σ (N 0 0) := by
  simp [adjM]

theorem sp_sigma (hσ : ∀ x, σ (σ x) = x) (a b : Matrix (Fin m) (Fin 1) K) :
    σ (sp σ a b) = sp σ b a := by
  unfold sp
  rw [← adjM_apply00, adjM_mul, adjM_adjM hσ]

theorem sp_mulvec (a b : Matrix (Fin m) (Fin 1) K) (M : Matrix (Fin m) (Fin m) K) :
    sp σ (M * a) b = sp σ a (adjM σ M * b) := by
  unfold sp; rw [adjM_mul, Matrix.mul_assoc]

theorem sp_add_right (a b c : Matrix (Fin m) (Fin 1) K) : sp σ a (b + c) = sp σ a b + sp σ a c := by
  unfold sp; rw [Matrix.mul_add]; rfl

theorem sp_smul_right (a b : Matrix (Fin m) (Fin 1) K) (c : K) : sp σ a (c • b) = c * sp σ a b := by
  unfold sp; rw [Matrix.mul_smul]; rfl

theorem sp_neg_right (a b : Matrix (Fin m) (Fin 1) K) : sp σ a (-b) = - sp σ a b := by
  unfold sp; rw [Matrix.mul_neg]; rfl

theorem mul_unit_col (Y : Matrix (Fin m) (Fin 1) K) (N : Matrix (Fin 1) (Fin 1) K) :
    Y * N = N 0 0 • Y := by
  ext i j
  have : j = 0 := Subsingleton.elim _ _
  subst this
  simp [Matrix.mul_apply, mul_comm]

/-- `κ + σκ + ρ σρ = 0` -/
theorem kappa_rel (hσ : ∀ x, σ (σ x) = x) (T : Matrix (Fin m) (Fin m) K)
    (Y2 : Matrix (Fin m) (Fin 1) K) (hT : T + adjM σ T = -(Y2 * adjM σ Y2))
    (p : Matrix (Fin m) (Fin 1) K) :
    sp σ p (T * p) + σ (sp σ p (T * p)) + sp σ p Y2 * σ (sp σ p Y2) = 0 := by
  rw [sp_sigma hσ, sp_mulvec, ← sp_add_right]
  have h1 : T * p + adjM σ T * p = -(Y2 * (adjM σ Y2 * p)) := by
    rw [← Matrix.add_mul, hT, Matrix.neg_mul, Matrix.mul_assoc]
  rw [h1, sp_neg_right, mul_unit_col, sp_smul_right]
  have : (adjM σ Y2 * p) 0 0 = σ (sp σ p Y2) := by rw [sp_sigma hσ]; rfl
  rw [this]; ring

theorem col_mul_adj_ne_zero {a p : Matrix (Fin m) (Fin 1) K} (ha : a ≠ 0) (hp : p ≠ 0) :
    a * adjM σ p ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, a i 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (by ext r c; have : c = 0 := Subsingleton.elim _ _; subst this; exact hc r)
  obtain ⟨j, hj⟩ : ∃ j, p j 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp (by ext r c; have : c = 0 := Subsingleton.elim _ _; subst this; exact hc r)
  have := congrFun (congrFun h i) j
  simp [Matrix.mul_apply, adjM] at this
  rcases this with h1 | h1
  · exact hi h1
  · exact hj h1

theorem det_one_add_col_adj (e p : Matrix (Fin m) (Fin 1) K) :
    (1 + e * adjM σ p).det = 1 + sp σ p e := by
  rw [Matrix.det_one_add_mul_comm]
  have : (1 + adjM σ p * e : Matrix (Fin 1) (Fin 1) K) = Matrix.of fun _ _ => 1 + sp σ p e := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simp [sp]
  rw [this, Matrix.det_unique]
  simp

end CFSG.LeanEval.Ore.SUn.Cell
