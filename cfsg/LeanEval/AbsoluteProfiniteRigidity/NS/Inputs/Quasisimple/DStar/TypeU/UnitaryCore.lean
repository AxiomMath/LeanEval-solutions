module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.WitnessCore
public import CFSG.LieType.Universal.Unitary.Basic

/-!
# Unitary Heisenberg pairs: matrix level (node `qs-dstar-typeU-witness`)

Unitarity for the identity Gram matrix: `conjTr σ M * M = 1`.
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeU

open Matrix CFSG.LieType.Universal.Unitary NikolovSegal.Quasisimple.DStar.TypeA

variable {F : Type*} [Field F] (σ : F ≃+* F)

theorem conjTr_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    conjTr σ A i j = σ (A j i) := rfl

theorem uni_mul {n : ℕ} {X Y : Matrix (Fin n) (Fin n) F} (hX : conjTr σ X * X = 1)
    (hY : conjTr σ Y * Y = 1) : conjTr σ (X * Y) * (X * Y) = 1 := by
  rw [conjTr_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (conjTr σ X), hX, Matrix.one_mul, hY]

theorem uni_mono {d : ℕ} [NeZero d] {f : Fin d → Fin d} (hf : Function.Injective f)
    {w : Fin d → F} (hw : ∀ j, σ (w j) * w j = 1) : conjTr σ (mono f w) * mono f w = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTr_apply, mono, of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (f i)]
    · simp [hw]
    · intro k _ hk; simp [hk]
    · simp
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : k = f i
    · have : k ≠ f j := fun h2 => hij (hf (h1.symm.trans h2))
      simp [this]
    · simp [h1]

theorem uni_diagonal {d : ℕ} {δ : Fin d → F} (hδ : ∀ j, σ (δ j) * δ j = 1) :
    conjTr σ (diagonal δ) * diagonal δ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTr_apply, diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [hδ]
  · simp [hij, Ne.symm hij]

theorem Gm_mul (h : ℕ) [NeZero h] (a b a' b' : F) :
    Gm F h a b * Gm F h a' b' = Gm F h (a * a' - b * b') (a * b' + b * a') := by
  rw [Gm_eq_kronecker, Gm_eq_kronecker, Gm_eq_kronecker, submatrix_mul_equiv, ← mul_kronecker_mul,
    Matrix.mul_one]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem conjTr_Gm (h : ℕ) [NeZero h] (a b : F) :
    conjTr σ (Gm F h a b) = Gm F h (σ a) (-σ b) := by
  ext x y
  rw [conjTr_apply]
  obtain ⟨x, rfl⟩ := (psi h).symm.surjective x
  obtain ⟨y, rfl⟩ := (psi h).symm.surjective y
  simp only [Gm_eq_kronecker, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  fin_cases x1 <;> fin_cases y1 <;> by_cases hx : x2 = y2 <;> simp [hx, one_apply, eq_comm]

theorem Gm_one (h : ℕ) [NeZero h] : Gm F h 1 0 = 1 := by
  simp [Gm]

theorem uni_Gm (h : ℕ) [NeZero h] (a b : F) (h1 : σ a * a + σ b * b = 1)
    (h2 : σ a * b - σ b * a = 0) : conjTr σ (Gm F h a b) * Gm F h a b = 1 := by
  rw [conjTr_Gm, Gm_mul]
  have : σ a * a - -σ b * b = 1 := by linear_combination h1
  have h3 : σ a * b + -σ b * a = 0 := by linear_combination h2
  rw [this, h3, Gm_one]

end NikolovSegal.Quasisimple.DStar.TypeU
