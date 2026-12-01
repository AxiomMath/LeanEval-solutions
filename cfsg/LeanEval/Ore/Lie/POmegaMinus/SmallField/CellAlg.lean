module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Blk

/-!
# Algebra for the cell lemma: identities forced by the isometry condition (blocks of `h₁`, `EE = 1`)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem eq_of_dot_fm {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (M : Matrix n k K) (h : ∀ (x : n → K) (z : k → K), x ⬝ᵥ (M *ᵥ z) = 0) : M = 0 := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one] using this

section alg
variable (b c : K) {C' F W : Matrix (Fin m) (Fin m) K} {E' Z : Matrix (Fin m) (Fin 2) K}
  {D : Matrix (Fin 2) (Fin m) K} {N : Matrix (Fin 2) (Fin 2) K} {Y : Matrix (Fin 2) (Fin m) K}

/-- the matrix `G` with `x ⬝ G z = -B(Dx, z)`. -/
@[expose] def Gm (b c : K) (D : Matrix (Fin 2) (Fin m) K) : Matrix (Fin m) (Fin 2) K := -(Dᵀ * JA b c)

theorem dot_Gm (D : Matrix (Fin 2) (Fin m) K) (x : Fin m → K) (z : Fin 2 → K) :
    x ⬝ᵥ (Gm b c D *ᵥ z) = -((D *ᵥ x) ⬝ᵥ (JA b c *ᵥ z)) := by
  simp only [Gm, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem QA_zero (b c : K) : QA b c 0 = 0 := by simp [QA]

theorem cell_i0 (hI : ∀ (x y : Fin m → K) (z : Fin 2 → K),
      (x + E' *ᵥ z + C' *ᵥ y) ⬝ᵥ (F *ᵥ x + Z *ᵥ z + W *ᵥ y) + QA b c (D *ᵥ x + N *ᵥ z + Y *ᵥ y)
        = x ⬝ᵥ y + QA b c z) (x : Fin m → K) :
    x ⬝ᵥ (F *ᵥ x) + QA b c (D *ᵥ x) = 0 := by
  have := hI x 0 0
  simpa [QA_zero] using this

theorem cell_ip (hI : ∀ (x y : Fin m → K) (z : Fin 2 → K),
      (x + E' *ᵥ z + C' *ᵥ y) ⬝ᵥ (F *ᵥ x + Z *ᵥ z + W *ᵥ y) + QA b c (D *ᵥ x + N *ᵥ z + Y *ᵥ y)
        = x ⬝ᵥ y + QA b c z) (x x' : Fin m → K) :
    x ⬝ᵥ (F *ᵥ x') + x' ⬝ᵥ (F *ᵥ x) + (D *ᵥ x) ⬝ᵥ (JA b c *ᵥ (D *ᵥ x')) = 0 := by
  have h1 := cell_i0 b c hI (x + x')
  have h2 := cell_i0 b c hI x
  have h3 := cell_i0 b c hI x'
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h1
  rw [QA_add] at h1
  linear_combination h1 - h2 - h3

theorem cell_Zc (hI : ∀ (x y : Fin m → K) (z : Fin 2 → K),
      (x + E' *ᵥ z + C' *ᵥ y) ⬝ᵥ (F *ᵥ x + Z *ᵥ z + W *ᵥ y) + QA b c (D *ᵥ x + N *ᵥ z + Y *ᵥ y)
        = x ⬝ᵥ y + QA b c z) (x : Fin m → K) (z : Fin 2 → K) :
    x ⬝ᵥ (Z *ᵥ z) + (E' *ᵥ z) ⬝ᵥ (F *ᵥ x) + (D *ᵥ x) ⬝ᵥ (JA b c *ᵥ (N *ᵥ z)) = 0 := by
  have h1 := hI x 0 z
  have h2 := hI x 0 0
  have h3 := hI 0 0 z
  simp only [Matrix.mulVec_zero, add_zero, zero_add, dotProduct_zero, zero_dotProduct, QA_zero] at h1 h2 h3
  rw [QA_add, add_dotProduct, dotProduct_add, dotProduct_add] at h1
  linear_combination h1 - h2 - h3

theorem cell_Wc (hI : ∀ (x y : Fin m → K) (z : Fin 2 → K),
      (x + E' *ᵥ z + C' *ᵥ y) ⬝ᵥ (F *ᵥ x + Z *ᵥ z + W *ᵥ y) + QA b c (D *ᵥ x + N *ᵥ z + Y *ᵥ y)
        = x ⬝ᵥ y + QA b c z) (x y : Fin m → K) :
    x ⬝ᵥ (W *ᵥ y) + (C' *ᵥ y) ⬝ᵥ (F *ᵥ x) + (D *ᵥ x) ⬝ᵥ (JA b c *ᵥ (Y *ᵥ y)) = x ⬝ᵥ y := by
  have h1 := hI x y 0
  have h2 := hI x 0 0
  have h3 := hI 0 y 0
  simp only [Matrix.mulVec_zero, add_zero, zero_add, dotProduct_zero, zero_dotProduct, QA_zero] at h1 h2 h3
  rw [QA_add, add_dotProduct, dotProduct_add, dotProduct_add] at h1
  linear_combination h1 - h2 - h3

theorem cell_Zid (hI : ∀ (x y : Fin m → K) (z : Fin 2 → K),
      (x + E' *ᵥ z + C' *ᵥ y) ⬝ᵥ (F *ᵥ x + Z *ᵥ z + W *ᵥ y) + QA b c (D *ᵥ x + N *ᵥ z + Y *ᵥ y)
        = x ⬝ᵥ y + QA b c z) (hN : N = 1 + D * E') : Z = F * E' + Gm b c D := by
  rw [← sub_eq_zero]
  apply eq_of_dot_fm
  intro x z
  have h1 := cell_Zc b c hI x z
  have h2 := cell_ip b c hI x (E' *ᵥ z)
  have h3 := dot_Gm b c D x z
  rw [hN] at h1
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub] at h1 ⊢
  rw [h3]
  linear_combination h1 - h2

theorem cell_Wid (hI : ∀ (x y : Fin m → K) (z : Fin 2 → K),
      (x + E' *ᵥ z + C' *ᵥ y) ⬝ᵥ (F *ᵥ x + Z *ᵥ z + W *ᵥ y) + QA b c (D *ᵥ x + N *ᵥ z + Y *ᵥ y)
        = x ⬝ᵥ y + QA b c z) : W = F * C' + Gm b c D * (Y - D * C') + 1 := by
  rw [← sub_eq_zero]
  apply eq_of_dot_fm
  intro x y
  have h1 := cell_Wc b c hI x y
  have h2 := cell_ip b c hI x (C' *ᵥ y)
  have h3 := dot_Gm b c D x ((Y - D * C') *ᵥ y)
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub] at h1 h3 ⊢
  rw [h3]
  linear_combination h1 - h2

end alg
end CFSG.LeanEval.Ore.OmegaMinus
