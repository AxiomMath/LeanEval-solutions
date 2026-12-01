module

public import LeanEval.Ore.Lie.POmegaPlus.Normalizes
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Peeling the hyperbolic pair `(e₀, f₀)`: the block embedding of the rank-`n` model into rank `n+1`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

/-- `(Fin (n+1) ⊕ Fin (n+1)) ≃ (Fin n ⊕ Fin n) ⊕ Bool`; `false ↦ e₀`, `true ↦ f₀`. -/
@[expose] def splitP (n : ℕ) : (Fin (n + 1) ⊕ Fin (n + 1)) ≃ (Fin n ⊕ Fin n) ⊕ Bool where
  toFun
    | .inl i => Fin.cases (.inr false) (fun j => .inl (.inl j)) i
    | .inr i => Fin.cases (.inr true) (fun j => .inl (.inr j)) i
  invFun
    | .inl (.inl j) => .inl j.succ
    | .inl (.inr j) => .inr j.succ
    | .inr false => .inl 0
    | .inr true => .inr 0
  left_inv := by
    rintro (i | i)
    · cases i using Fin.cases <;> simp
    · cases i using Fin.cases <;> simp
  right_inv := by
    rintro ((j | j) | _ | _) <;> simp

/-- Index of the coordinate `a` of the sub-model. -/
@[expose] def epsP (n : ℕ) (a : Fin n ⊕ Fin n) : Fin (n + 1) ⊕ Fin (n + 1) :=
  (splitP n).symm (.inl a)

theorem epsP_inl (n : ℕ) (j : Fin n) : epsP n (.inl j) = .inl j.succ := rfl
theorem epsP_inr (n : ℕ) (j : Fin n) : epsP n (.inr j) = .inr j.succ := rfl

/-- The block embedding of matrices (identity on `e₀, f₀`). -/
@[expose] noncomputable def embMatP (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K →* Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K where
  toFun M := (Matrix.fromBlocks M 0 0 (1 : Matrix Bool Bool K)).submatrix (splitP n) (splitP n)
  map_one' := by
    show (Matrix.fromBlocks (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) 0 0 (1 : Matrix Bool Bool K)).submatrix
      (splitP n) (splitP n) = 1
    rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  map_mul' M N := by
    have h : (Matrix.fromBlocks (M * N) 0 0 (1 : Matrix Bool Bool K)) =
        Matrix.fromBlocks M 0 0 (1 : Matrix Bool Bool K) *
          Matrix.fromBlocks N 0 0 (1 : Matrix Bool Bool K) := by
      rw [Matrix.fromBlocks_multiply]; simp
    show (Matrix.fromBlocks (M * N) 0 0 (1 : Matrix Bool Bool K)).submatrix
      (splitP n) (splitP n) = (Matrix.fromBlocks M 0 0 (1 : Matrix Bool Bool K)).submatrix
      (splitP n) (splitP n) * (Matrix.fromBlocks N 0 0 (1 : Matrix Bool Bool K)).submatrix
      (splitP n) (splitP n)
    rw [h, Matrix.submatrix_mul_equiv _ _ (splitP n) (splitP n) (splitP n)]

/-- Block embedding on `GL`. -/
@[expose] noncomputable def embGLP (n : ℕ) : GL (Fin n ⊕ Fin n) K →* GL (Fin (n + 1) ⊕ Fin (n + 1)) K :=
  Units.map (embMatP n)

theorem embGLP_val (n : ℕ) (g : GL (Fin n ⊕ Fin n) K) :
    ((embGLP n g : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) : Matrix _ _ K) =
      (Matrix.fromBlocks (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) 0 0
        (1 : Matrix Bool Bool K)).submatrix (splitP n) (splitP n) := rfl

theorem splitP_epsP' (n : ℕ) (b : Fin n ⊕ Fin n) : splitP n (epsP n b) = .inl b := by
  simp [epsP]
theorem splitP_e0' (n : ℕ) : splitP n (.inl 0) = .inr false := by simp [splitP]
theorem splitP_f0' (n : ℕ) : splitP n (.inr 0) = .inr true := by simp [splitP]

/-- Splitting the quadratic form: `Q_{n+1}(v) = v(e₀) v(f₀) + Q_n(v ∘ ε)`. -/
theorem quadP_split (n : ℕ) (x : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    StatedQuadPlus (n + 1) K x = x (.inl 0) * x (.inr 0) + StatedQuadPlus n K (fun b => x (epsP n b)) := by
  simp only [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
  rw [Fin.sum_univ_succ]
  simp [epsP_inl, epsP_inr]

theorem embMatP_mulVec (n : ℕ) (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (v : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    ((Matrix.fromBlocks g 0 0 (1 : Matrix Bool Bool K)).submatrix (splitP n) (splitP n)) *ᵥ v =
      fun a => (Sum.elim (g *ᵥ (fun b => v (epsP n b))) (fun c : Bool => v ((splitP n).symm (.inr c))))
        (splitP n a) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have : v ∘ (splitP n).symm = Sum.elim (fun b => v (epsP n b))
      (fun c : Bool => v ((splitP n).symm (.inr c))) := by
    ext (b | b) <;> rfl
  rw [this, Matrix.fromBlocks_mulVec]
  funext a
  simp

theorem embGLP_mem_iso (n : ℕ) {g : GL (Fin n ⊕ Fin n) K} (hg : g ∈ isoGrp (StatedQuadPlus n K)) :
    embGLP n g ∈ isoGrp (StatedQuadPlus (n + 1) K) := by
  rw [mem_isoGrp_iff] at hg ⊢
  intro v
  set w := ((Matrix.fromBlocks (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) 0 0
    (1 : Matrix Bool Bool K)).submatrix (splitP n) (splitP n)) *ᵥ v with hw
  rw [embGLP_val, ← hw, quadP_split, quadP_split]
  have h0 : w (.inl 0) = v (.inl 0) := by
    rw [hw, embMatP_mulVec]; dsimp only; rw [splitP_e0']; rfl
  have h1 : w (.inr 0) = v (.inr 0) := by
    rw [hw, embMatP_mulVec]; dsimp only; rw [splitP_f0']; rfl
  have h2 : (fun b => w (epsP n b)) = g *ᵥ (fun b => v (epsP n b)) := by
    funext b
    rw [hw, embMatP_mulVec]; dsimp only; rw [splitP_epsP']; rfl
  rw [h0, h1, h2, hg]

end CFSG.LeanEval.Ore
