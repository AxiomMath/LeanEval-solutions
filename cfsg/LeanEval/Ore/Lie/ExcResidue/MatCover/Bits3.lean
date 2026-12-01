module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Blocks
public import LeanEval.Ore.Lie.ExcResidue.MatCover.PolyL
public import LeanEval.Ore.Lie.ExcResidue.MatCover.F3Poly
public import LeanEval.Ore.Lie.ExcResidue.MatCover.DetComp
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Decidable normal form `Nstd3` over `ZMod 3`

A key `k = m * 16 + e` stands for the block `compMat ((toPoly3 m)^e)`.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL

namespace CFSG.LeanEval.Ore.ExcResidue.F3

/-- Coefficient list of the polynomial of a key. -/
@[expose] def kPolyL (k : ℕ) : List (ZMod 3) := lpow (unpack3 (k / 16)) (k % 16)

/-- Degree of the polynomial of a key. -/
@[expose] def wt (k : ℕ) : ℕ := (kPolyL k).length - 1

/-- Determinant of the companion block of a key. -/
@[expose] def dK (k : ℕ) : ZMod 3 := (-1) ^ wt k * (kPolyL k).getD 0 0

@[expose] def cmBits3 (k : ℕ) : Matrix (Fin (wt k)) (Fin (wt k)) (ZMod 3) :=
  Matrix.of fun i j => cmEntry (wt k) (fun t => (kPolyL k).getD t 0) i j

/-- Matrix over `ZMod 3` from rows of naturals. -/
@[expose] def m3Mat (n : ℕ) (rows : List (List ℕ)) : Matrix (Fin n) (Fin n) (ZMod 3) :=
  Matrix.of fun i j => (((rows.getD i []).getD j 0 : ℕ) : ZMod 3)

/-- Standard form attached to a family of keys. -/
@[expose] def Nstd3 {r : ℕ} (key : Fin r → ℕ) (n : ℕ) (h : ∑ j, wt (key j) = n) :
    Matrix (Fin n) (Fin n) (ZMod 3) :=
  (Matrix.blockDiagonal' fun j => cmBits3 (key j)).submatrix
    ((finSigmaFinEquiv.trans (finCongr h)).symm) ((finSigmaFinEquiv.trans (finCongr h)).symm)

lemma block_eq_Nstd3 {n r : ℕ} (F : Fin r → (ZMod 3)[X]) (key : Fin r → ℕ)
    (hF : ∀ j, F j = toPolyL (kPolyL (key j))) (hnd : ∀ j, (F j).natDegree = wt (key j))
    (σ : Fin n ≃ Σ j, Fin (F j).natDegree) :
    ∃ h : ∑ j, wt (key j) = n, ∃ ρ : Equiv.Perm (Fin n),
      (Matrix.blockDiagonal' fun j => compMat (F j)).submatrix σ σ =
        (Nstd3 key n h).submatrix ρ ρ := by
  have h : ∑ j, wt (key j) = n := by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin, Fintype.card_sigma] at this
    rw [this]; exact Finset.sum_congr rfl fun j _ => (hnd j).symm
  let θ : (Σ j, Fin (F j).natDegree) ≃ Σ j, Fin (wt (key j)) :=
    Equiv.sigmaCongrRight fun j => finCongr (hnd j)
  let e : (Σ j, Fin (wt (key j))) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  refine ⟨h, σ.trans (θ.trans e), ?_⟩
  have hb := blocks_congr (K := ZMod 3) (fun j => compMat (F j)) (fun j => cmBits3 (key j)) hnd
    (fun j a b => by
      rw [compMat_eq_cmEntry]
      show _ = cmEntry (wt (key j)) (fun t => (kPolyL (key j)).getD t 0)
        ((Fin.cast (hnd j) a : Fin _) : ℕ) ((Fin.cast (hnd j) b : Fin _) : ℕ)
      simp only [Fin.val_cast, hnd j]
      congr 1
      funext t
      rw [hF j, coeff_toPolyL])
  rw [hb]
  ext x y
  have hk : ∀ x, e.symm ((σ.trans (θ.trans e)) x) = θ (σ x) := fun x => e.symm_apply_apply _
  simp only [Nstd3, Matrix.submatrix_apply]
  show _ = Matrix.blockDiagonal' (fun j => cmBits3 (key j)) (e.symm ((σ.trans (θ.trans e)) x))
    (e.symm ((σ.trans (θ.trans e)) y))
  rw [hk, hk]

/-- Determinant of a block-diagonal matrix of companion matrices. -/
lemma det_blocks {n r : ℕ} (F : Fin r → (ZMod 3)[X]) (hm : ∀ j, (F j).Monic)
    (σ : Fin n ≃ Σ j, Fin (F j).natDegree) :
    ((Matrix.blockDiagonal' fun j => compMat (F j)).submatrix σ σ).det =
      ∏ j, ((-1) ^ (F j).natDegree * (F j).coeff 0) := by
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun j _ => det_compMat (F j) (hm j)

end CFSG.LeanEval.Ore.ExcResidue.F3
