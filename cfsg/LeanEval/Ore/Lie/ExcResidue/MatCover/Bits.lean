module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Blocks
public import LeanEval.Ore.Lie.ExcResidue.MatCover.F2Poly
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Decidable normal form `Nstd` of a block-diagonal matrix of companion matrices over `ZMod 2`

A *key* `k = m * 16 + e` stands for the block `compMat ((toPoly m)^e)`.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Companion matrix of the bit-polynomial `M`. -/
@[expose] def cmBits (M : ℕ) : Matrix (Fin M.log2) (Fin M.log2) (ZMod 2) :=
  Matrix.of fun i j =>
    (if (i : ℕ) = j + 1 then 1 else 0) + (if (j : ℕ) + 1 = M.log2 then (if M.testBit i then 1 else 0) else 0)

/-- Matrix from a list of row bitmasks. -/
@[expose] def bitMat (n : ℕ) (rows : List ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if (rows.getD i 0).testBit j then 1 else 0

/-- The polynomial bits of a key. -/
@[expose] def kPoly (k : ℕ) : ℕ := ppow (k / 16) (k % 16)

/-- The weight (degree) of a key. -/
@[expose] def wt (k : ℕ) : ℕ := (kPoly k).log2

/-- Standard form attached to a family of keys. -/
@[expose] def Nstd {r : ℕ} (key : Fin r → ℕ) (n : ℕ) (h : ∑ j, wt (key j) = n) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  (Matrix.blockDiagonal' fun j => cmBits (kPoly (key j))).submatrix
    ((finSigmaFinEquiv.trans (finCongr h)).symm) ((finSigmaFinEquiv.trans (finCongr h)).symm)

/-- Entry formula of a companion matrix, on plain naturals. -/
@[expose] def cmE (d : ℕ) (c : ℕ → ZMod 2) (i j : ℕ) : ZMod 2 :=
  (if i = j + 1 then 1 else 0) + (if j + 1 = d then c i else 0)

lemma compMat_eq_cmE (f : (ZMod 2)[X]) (a b : Fin f.natDegree) :
    compMat f a b = cmE f.natDegree f.coeff a b := by
  have : ∀ x : ZMod 2, -x = x := by decide
  simp only [compMat, cmE, Matrix.of_apply, this]

lemma cmBits_eq_cmE (M : ℕ) (a b : Fin M.log2) :
    cmBits M a b = cmE M.log2 (fun i => if M.testBit i then 1 else 0) a b := rfl

/-- A block-diagonal matrix of bit-polynomial companion matrices is a permutation conjugate of
`Nstd`. -/
lemma block_eq_Nstd {n r : ℕ} (F : Fin r → (ZMod 2)[X]) (key : Fin r → ℕ)
    (hF : ∀ j, F j = toPoly (kPoly (key j))) (hne : ∀ j, kPoly (key j) ≠ 0)
    (σ : Fin n ≃ Σ j, Fin (F j).natDegree) :
    ∃ h : ∑ j, wt (key j) = n, ∃ ρ : Equiv.Perm (Fin n),
      (Matrix.blockDiagonal' fun j => compMat (F j)).submatrix σ σ = (Nstd key n h).submatrix ρ ρ := by
  have hd : ∀ j, (F j).natDegree = wt (key j) := fun j => by
    rw [hF j, natDegree_toPoly (hne j)]; rfl
  have hco : ∀ j i, (F j).coeff i = if (kPoly (key j)).testBit i then 1 else 0 := fun j i => by
    rw [hF j, coeff_toPoly]
  have h : ∑ j, wt (key j) = n := by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin, Fintype.card_sigma] at this
    rw [this]; exact Finset.sum_congr rfl fun j _ => (hd j).symm ▸ rfl
  let θ : (Σ j, Fin (F j).natDegree) ≃ Σ j, Fin (wt (key j)) :=
    Equiv.sigmaCongrRight fun j => finCongr (hd j)
  let e : (Σ j, Fin (wt (key j))) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  refine ⟨h, σ.trans (θ.trans e), ?_⟩
  have hb := blocks_congr (K := ZMod 2) (fun j => compMat (F j)) (fun j => cmBits (kPoly (key j))) hd
    (fun j a b => by
      rw [compMat_eq_cmE, cmBits_eq_cmE]
      simp only [Fin.val_cast, hd j]
      congr 1
      · funext i; exact hco j i)
  rw [hb]
  ext x y
  have hk : ∀ x, e.symm ((σ.trans (θ.trans e)) x) = θ (σ x) := fun x => e.symm_apply_apply _
  simp only [Nstd, Matrix.submatrix_apply]
  show _ = Matrix.blockDiagonal' (fun j => cmBits (kPoly (key j))) (e.symm ((σ.trans (θ.trans e)) x))
    (e.symm ((σ.trans (θ.trans e)) y))
  rw [hk, hk]
  rfl

end CFSG.LeanEval.Ore.ExcResidue
