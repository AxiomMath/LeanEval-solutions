module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.F16Poly
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Blocks

/-!
# Keys and their matrices over `GF16`

A *key* `k = m * 16 + e` stands for the block `compMat ((toPoly16 m)^e)`; `m` is the base-16 code of
a monic irreducible polynomial.  Coefficients of the power are computed with list polynomials.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL CFSG.LeanEval.Ore.ExcResidue.F16

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Coefficient list of the polynomial of a key. -/
@[expose] def kcoef (k : ℕ) : List GF16 := lpow (unpack16 (k / 16)) (k % 16)

/-- The weight (degree) of a key. -/
@[expose] def wt16 (k : ℕ) : ℕ := (kcoef k).length - 1

/-- Cheap weight of a key: `deg p * e`. -/
@[expose] def wtc16 (k : ℕ) : ℕ := ((unpack16 (k / 16)).length - 1) * (k % 16)

/-- Cheap constant coefficient of a key. -/
@[expose] def detc16 (k : ℕ) : GF16 := ((unpack16 (k / 16)).getD 0 0) ^ (k % 16)

/-- Companion matrix of the polynomial of a key. -/
@[expose] def cmB16 (k : ℕ) : Matrix (Fin (wt16 k)) (Fin (wt16 k)) GF16 :=
  Matrix.of fun i j => cmEntry (wt16 k) (fun i => (kcoef k).getD i 0) i j

/-- Matrix from a list of rows, each row a base-16 numeral (little endian columns). -/
@[expose] def bitMat16 (n : ℕ) (rows : List ℕ) : Matrix (Fin n) (Fin n) GF16 :=
  Matrix.of fun i j => GF16.ofN ((rows.getD i 0 / 16 ^ (j : ℕ)) % 16)

@[expose] def Nstd16 {r : ℕ} (key : Fin r → ℕ) (n : ℕ) (h : ∑ j, wt16 (key j) = n) :
    Matrix (Fin n) (Fin n) GF16 :=
  (Matrix.blockDiagonal' fun j => cmB16 (key j)).submatrix
    ((finSigmaFinEquiv.trans (finCongr h)).symm) ((finSigmaFinEquiv.trans (finCongr h)).symm)

lemma block_eq_Nstd16 {n r : ℕ} (F : Fin r → GF16[X]) (key : Fin r → ℕ)
    (hd : ∀ j, (F j).natDegree = wt16 (key j))
    (hco : ∀ j i, (F j).coeff i = (kcoef (key j)).getD i 0)
    (σ : Fin n ≃ Σ j, Fin (F j).natDegree) :
    ∃ h : ∑ j, wt16 (key j) = n, ∃ ρ : Equiv.Perm (Fin n),
      (Matrix.blockDiagonal' fun j => compMat (F j)).submatrix σ σ =
        (Nstd16 key n h).submatrix ρ ρ := by
  have h : ∑ j, wt16 (key j) = n := by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin, Fintype.card_sigma] at this
    rw [this]; exact Finset.sum_congr rfl fun j _ => (hd j).symm ▸ rfl
  let θ : (Σ j, Fin (F j).natDegree) ≃ Σ j, Fin (wt16 (key j)) :=
    Equiv.sigmaCongrRight fun j => finCongr (hd j)
  let e : (Σ j, Fin (wt16 (key j))) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  refine ⟨h, σ.trans (θ.trans e), ?_⟩
  have hb := blocks_congr (K := GF16) (fun j => compMat (F j)) (fun j => cmB16 (key j)) hd
    (fun j a b => by
      rw [compMat_eq_cmEntry]
      simp only [cmB16, Matrix.of_apply, Fin.val_cast, hd j]
      congr 1
      funext i; exact hco j i)
  rw [hb]
  ext x y
  have hk : ∀ x, e.symm ((σ.trans (θ.trans e)) x) = θ (σ x) := fun x => e.symm_apply_apply _
  simp only [Nstd16, Matrix.submatrix_apply]
  show _ = Matrix.blockDiagonal' (fun j => cmB16 (key j)) (e.symm ((σ.trans (θ.trans e)) x))
    (e.symm ((σ.trans (θ.trans e)) y))
  rw [hk, hk]

lemma wt16_eq_wtc16 (k : ℕ) (hne : unpack16 (k / 16) ≠ []) : wt16 k = wtc16 k := by
  unfold wt16 wtc16 kcoef
  rw [length_lpow _ hne, Nat.add_sub_cancel, Nat.mul_comm]

lemma detc_eq16 (k : ℕ) : (kcoef k).getD 0 0 = detc16 k := by
  have h1 := coeff_toPolyL (lpow (unpack16 (k / 16)) (k % 16)) 0
  have h2 := coeff_toPolyL (unpack16 (k / 16)) 0
  rw [toPolyL_lpow, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero, h2] at h1
  rw [kcoef, detc16]
  exact h1.symm

end CFSG.LeanEval.Ore.ExcResidue
