module

public import LeanEval.Ore.Lie.GLNielsen.AntiInv
public import LeanEval.Ore.Lie.GLNielsen.NormalForm
public import LeanEval.Ore.Lie.GLNielsen.Sourour2
public import LeanEval.Ore.Lie.GLNielsen.SchurPoly
public import LeanEval.Ore.Lie.GLNielsen.SchurStep

/-!
# N4: `schur_two` (Nielsen, Lemma 3.7 for `m = 2`)

Route: `exists_antiinv_two` gives `v, w`; `exists_normal_form` a basis `(a | l | g)` with `M` in the shape
`NF0 C' B D X Y`, `C'` invertible; `exists_S2` a corner `S` (`det S = δ`, nonprimary) such that
`-(S⁻¹ C')` has distinct eigenvalues; the shift `g' = g - a S` (`shiftE S`) gives
corner `S` and Schur complement `[[B, D], [0, -S⁻¹ C']]` (`schur_compl`).  Finally the
`2 + (m + 2)` blocks are regrouped as `2 + (n - 2)` along an arbitrary equivalence.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem schur_two (hK : 4 ≤ Nat.card K) (hn : 4 ≤ Fintype.card ι) {δ : K} (hδ : δ ≠ 0)
    {M : Matrix ι ι K} (hM : IsUnit M.det) (hr : ∀ c : K, 2 ≤ (M - c • 1).rank) :
    ∃ (e : Fin 2 ⊕ Fin (Fintype.card ι - 2) ≃ ι) (Q : Matrix ι ι K)
      (P : Matrix (Fin 2) (Fin 2) K) (B : Matrix (Fin 2) (Fin (Fintype.card ι - 2)) K)
      (C : Matrix (Fin (Fintype.card ι - 2)) (Fin 2) K)
      (D : Matrix (Fin (Fintype.card ι - 2)) (Fin (Fintype.card ι - 2)) K),
      IsUnit Q.det ∧ Q * M * Q⁻¹ = Matrix.reindex e e (Matrix.fromBlocks P B C D) ∧
      NonPrimary P ∧ P.det = δ ∧ NonPrimary (D - C * P⁻¹ * B) := by
  obtain ⟨v, w, hli⟩ := exists_antiinv_two hn M hr
  obtain ⟨m, hm, Bs, Bi, C', Bm, Dm, Xm, Ym, hBiBs, hBsBi, hC', hMB⟩ := exists_normal_form hM hli
  obtain ⟨S, hSdet, hSnp, t₁, t₂, ht, hT⟩ := exists_S2 hK hδ hC'
  have hSu : IsUnit S.det := by rw [hSdet]; exact hδ.isUnit
  obtain ⟨h1, h2⟩ := shiftE_mul_neg (κ := Fin m) S
  set E := shiftE (κ := Fin m) S with hE
  set Ei := shiftE (κ := Fin m) (-S) with hEi
  set F := E * NF0 C' Bm Dm Xm Ym * Ei with hF
  have hFeq := shift_conj S C' Bm Dm Xm Ym
  set Bf := rowG C' + rowG S * fromBlocks Bm Dm Xm Ym - S * rowG S with hBf
  set Df := fromBlocks Bm Dm Xm Ym - colG 1 * rowG S with hDf
  have hsc : Df - colG 1 * S⁻¹ * Bf = fromBlocks Bm Dm 0 (-(S⁻¹ * C')) := schur_compl hSu C' Bm Dm Xm Ym
  -- new basis
  set Bs' := Bs * Ei with hBs'
  set Bi' := E * Bi with hBi'
  have hBi'Bs' : Bi' * Bs' = 1 := by
    rw [hBi', hBs', Matrix.mul_assoc, ← Matrix.mul_assoc Bi, hBiBs, Matrix.one_mul, h1]
  have hBs'Bi' : Bs' * Bi' = 1 := by
    rw [hBi', hBs', Matrix.mul_assoc, ← Matrix.mul_assoc Ei, h2, Matrix.one_mul, hBsBi]
  have hconj : Bi' * M * Bs' = F := by
    rw [hBi', hBs', hF]
    calc E * Bi * M * (Bs * Ei) = E * (Bi * (M * Bs)) * Ei := by simp only [Matrix.mul_assoc]
      _ = E * NF0 C' Bm Dm Xm Ym * Ei := by
        rw [hMB, ← Matrix.mul_assoc Bi, hBiBs, Matrix.one_mul]
  have hcard : Fintype.card (Fin 2 ⊕ (Fin m ⊕ Fin 2)) = Fintype.card ι := by
    simp; omega
  have hcW : Fintype.card (Fin m ⊕ Fin 2) = Fintype.card (Fin (Fintype.card ι - 2)) := by
    simp; omega
  let e₃ : (Fin 2 ⊕ (Fin m ⊕ Fin 2)) ≃ ι := Fintype.equivOfCardEq hcard
  let eW : (Fin m ⊕ Fin 2) ≃ Fin (Fintype.card ι - 2) := Fintype.equivOfCardEq hcW
  let e : Fin 2 ⊕ Fin (Fintype.card ι - 2) ≃ ι :=
    (Equiv.sumCongr (Equiv.refl _) eW.symm).trans e₃
  let Q : Matrix ι ι K := Bi'.submatrix e₃.symm id
  let Qi : Matrix ι ι K := Bs'.submatrix id e₃.symm
  have hQQi : Q * Qi = 1 := by
    show Bi'.submatrix e₃.symm id * Bs'.submatrix id e₃.symm = 1
    rw [← Matrix.submatrix_mul Bi' Bs' e₃.symm id e₃.symm Function.bijective_id, hBi'Bs',
      Matrix.submatrix_one_equiv]
  have hQiQ : Qi * Q = 1 := by
    show Bs'.submatrix id e₃.symm * Bi'.submatrix e₃.symm id = 1
    rw [← Matrix.submatrix_mul Bs' Bi' id e₃.symm id e₃.symm.bijective, hBs'Bi',
      Matrix.submatrix_id_id]
  have hQinv : Q⁻¹ = Qi := Matrix.inv_eq_right_inv hQQi
  have h4 : (Bi' * M).submatrix e₃.symm id = Q * M := by
    have := Matrix.submatrix_mul Bi' M e₃.symm id id Function.bijective_id
    rw [Matrix.submatrix_id_id] at this
    exact this
  have hQMQ : Q * M * Qi = F.submatrix e₃.symm e₃.symm := by
    rw [← hconj, ← h4]
    exact (Matrix.submatrix_mul (Bi' * M) Bs' e₃.symm id e₃.symm Function.bijective_id).symm
  refine ⟨e, Q, S, Bf.submatrix id eW.symm, (colG 1).submatrix eW.symm id,
    Df.submatrix eW.symm eW.symm, Matrix.isUnit_det_of_right_inverse hQQi, ?_, hSnp, hSdet, ?_⟩
  · have hFeq' : F = fromBlocks S Bf (colG 1) Df := hFeq
    rw [hQinv, hQMQ, hFeq']
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
    have hx : e.symm x = Sum.map id eW (e₃.symm x) := by
      simp [e, Equiv.sumCongr_symm]
    have hy : e.symm y = Sum.map id eW (e₃.symm y) := by
      simp [e, Equiv.sumCongr_symm]
    rw [hx, hy]
    rcases e₃.symm x with i | w <;> rcases e₃.symm y with j | w' <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
  · have h3 : Df.submatrix eW.symm eW.symm - (colG 1).submatrix eW.symm id * S⁻¹ *
        Bf.submatrix id eW.symm = (Df - colG 1 * S⁻¹ * Bf).submatrix eW.symm eW.symm := by
      have hA : (colG 1 * S⁻¹ * Bf).submatrix eW.symm eW.symm =
          (colG 1).submatrix eW.symm id * S⁻¹ * Bf.submatrix id eW.symm := by
        rw [Matrix.submatrix_mul (colG 1 * S⁻¹) Bf eW.symm id eW.symm Function.bijective_id,
          Matrix.submatrix_mul (colG 1) S⁻¹ eW.symm id id Function.bijective_id,
          Matrix.submatrix_id_id]
      rw [← hA]
      ext x y
      simp [Matrix.sub_apply]
    rw [h3, hsc]
    have := (nonPrimary_reindex eW (fromBlocks Bm Dm 0 (-(S⁻¹ * C')))).2
      (nonPrimary_fromBlocks_tri Bm Dm _ ht hT)
    simpa [Matrix.reindex_apply] using this

end CFSG.LeanEval.Ore.GLNielsen
