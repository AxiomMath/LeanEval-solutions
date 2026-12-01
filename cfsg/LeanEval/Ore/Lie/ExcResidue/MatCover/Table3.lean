module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Gen3
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The checked table over `ZMod 3`

Witnesses store `P = L D U` and `Q = L' D' U'` (unitriangular × diagonal with `∏ D = 1`), so that
`P, Q ∈ SL` without computing a determinant in the kernel.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F3

structure Wit3 where
  Lp : List (List Nat)
  Dp : List Nat
  Up : List (List Nat)
  Pi : List (List Nat)
  Lq : List (List Nat)
  Dq : List Nat
  Uq : List (List Nat)
  Qi : List (List Nat)
  pos : Bool

@[expose] def NstdL3 (L : List ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 3) :=
  if h : ∑ j : Fin L.length, wt (L.get j) = n then Nstd3 (fun j => L.get j) n h else 0

@[expose] def dMat (n : ℕ) (D : List ℕ) : Matrix (Fin n) (Fin n) (ZMod 3) :=
  Matrix.diagonal fun i => ((D.getD i 0 : ℕ) : ZMod 3)

@[expose] def ldu3 (n : ℕ) (L : List (List ℕ)) (D : List ℕ) (U : List (List ℕ)) :
    Matrix (Fin n) (Fin n) (ZMod 3) := m3Mat n L * dMat n D * m3Mat n U

/-- `L` is unit lower triangular (checked on the natural-number entries). -/
@[expose] def UniLow (n : ℕ) (L : List (List ℕ)) : Prop :=
  (∀ i ∈ List.range n, ∀ j ∈ List.range n, i < j → (L.getD i []).getD j 0 = 0) ∧
    ∀ i ∈ List.range n, (L.getD i []).getD i 0 = 1

/-- `U` is unit upper triangular. -/
@[expose] def UniUp (n : ℕ) (U : List (List ℕ)) : Prop :=
  (∀ i ∈ List.range n, ∀ j ∈ List.range n, j < i → (U.getD i []).getD j 0 = 0) ∧
    ∀ i ∈ List.range n, (U.getD i []).getD i 0 = 1

instance (n : ℕ) (L : List (List ℕ)) : Decidable (UniLow n L) := by unfold UniLow; infer_instance
instance (n : ℕ) (L : List (List ℕ)) : Decidable (UniUp n L) := by unfold UniUp; infer_instance

/-- The checked identity `Nstd L = P S P⁻¹ · Q S^ε Q⁻¹` with `P, Q ∈ SL`. -/
@[expose] def chkB3 (n : ℕ) (S Si : List (List ℕ)) (L : List ℕ) (w : Wit3) : Bool :=
  decide (NstdL3 L n = ldu3 n w.Lp w.Dp w.Up * m3Mat n S * m3Mat n w.Pi *
      (ldu3 n w.Lq w.Dq w.Uq * m3Mat n (if w.pos then S else Si) * m3Mat n w.Qi)) &&
  decide (ldu3 n w.Lp w.Dp w.Up * m3Mat n w.Pi = 1) &&
  decide (ldu3 n w.Lq w.Dq w.Uq * m3Mat n w.Qi = 1) &&
  decide (UniLow n w.Lp) && decide (UniUp n w.Up) && decide (UniLow n w.Lq) && decide (UniUp n w.Uq) &&
  decide ((∏ i : Fin n, ((w.Dp.getD i 0 : ℕ) : ZMod 3)) = 1) &&
  decide ((∏ i : Fin n, ((w.Dq.getD i 0 : ℕ) : ZMod 3)) = 1)

@[expose] def chunkOK3 (n : ℕ) (S Si : List (List ℕ)) (W : List (List ℕ × Wit3)) : Bool :=
  W.all fun e => chkB3 n S Si e.1 e.2

@[expose] def WitOK3 (n : ℕ) (S Si : List (List ℕ)) (L : List ℕ) (w : Wit3) : Prop :=
  NstdL3 L n = ldu3 n w.Lp w.Dp w.Up * m3Mat n S * m3Mat n w.Pi *
      (ldu3 n w.Lq w.Dq w.Uq * m3Mat n (if w.pos then S else Si) * m3Mat n w.Qi) ∧
  ldu3 n w.Lp w.Dp w.Up * m3Mat n w.Pi = 1 ∧ ldu3 n w.Lq w.Dq w.Uq * m3Mat n w.Qi = 1 ∧
  (ldu3 n w.Lp w.Dp w.Up).det = 1 ∧ (ldu3 n w.Lq w.Dq w.Uq).det = 1

lemma det_ldu3 (n : ℕ) (L : List (List ℕ)) (D : List ℕ) (U : List (List ℕ)) (c : ZMod 3)
    (hL : UniLow n L) (hU : UniUp n U) (hD : (∏ i : Fin n, ((D.getD i 0 : ℕ) : ZMod 3)) = c) :
    (ldu3 n L D U).det = c := by
  unfold ldu3
  rw [Matrix.det_mul, Matrix.det_mul]
  have h1 : (m3Mat n L).det = 1 := by
    rw [Matrix.det_of_lowerTriangular (m3Mat n L) (by
      intro i j hij
      have := hL.1 i (List.mem_range.mpr i.isLt) j (List.mem_range.mpr j.isLt) hij
      simp only [m3Mat, Matrix.of_apply]; rw [this]; simp)]
    exact Finset.prod_eq_one fun i _ => by
      have := hL.2 i (List.mem_range.mpr i.isLt)
      simp only [m3Mat, Matrix.of_apply]; rw [this]; simp
  have h2 : (m3Mat n U).det = 1 := by
    rw [Matrix.det_of_upperTriangular (M := m3Mat n U) (by
      intro i j hij
      have := hU.1 i (List.mem_range.mpr i.isLt) j (List.mem_range.mpr j.isLt) hij
      simp only [m3Mat, Matrix.of_apply]; rw [this]; simp)]
    exact Finset.prod_eq_one fun i _ => by
      have := hU.2 i (List.mem_range.mpr i.isLt)
      simp only [m3Mat, Matrix.of_apply]; rw [this]; simp
  rw [h1, h2, dMat, Matrix.det_diagonal, hD]
  simp

lemma chunkOK3_sound {n : ℕ} {S Si : List (List ℕ)} {W : List (List ℕ × Wit3)}
    (h : chunkOK3 n S Si W = true) {L : List ℕ} {w : Wit3} (hm : (L, w) ∈ W) :
    WitOK3 n S Si L w := by
  have := List.all_eq_true.mp h _ hm
  simp only [chkB3, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := this
  exact ⟨h1, h2, h3, det_ldu3 n _ _ _ 1 h4 h5 h8, det_ldu3 n _ _ _ 1 h6 h7 h9⟩

/-- The centraliser element of determinant `-1`: `Z = L D U`, inverse `Zi`, commuting with `S`. -/
@[expose] def zChk (n : ℕ) (S : List (List ℕ)) (zL : List (List ℕ)) (zD : List ℕ)
    (zU : List (List ℕ)) (zi : List (List ℕ)) : Bool :=
  decide (ldu3 n zL zD zU * m3Mat n S = m3Mat n S * ldu3 n zL zD zU) &&
  decide (ldu3 n zL zD zU * m3Mat n zi = 1) && decide (UniLow n zL) && decide (UniUp n zU) &&
  decide ((∏ i : Fin n, ((zD.getD i 0 : ℕ) : ZMod 3)) = 2)

lemma zChk_sound {n : ℕ} {S zL zD zU zi} (h : zChk n S zL zD zU zi = true) :
    ∃ Zm Zmi : Matrix (Fin n) (Fin n) (ZMod 3), Zm * Zmi = 1 ∧ Zmi * Zm = 1 ∧ Zm.det = 2 ∧
      Zm * m3Mat n S = m3Mat n S * Zm := by
  simp only [zChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨ldu3 n zL zD zU, m3Mat n zi, h2, mul_eq_one_comm.mp h2, det_ldu3 n _ _ _ 2 h3 h4 h5, h1⟩

/-- Key coverage: every enumerated key list is listed in a chunk, or is the excluded one. -/
@[expose] def coverB3 (Bk : List (List ℕ)) (n : ℕ) (special : List ℕ) (ks : List (List (List ℕ))) : Bool :=
  (gen Bk n).all fun L => decide (L = special) || ks.any fun k => decide (L ∈ k)

lemma coverB3_sound {Bk : List (List ℕ)} {n : ℕ} {special : List ℕ} {ks : List (List (List ℕ))}
    (h : coverB3 Bk n special ks = true) {L : List ℕ} (hL : L ∈ gen Bk n) :
    L = special ∨ ∃ k ∈ ks, L ∈ k := by
  have := List.all_eq_true.mp h L hL
  simpa using this

end CFSG.LeanEval.Ore.ExcResidue.F3
