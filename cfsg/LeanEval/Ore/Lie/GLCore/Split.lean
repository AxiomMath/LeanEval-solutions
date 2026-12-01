module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.GLCore.Split2Main
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The split lemma (geometric core of the φ-peel; OPEN)

`SplitData d A c0 r0 G`: after conjugation, `A = fromBlocks 1 A12 A21 (S + A21 * A12)` on `Fin d ⊕ Fin n`
(compression to a `d`-dimensional `W` is `1`, Schur complement `S`), with `A12 ≠ 0`, `A21 ≠ 0`,
`c0 ∉ V' = 0 ⊕ Fin n`, `r0 ≠ 0` on `W`, and `G S`.

Coordinate-free: find `W` (dim `d`) and a complement `V' ⊇ (A-1)W` with `(A-1)W ≠ 0`, `(A-1)V' ⊄ V'`,
`c0 ∉ V'`, `r0|_W ≠ 0`, and the Schur complement `S = (π_{V'} A⁻¹|_{V'})⁻¹` good.

Numerics (`numerics/glcore/tower.py`, exhaustive over classes, random side data): the predicates below
are exactly the classes for which the whole tower works, for `n ≤ 10` (q = 2), `n ≤ 8` (q = 3).
* q = 2, d = 3: `Good2` (non-transvection).
* q = 3, d = 2, bottoms `X+1` (odd n) and `ψ = X⁴+X-1` (even n): `Good3` (exceptions: transvections,
  `-1` and `-`transvections).  (With bottom `1`, i.e. pure `φ^a`, more exceptions appear: `rank (A+1) = 2`
  and, at n = 4, `φ(A) = 0`; avoid that tower.)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- Conclusion of the split lemma. -/
@[expose] def SplitData (d : ℕ) {n : ℕ} (A : Matrix (Fin (d + n)) (Fin (d + n)) K)
    (c0 r0 : Fin (d + n) → K) (G : Matrix (Fin n) (Fin n) K → Prop) : Prop :=
  ∃ (P Pi : Matrix (Fin (d + n)) (Fin (d + n)) K) (A12 : Matrix (Fin d) (Fin n) K)
    (A21 : Matrix (Fin n) (Fin d) K) (S : Matrix (Fin n) (Fin n) K),
    P * Pi = 1 ∧ Pi * P = 1 ∧
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (P * A * Pi) =
      fromBlocks 1 A12 A21 (S + A21 * A12) ∧
    A12 ≠ 0 ∧ A21 ≠ 0 ∧
    (fun i => (P *ᵥ c0) (finSumFinEquiv (Sum.inl i))) ≠ 0 ∧
    (fun i => (r0 ᵥ* Pi) (finSumFinEquiv (Sum.inl i))) ≠ 0 ∧ G S

/-- q = 2 good set. -/
@[expose] def Good2 {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A = 1 ∨ 2 ≤ (A - 1).rank

/-- q = 3 good set (towers with bottom `X+1` or an irreducible quartic `ψ`). -/
@[expose] def Good3 {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A = 1 ∨ (2 ≤ (A - 1).rank ∧ 2 ≤ (A + 1).rank)

/-- Block form of `P * M * Pi` for `P = [Lm; Z]`, `Pi = [Xm | Y]` (reindexed by `finSumFinEquiv`). -/
@[expose] def biP {d n : ℕ} (Lm : Matrix (Fin d) (Fin (d + n)) K) (Z : Matrix (Fin n) (Fin (d + n)) K) :
    Matrix (Fin (d + n)) (Fin (d + n)) K :=
  (Matrix.fromRows Lm Z).submatrix finSumFinEquiv.symm id

@[expose] def biPi {d n : ℕ} (Xm : Matrix (Fin (d + n)) (Fin d) K) (Y : Matrix (Fin (d + n)) (Fin n) K) :
    Matrix (Fin (d + n)) (Fin (d + n)) K :=
  (Matrix.fromCols Xm Y).submatrix id finSumFinEquiv.symm

theorem biP_blocks {d n : ℕ} (Lm : Matrix (Fin d) (Fin (d + n)) K) (Z : Matrix (Fin n) (Fin (d + n)) K)
    (Xm : Matrix (Fin (d + n)) (Fin d) K) (Y : Matrix (Fin (d + n)) (Fin n) K)
    (M : Matrix (Fin (d + n)) (Fin (d + n)) K) :
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (biP Lm Z * M * biPi Xm Y) =
      fromBlocks (Lm * M * Xm) (Lm * M * Y) (Z * M * Xm) (Z * M * Y) := by
  unfold biP biPi
  have h1 : (Matrix.fromRows Lm Z).submatrix finSumFinEquiv.symm id * M =
      ((Matrix.fromRows Lm Z) * M).submatrix finSumFinEquiv.symm id := by
    simpa using Matrix.submatrix_mul_equiv (Matrix.fromRows Lm Z) M finSumFinEquiv.symm (Equiv.refl _)
      (Equiv.refl _)
  have h2 : ((Matrix.fromRows Lm Z) * M).submatrix finSumFinEquiv.symm id *
      (Matrix.fromCols Xm Y).submatrix id finSumFinEquiv.symm =
      (((Matrix.fromRows Lm Z) * M) * (Matrix.fromCols Xm Y)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
    simpa using Matrix.submatrix_mul_equiv ((Matrix.fromRows Lm Z) * M) (Matrix.fromCols Xm Y)
      finSumFinEquiv.symm (Equiv.refl _) finSumFinEquiv.symm
  rw [h1, h2, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  ext i j
  simp [Matrix.reindex_apply, Matrix.mul_assoc]

theorem biP_mul_biPi {d n : ℕ} (Xm : Matrix (Fin (d + n)) (Fin d) K) (Lm : Matrix (Fin d) (Fin (d + n)) K)
    (Y : Matrix (Fin (d + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (d + n)) K)
    (h1 : Lm * Xm = 1) (hY : Lm * Y = 0) (hZ : Z * Y = 1) (hZX : Z * Xm = 0) :
    biP Lm Z * biPi Xm Y = 1 := by
  have := biP_blocks Lm Z Xm Y 1
  simp only [Matrix.mul_one, Matrix.one_mul, h1, hY, hZX, hZ, fromBlocks_one] at this
  have h := congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) this
  simpa using h

theorem biPi_mul_biP {d n : ℕ} (Xm : Matrix (Fin (d + n)) (Fin d) K) (Lm : Matrix (Fin d) (Fin (d + n)) K)
    (Y : Matrix (Fin (d + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (d + n)) K)
    (hYZ : Y * Z + Xm * Lm = 1) : biPi Xm Y * biP Lm Z = 1 := by
  unfold biP biPi
  have := Matrix.submatrix_mul_equiv (Matrix.fromCols Xm Y) (Matrix.fromRows Lm Z)
    (Equiv.refl _) finSumFinEquiv.symm (Equiv.refl _)
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at this
  rw [this, Matrix.fromCols_mul_fromRows]
  have h : Xm * Lm + Y * Z = 1 := (add_comm _ _).trans hYZ
  rw [h]

theorem lm_mul_xm {d n : ℕ} (A : Matrix (Fin (d + n)) (Fin (d + n)) K) (Xm : Matrix (Fin (d + n)) (Fin d) K)
    (Lm : Matrix (Fin d) (Fin (d + n)) K) (h1 : Lm * Xm = 1) (h2 : Lm * (A - 1) * Xm = 0) :
    Lm * A * Xm = 1 := by
  have : Lm * A * Xm = Lm * (A - 1) * Xm + Lm * Xm := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel
  rw [this, h2, h1]; simp

/-- **Translation** (pure linear algebra): biorthogonal data `(Xm, Lm)` with `Lm Xm = 1`,
`Lm (A-1) Xm = 0` (so `W = range Xm`, `V' = ker Lm ⊇ (A-1)W`), a basis `Y` of `ker Lm` with dual `Z`
(`Z Y = 1`, `Z Xm = 0`, `Lm Y = 0`, `Y Z + Xm Lm = 1`), and the Schur complement
`S = Z A Y - (Z A Xm) (Lm A Y)` give `SplitData`. -/
theorem splitData_of_biorth (d n : ℕ) (A : Matrix (Fin (d + n)) (Fin (d + n)) K)
    (c0 r0 : Fin (d + n) → K) (G : Matrix (Fin n) (Fin n) K → Prop)
    (Xm : Matrix (Fin (d + n)) (Fin d) K) (Lm : Matrix (Fin d) (Fin (d + n)) K)
    (Y : Matrix (Fin (d + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (d + n)) K)
    (h1 : Lm * Xm = 1) (h2 : Lm * (A - 1) * Xm = 0) (hY : Lm * Y = 0) (hZ : Z * Y = 1)
    (hZX : Z * Xm = 0) (hYZ : Y * Z + Xm * Lm = 1)
    (h3 : (A - 1) * Xm ≠ 0) (h4 : Lm * (A - 1) * Y ≠ 0)
    (h5 : Lm *ᵥ c0 ≠ 0) (h6 : r0 ᵥ* Xm ≠ 0)
    (hG : G (Z * A * Y - (Z * A * Xm) * (Lm * A * Y))) :
    SplitData d A c0 r0 G := by
  have hPPi := biP_mul_biPi Xm Lm Y Z h1 hY hZ hZX
  have hPiP := biPi_mul_biP Xm Lm Y Z hYZ
  have hA21 : Z * A * Xm ≠ 0 := by
    intro h
    apply h3
    have e1 : Z * A * Xm = Z * (A - 1) * Xm := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hZX]; simp
    have : (A - 1) * Xm = (Y * Z + Xm * Lm) * ((A - 1) * Xm) := by rw [hYZ, Matrix.one_mul]
    rw [this, Matrix.add_mul, Matrix.mul_assoc Y, Matrix.mul_assoc Xm, ← Matrix.mul_assoc Lm,
      ← Matrix.mul_assoc Z]
    rw [e1] at h
    rw [h2, h]; simp
  have hA12 : Lm * A * Y ≠ 0 := by
    intro h
    apply h4
    have : Lm * (A - 1) * Y = Lm * A * Y := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hY, sub_zero]
    rw [this]; exact h
  refine ⟨biP Lm Z, biPi Xm Y, Lm * A * Y, Z * A * Xm, _, hPPi, hPiP, ?_, hA12, hA21, ?_, ?_, hG⟩
  · rw [biP_blocks]
    rw [lm_mul_xm A Xm Lm h1 h2]; congr 1; abel
  · have : (fun i => (biP Lm Z *ᵥ c0) (finSumFinEquiv (Sum.inl i))) = Lm *ᵥ c0 := by
      ext i; simp [biP, Matrix.mulVec, dotProduct, Matrix.fromRows]; try rfl
    rw [this]; exact h5
  · have : (fun i => (r0 ᵥ* biPi Xm Y) (finSumFinEquiv (Sum.inl i))) = r0 ᵥ* Xm := by
      ext i; simp [biPi, Matrix.vecMul, dotProduct, Matrix.fromCols]; try rfl
    rw [this]; exact h6

/-- The Schur complement is the inverse of the compression of `A⁻¹`, hence
`rank (S - λ) = rank (Z (A⁻¹ - λ⁻¹) Y)` (`λ ≠ 0`). -/
theorem schur_inv_eq (d n : ℕ) (A Ai : Matrix (Fin (d + n)) (Fin (d + n)) K) (hA : A * Ai = 1)
    (hAi : Ai * A = 1) (Xm : Matrix (Fin (d + n)) (Fin d) K) (Lm : Matrix (Fin d) (Fin (d + n)) K)
    (Y : Matrix (Fin (d + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (d + n)) K)
    (h1 : Lm * Xm = 1) (h2 : Lm * (A - 1) * Xm = 0) (hY : Lm * Y = 0) (hZ : Z * Y = 1)
    (hZX : Z * Xm = 0) (hYZ : Y * Z + Xm * Lm = 1) :
    (Z * A * Y - (Z * A * Xm) * (Lm * A * Y)) * (Z * Ai * Y) = 1 := by
  have hLA := lm_mul_xm A Xm Lm h1 h2
  have hPPi := biP_mul_biPi Xm Lm Y Z h1 hY hZ hZX
  have hPiP := biPi_mul_biP Xm Lm Y Z hYZ
  have hprod : (biP Lm Z * A * biPi Xm Y) * (biP Lm Z * Ai * biPi Xm Y) = 1 := by
    calc _ = biP Lm Z * (A * (biPi Xm Y * biP Lm Z) * Ai) * biPi Xm Y := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPiP]; simp [hA, hPPi]
  have key : fromBlocks (Lm * A * Xm) (Lm * A * Y) (Z * A * Xm) (Z * A * Y) *
      fromBlocks (Lm * Ai * Xm) (Lm * Ai * Y) (Z * Ai * Xm) (Z * Ai * Y) = 1 := by
    rw [← biP_blocks, ← biP_blocks]
    have := map_mul (Matrix.reindexAlgEquiv K K finSumFinEquiv.symm) (biP Lm Z * A * biPi Xm Y)
      (biP Lm Z * Ai * biPi Xm Y)
    simp only [Matrix.reindexAlgEquiv_apply] at this
    rw [← this, hprod]; simp
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at key
  obtain ⟨-, k12, -, k22⟩ := key
  rw [hLA] at k12
  have hy : Lm * Ai * Y = -(Lm * A * Y) * (Z * Ai * Y) := by
    rw [Matrix.neg_mul]; exact eq_neg_of_add_eq_zero_left (by simpa using k12)
  rw [hy] at k22
  rw [← k22, Matrix.sub_mul]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  abel

theorem rank_mul_left_inv {m n : ℕ} (P Pi : Matrix (Fin m) (Fin m) K) (M : Matrix (Fin m) (Fin n) K)
    (h : Pi * P = 1) : (P * M).rank = M.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right _ _)
  calc M.rank = (Pi * (P * M)).rank := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    _ ≤ _ := Matrix.rank_mul_le_right _ _

theorem rank_mul_right_inv {m n : ℕ} (P Pi : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin m) (Fin n) K)
    (h : P * Pi = 1) : (M * P).rank = M.rank := by
  apply le_antisymm (Matrix.rank_mul_le_left _ _)
  calc M.rank = ((M * P) * Pi).rank := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
    _ ≤ _ := Matrix.rank_mul_le_left _ _

theorem rank_conj_eq {n : ℕ} (P Pi : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin n) (Fin n) K)
    (h1 : P * Pi = 1) (h2 : Pi * P = 1) : (P * M * Pi).rank = M.rank := by
  rw [rank_mul_right_inv Pi P _ h2, rank_mul_left_inv P Pi _ h2]

/-- `rank (S - λ) = rank (Z (A⁻¹ - λ⁻¹) Y)` for `λ ≠ 0`, `S` the Schur complement. -/
theorem rank_schur_sub (d n : ℕ) (A Ai : Matrix (Fin (d + n)) (Fin (d + n)) K) (hA : A * Ai = 1)
    (hAi : Ai * A = 1) (Xm : Matrix (Fin (d + n)) (Fin d) K) (Lm : Matrix (Fin d) (Fin (d + n)) K)
    (Y : Matrix (Fin (d + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (d + n)) K)
    (h1 : Lm * Xm = 1) (h2 : Lm * (A - 1) * Xm = 0) (hY : Lm * Y = 0) (hZ : Z * Y = 1)
    (hZX : Z * Xm = 0) (hYZ : Y * Z + Xm * Lm = 1) (c : K) (hc : c ≠ 0) :
    (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) - c • (1 : Matrix (Fin n) (Fin n) K)).rank =
      (Z * (Ai - c⁻¹ • (1 : Matrix (Fin (d + n)) (Fin (d + n)) K)) * Y).rank := by
  set S := Z * A * Y - (Z * A * Xm) * (Lm * A * Y) with hS
  set T := Z * Ai * Y with hT
  have hST : S * T = 1 := schur_inv_eq d n A Ai hA hAi Xm Lm Y Z h1 h2 hY hZ hZX hYZ
  have hTS : T * S = 1 := mul_eq_one_comm.mp hST
  have e1 : Z * (Ai - c⁻¹ • (1 : Matrix (Fin (d + n)) (Fin (d + n)) K)) * Y = T - c⁻¹ • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hZ]
  have hcc : (-c) * c⁻¹ = -1 := by field_simp
  have e2 : S - c • (1 : Matrix (Fin n) (Fin n) K) =
      ((-c) • (1 : Matrix (Fin n) (Fin n) K)) * (S * (T - c⁻¹ • 1)) := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, hST, Matrix.mul_smul, Matrix.mul_one,
      smul_sub, smul_smul, hcc]
    simp only [neg_smul, one_smul, neg_neg]
    abel
  rw [e1, e2, rank_mul_left_inv _ ((-c)⁻¹ • 1), rank_mul_left_inv S T _ hTS]
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc), one_smul]

theorem rank_conj_sub {n : ℕ} (A P Pi : Matrix (Fin n) (Fin n) K) (h1 : P * Pi = 1)
    (h2 : Pi * P = 1) (c : K) :
    (P * A * Pi - c • 1).rank = (A - c • 1).rank := by
  have : P * A * Pi - c • (1 : Matrix (Fin n) (Fin n) K) = P * (A - c • 1) * Pi := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]
  rw [this, rank_conj_eq P Pi _ h1 h2]

theorem conj_eq_one_iff {n : ℕ} (A P Pi : Matrix (Fin n) (Fin n) K) (h1 : P * Pi = 1)
    (h2 : Pi * P = 1) : P * A * Pi = 1 ↔ A = 1 := by
  constructor
  · intro h
    calc A = (Pi * P) * A * (Pi * P) := by rw [h2]; simp
      _ = Pi * (P * A * Pi) * P := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h]; simp [h2]
  · rintro rfl; simp [h1]

/-- `Good2` is conjugation invariant. -/
theorem good2_conj {n : ℕ} (A P Pi : Matrix (Fin n) (Fin n) K) (h1 : P * Pi = 1) (h2 : Pi * P = 1) :
    Good2 (P * A * Pi) ↔ Good2 A := by
  unfold Good2
  have := rank_conj_sub A P Pi h1 h2 1
  simp only [one_smul] at this
  rw [conj_eq_one_iff A P Pi h1 h2, this]

/-- `Good3` is conjugation invariant. -/
theorem good3_conj {n : ℕ} (A P Pi : Matrix (Fin n) (Fin n) K) (h1 : P * Pi = 1) (h2 : Pi * P = 1) :
    Good3 (P * A * Pi) ↔ Good3 A := by
  unfold Good3
  have e1 := rank_conj_sub A P Pi h1 h2 1
  have e2 := rank_conj_sub A P Pi h1 h2 (-1)
  simp only [one_smul, neg_smul, sub_neg_eq_add] at e1 e2
  rw [conj_eq_one_iff A P Pi h1 h2, e1, e2]

theorem reindex_sub_one {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) K) (c : K) :
    Matrix.reindex e e A - c • 1 = Matrix.reindex e e (A - c • 1) := by
  have := map_sub (Matrix.reindexAlgEquiv K K e) A (c • 1)
  have h1 := map_smul (Matrix.reindexAlgEquiv K K e) c (1 : Matrix (Fin m) (Fin m) K)
  have h2 := map_one (Matrix.reindexAlgEquiv K K e)
  simp only [Matrix.reindexAlgEquiv_apply] at this h1 h2
  rw [this, h1, h2]

theorem reindex_eq_one_iff {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) K) :
    Matrix.reindex e e A = 1 ↔ A = 1 := by
  have h2 := map_one (Matrix.reindexAlgEquiv K K e)
  simp only [Matrix.reindexAlgEquiv_apply] at h2
  rw [← h2]
  exact (Matrix.reindex e e).injective.eq_iff

/-- `Good2` is invariant under reindexing. -/
theorem good2_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) K) :
    Good2 (Matrix.reindex e e A) ↔ Good2 A := by
  unfold Good2
  have := reindex_sub_one e A 1
  simp only [one_smul] at this
  rw [reindex_eq_one_iff, this, Matrix.rank_reindex]

/-- `Good3` is invariant under reindexing. -/
theorem good3_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) K) :
    Good3 (Matrix.reindex e e A) ↔ Good3 A := by
  unfold Good3
  have e1 := reindex_sub_one e A 1
  have e2 := reindex_sub_one e A (-1)
  simp only [one_smul, neg_smul, sub_neg_eq_add] at e1 e2
  rw [reindex_eq_one_iff, e1, e2, Matrix.rank_reindex, Matrix.rank_reindex]

theorem split_two [Finite K] (hK : Nat.card K = 2) (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix (Fin (3 + n)) (Fin (3 + n)) K) (hdet : A.det = 1) (hA : 2 ≤ (A - 1).rank)
    (c0 r0 : Fin (3 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    SplitData 3 A c0 r0 Good2 := by
  obtain ⟨Xm, Lm, Y, Z, h1, h2, hY, hZ, hZX, hYZ, h3, h4, h5, h6, hG⟩ :=
    split2_biorth hK n hn A hdet hA c0 r0 hc hr
  exact splitData_of_biorth 3 n A c0 r0 Good2 Xm Lm Y Z h1 h2 hY hZ hZX hYZ h3 h4 h5 h6 hG

end CFSG.LeanEval.Ore.GLCore
