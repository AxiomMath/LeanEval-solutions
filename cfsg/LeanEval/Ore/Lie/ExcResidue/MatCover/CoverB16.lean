module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Gen16
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF16
public import LeanEval.Ore.Lie.ExcResidue.MatCover.DetNstd16
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# From `rcf` to a sorted key family over `GF16`
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL CFSG.LeanEval.Ore.ExcResidue.F16

namespace CFSG.LeanEval.Ore.ExcResidue

lemma cmEntry_X_pow_last (f : GF16[X]) (e i j : ℕ) (hf : f = X ^ e) (hi : i < e) (hj : j + 1 = e) :
    cmEntry f.natDegree f.coeff i j = 0 := by
  subst hf
  have hd : (X ^ e : GF16[X]).natDegree = e := natDegree_X_pow e
  have hc : (X ^ e : GF16[X]).coeff i = 0 := by
    rw [coeff_X_pow]; simp [Nat.ne_of_lt hi]
  have h1 : ¬ i = j + 1 := by omega
  have h2 : ¬ i = e := by omega
  simp [cmEntry, hd, hj, hc, h1, h2]

lemma det_zero_of_X_block16 {n r : ℕ} (p : Fin r → GF16[X]) (e : Fin r → ℕ)
    (σ : Fin n ≃ Σ i, Fin ((p i) ^ (e i)).natDegree) (he : ∀ i, 0 < e i) (j0 : Fin r)
    (hX : p j0 = X) :
    ((Matrix.blockDiagonal' fun i => compMat ((p i) ^ (e i))).submatrix σ σ).det = 0 := by
  have hnd : ((p j0) ^ (e j0)).natDegree = e j0 := by rw [hX]; exact natDegree_X_pow _
  let last : Fin ((p j0) ^ (e j0)).natDegree := ⟨e j0 - 1, by have := he j0; omega⟩
  apply Matrix.det_eq_zero_of_column_eq_zero (σ.symm ⟨j0, last⟩)
  intro x
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  obtain ⟨j', a⟩ := σ x
  by_cases hj : j' = j0
  · subst hj
    rw [Matrix.blockDiagonal'_apply_eq, compMat_eq_cmEntry]
    exact cmEntry_X_pow_last _ (e j') a (last : ℕ) (by rw [hX]) (by have := a.isLt; omega)
      (by have := he j'; simp [last]; omega)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]

/-- Hypotheses on a list of codes of monic irreducibles of degree `≤ n`. -/
structure IrrOK16 (n : ℕ) (irr : List ℕ) : Prop where
  cls : ∀ p : GF16[X], p.Monic → Irreducible p → p ≠ X → p.natDegree ≤ n →
    ∃ m ∈ irr, p = toPoly16 m
  lt : ∀ m ∈ irr, m < 16 ^ 4
  ne : ∀ m ∈ irr, m ≠ 0

lemma unpack16_ne_nil {m : ℕ} (hm : m ≠ 0) : unpack16 m ≠ [] := by
  unfold unpack16
  rw [show (5 : ℕ) = 4 + 1 from rfl, unpackF_succ, if_neg hm]
  exact List.cons_ne_nil _ _

lemma rcf_keys16 {n : ℕ} (hn : n ≤ 15) {irr : List ℕ} (hirr : IrrOK16 n irr)
    (A : Matrix (Fin n) (Fin n) GF16) (hA : A.det ≠ 0) :
    ∃ (r : ℕ) (key : Fin r → ℕ) (Pm Pmi : Matrix (Fin n) (Fin n) GF16),
      Pm * Pmi = 1 ∧ Pmi * Pm = 1 ∧ Monotone key ∧
      (∀ j, key j ∈ keysN16 irr n ∧ 0 < wt16 (key j)) ∧
      ∃ h : ∑ j, wt16 (key j) = n, ∃ ρ : Equiv.Perm (Fin n),
        Pm * A * Pmi = (Nstd16 key n h).submatrix ρ ρ := by
  obtain ⟨r, p, e, σ, P, hprops, hmat⟩ := rcf A
  set F : Fin r → GF16[X] := fun j => p j ^ e j with hFdef
  have hsum : n = ∑ j, (F j).natDegree := by
    have := Fintype.card_congr σ
    simpa only [Fintype.card_fin, Fintype.card_sigma] using this
  have hFle : ∀ j, (F j).natDegree ≤ n := fun j => by
    rw [hsum]; exact Finset.single_le_sum (f := fun j => (F j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hpdeg : ∀ j, 1 ≤ (p j).natDegree := fun j =>
    Irreducible.natDegree_pos (hprops j).1
  have hFd : ∀ j, (F j).natDegree = e j * (p j).natDegree := fun j => natDegree_pow _ _
  have hFpos : ∀ j, 1 ≤ (F j).natDegree := fun j => by
    rw [hFd]; have := (hprops j).2.2; exact Nat.mul_pos this (hpdeg j)
  have he_le : ∀ j, e j ≤ n := fun j => by
    have := hFle j; rw [hFd] at this
    calc e j = e j * 1 := (mul_one _).symm
      _ ≤ e j * (p j).natDegree := Nat.mul_le_mul_left _ (hpdeg j)
      _ ≤ n := this
  have hp_le : ∀ j, (p j).natDegree ≤ n := fun j => by
    have := hFle j; rw [hFd] at this
    have h2 : (p j).natDegree ≤ e j * (p j).natDegree := Nat.le_mul_of_pos_left _ (hprops j).2.2
    omega
  obtain ⟨Pm, hPm⟩ : ∃ Pm : Matrix (Fin n) (Fin n) GF16, Pm = ↑P := ⟨_, rfl⟩
  obtain ⟨Pmi, hPmi⟩ : ∃ Pmi : Matrix (Fin n) (Fin n) GF16, Pmi = ↑(P⁻¹) := ⟨_, rfl⟩
  have hPP : Pm * Pmi = 1 := by rw [hPm, hPmi]; simp
  have hPP' : Pmi * Pm = 1 := by rw [hPm, hPmi]; simp
  rw [← hPm, ← hPmi] at hmat
  have hdetN : (Pm * A * Pmi).det ≠ 0 := by
    have : (Pm * A * Pmi).det = A.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hPP, Matrix.det_one,
        one_mul]
    rw [this]; exact hA
  have hX : ∀ j, p j ≠ X := fun j hj => hdetN (by
    rw [hmat]; exact det_zero_of_X_block16 p e σ (fun i => (hprops i).2.2) j hj)
  have hcl : ∀ j, ∃ m ∈ irr, p j = toPoly16 m := fun j =>
    hirr.cls (p j) (hprops j).2.1 (hprops j).1 (hX j) (hp_le j)
  choose m hmI hpm using hcl
  have he16 : ∀ j, e j < 16 := fun j => by have := he_le j; omega
  let key0 : Fin r → ℕ := fun j => m j * 16 + e j
  have hdiv : ∀ j, key0 j / 16 = m j := fun j => by have := he16 j; simp only [key0]; omega
  have hmod : ∀ j, key0 j % 16 = e j := fun j => by have := he16 j; simp only [key0]; omega
  have hm5 : ∀ j, m j < 16 ^ 5 := fun j =>
    lt_of_lt_of_le (hirr.lt _ (hmI j)) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hkF : ∀ j, F j = toPolyL (kcoef (key0 j)) := fun j => by
    simp only [kcoef, hdiv, hmod, toPolyL_lpow]
    rw [hFdef]; simp only [hpm]; rfl
  have hco : ∀ j i, (F j).coeff i = (kcoef (key0 j)).getD i 0 := fun j i => by
    rw [hkF j, coeff_toPolyL]
  have hwt : ∀ j, wt16 (key0 j) = (F j).natDegree := fun j => by
    have hne := unpack16_ne_nil (hirr.ne _ (hmI j))
    have hnd : (p j).natDegree = (unpack16 (m j)).length - 1 := by
      rw [hpm j]; exact natDegree_toPoly16 _ (hirr.ne _ (hmI j)) (hm5 j)
    unfold wt16 kcoef
    rw [hdiv, hmod, length_lpow _ hne, hFd, hnd]
    omega
  let π : Equiv.Perm (Fin r) := Tuple.sort key0
  have hmono : Monotone (key0 ∘ π) := Tuple.monotone_sort key0
  obtain ⟨θ, hθ⟩ := relabel_blocks (K := GF16) (d := fun i => (F i).natDegree) π π.injective
    (fun i _ => ⟨π.symm i, by simp⟩) (fun i => compMat (F i))
  have hBsig : (Matrix.blockDiagonal' fun i => compMat (F i)) =
      (Matrix.blockDiagonal' fun k => compMat (F (π k))).submatrix θ.symm θ.symm := by
    rw [hθ]; ext x y; simp
  obtain ⟨h, ρ, hρ⟩ := block_eq_Nstd16 (n := n) (fun k => F (π k)) (key0 ∘ π)
    (fun k => (hwt (π k)).symm) (fun k i => hco (π k) i) (σ.trans θ.symm)
  refine ⟨r, key0 ∘ π, Pm, Pmi, hPP, hPP', hmono, fun j => ⟨?_, ?_⟩, h, ρ, ?_⟩
  · simp only [Function.comp, keysN16]
    rw [List.mem_flatMap]
    refine ⟨m (π j), hmI _, ?_⟩
    rw [List.mem_map]
    refine ⟨e (π j), ?_, rfl⟩
    rw [List.mem_range'_1]
    exact ⟨(hprops _).2.2, by have := he_le (π j); omega⟩
  · simp only [Function.comp]; rw [hwt]; exact hFpos _
  · rw [hmat]
    have : ((Matrix.blockDiagonal' fun i => compMat (p i ^ e i)).submatrix σ σ) =
        (Matrix.blockDiagonal' fun i => compMat (F i)).submatrix σ σ := rfl
    rw [this, hBsig]
    rw [Matrix.submatrix_submatrix]
    exact hρ

end CFSG.LeanEval.Ore.ExcResidue
