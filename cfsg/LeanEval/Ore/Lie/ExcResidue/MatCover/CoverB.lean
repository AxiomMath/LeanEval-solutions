module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverA
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Gen
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Glue, part B: from `rcf` to a sorted key family
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover

namespace CFSG.LeanEval.Ore.ExcResidue

lemma irrBits_lt : ∀ m ∈ irrBits, m < 512 := by decide +kernel

lemma kPoly_key (m e : ℕ) (he : e < 16) : kPoly (m * 16 + e) = ppow m e := by
  simp only [kPoly]
  congr 1 <;> omega

lemma rcf_keys {n : ℕ} (hn : n ≤ 8) (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : IsUnit A.det) :
    ∃ (r : ℕ) (key : Fin r → ℕ) (Pm Pmi : Matrix (Fin n) (Fin n) (ZMod 2)),
      Pm * Pmi = 1 ∧ Pmi * Pm = 1 ∧ Monotone key ∧
      (∀ j, key j ∈ keysN irrBits n ∧ 0 < wt (key j)) ∧
      ∃ h : ∑ j, wt (key j) = n, ∃ ρ : Equiv.Perm (Fin n),
        Pm * A * Pmi = (Nstd key n h).submatrix ρ ρ := by
  obtain ⟨r, p, e, σ, P, hprops, hmat⟩ := rcf A
  set F : Fin r → (ZMod 2)[X] := fun j => p j ^ e j with hFdef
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
  have hp_le : ∀ j, (p j).natDegree ≤ 8 := fun j => by
    have := hFle j; rw [hFd] at this
    have h2 : (p j).natDegree ≤ e j * (p j).natDegree := Nat.le_mul_of_pos_left _ (hprops j).2.2
    omega
  -- no X blocks
  obtain ⟨Pm, hPm⟩ : ∃ Pm : Matrix (Fin n) (Fin n) (ZMod 2), Pm = ↑P := ⟨_, rfl⟩
  obtain ⟨Pmi, hPmi⟩ : ∃ Pmi : Matrix (Fin n) (Fin n) (ZMod 2), Pmi = ↑(P⁻¹) := ⟨_, rfl⟩
  have hPP : Pm * Pmi = 1 := by rw [hPm, hPmi]; simp
  have hPP' : Pmi * Pm = 1 := by rw [hPm, hPmi]; simp
  rw [← hPm, ← hPmi] at hmat
  have hA1 : A.det = 1 := by
    rcases hA with ⟨u, hu⟩
    have : ∀ x : (ZMod 2)ˣ, (x : ZMod 2) = 1 := by decide
    rw [← hu]; exact this u
  have hdetN : (Pm * A * Pmi).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, hA1, mul_one, ← Matrix.det_mul, hPP]
    simp
  have hX : ∀ j, p j ≠ X := fun j hj => hdetN (by
    rw [hmat]; exact det_zero_of_X_block p e σ (fun i => (hprops i).2.2) j hj)
  -- classify the irreducible factors
  have hcl : ∀ j, ∃ m ∈ irrBits, p j = toPoly m := fun j =>
    irr_classify (p j) (hprops j).1 (hX j) (hp_le j)
  choose m hmI hpm using hcl
  have he16 : ∀ j, e j < 16 := fun j => by have := he_le j; omega
  let key0 : Fin r → ℕ := fun j => m j * 16 + e j
  have hkF : ∀ j, F j = toPoly (kPoly (key0 j)) := fun j => by
    simp only [key0, kPoly_key _ _ (he16 j)]
    rw [toPoly_ppow _ (by have := irrBits_lt _ (hmI j); omega), ← hpm]
  have hne : ∀ j, kPoly (key0 j) ≠ 0 := fun j h0 => by
    have := hFpos j
    rw [hkF j, h0, toPoly_zero] at this
    simp at this
  have hwt : ∀ j, wt (key0 j) = (F j).natDegree := fun j => by
    rw [hkF j, natDegree_toPoly (hne j)]; rfl
  -- sort
  let π : Equiv.Perm (Fin r) := Tuple.sort key0
  have hmono : Monotone (key0 ∘ π) := Tuple.monotone_sort key0
  obtain ⟨θ, hθ⟩ := relabel_blocks (K := ZMod 2) (d := fun i => (F i).natDegree) π π.injective
    (fun i _ => ⟨π.symm i, by simp⟩) (fun i => compMat (F i))
  have hBsig : (Matrix.blockDiagonal' fun i => compMat (F i)) =
      (Matrix.blockDiagonal' fun k => compMat (F (π k))).submatrix θ.symm θ.symm := by
    rw [hθ]; ext x y; simp
  obtain ⟨h, ρ, hρ⟩ := block_eq_Nstd (n := n) (fun k => F (π k)) (key0 ∘ π)
    (fun k => hkF (π k)) (fun k => hne (π k)) (σ.trans θ.symm)
  refine ⟨r, key0 ∘ π, Pm, Pmi, hPP, hPP', hmono, fun j => ⟨?_, ?_⟩, h, ρ, ?_⟩
  · simp only [Function.comp, keysN]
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
