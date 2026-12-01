module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Gen3
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Glue over `ZMod 3`: from `rcf` to a sorted key family
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL

namespace CFSG.LeanEval.Ore.ExcResidue.F3

lemma cmEntry_X_pow_last (f : (ZMod 3)[X]) (e i j : ℕ) (hf : f = X ^ e) (hi : i < e)
    (hj : j + 1 = e) : cmEntry f.natDegree (fun t => f.coeff t) i j = 0 := by
  subst hf
  have hd : (X ^ e : (ZMod 3)[X]).natDegree = e := natDegree_X_pow e
  have hc : (X ^ e : (ZMod 3)[X]).coeff i = 0 := by
    rw [coeff_X_pow]; simp [Nat.ne_of_lt hi]
  have h1 : ¬ i = j + 1 := by omega
  have h2 : ¬ i = e := by omega
  simp [cmEntry, hd, hj, hc, h1, h2]

lemma det_zero_of_X_block {n r : ℕ} (p : Fin r → (ZMod 3)[X]) (e : Fin r → ℕ)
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
    refine cmEntry_X_pow_last _ (e j') a (last : ℕ) (by rw [hX]) (by have := a.isLt; omega) ?_
    have := he j'; simp [last]; omega
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]

lemma kPolyL_key (m e : ℕ) (he : e < 16) : kPolyL (m * 16 + e) = lpow (unpack3 m) e := by
  simp only [kPolyL]
  congr 2 <;> omega

lemma rcf_keys3 {n : ℕ} (hn : n ≤ 8) (A : Matrix (Fin n) (Fin n) (ZMod 3)) (hA : A.det = 1) :
    ∃ (r : ℕ) (key : Fin r → ℕ) (Pm Pmi : Matrix (Fin n) (Fin n) (ZMod 3)),
      Pm * Pmi = 1 ∧ Pmi * Pm = 1 ∧ Monotone key ∧
      (∀ j, key j ∈ keysN irrBits3 n ∧ 0 < wt (key j) ∧ wt (key j) ≤ 8) ∧
      (∏ j, dK (key j)) = 1 ∧
      ∃ h : ∑ j, wt (key j) = n, ∃ ρ : Equiv.Perm (Fin n),
        Pm * A * Pmi = (Nstd3 key n h).submatrix ρ ρ := by
  obtain ⟨r, p, e, σ, P, hprops, hmat⟩ := rcf A
  set F : Fin r → (ZMod 3)[X] := fun j => p j ^ e j with hFdef
  have hsum : n = ∑ j, (F j).natDegree := by
    have := Fintype.card_congr σ
    simpa only [Fintype.card_fin, Fintype.card_sigma] using this
  have hFle : ∀ j, (F j).natDegree ≤ n := fun j => by
    rw [hsum]; exact Finset.single_le_sum (f := fun j => (F j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hpdeg : ∀ j, 1 ≤ (p j).natDegree := fun j => Irreducible.natDegree_pos (hprops j).1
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
  obtain ⟨Pm, hPm⟩ : ∃ Pm : Matrix (Fin n) (Fin n) (ZMod 3), Pm = ↑P := ⟨_, rfl⟩
  obtain ⟨Pmi, hPmi⟩ : ∃ Pmi : Matrix (Fin n) (Fin n) (ZMod 3), Pmi = ↑(P⁻¹) := ⟨_, rfl⟩
  have hPP : Pm * Pmi = 1 := by rw [hPm, hPmi]; simp
  have hPP' : Pmi * Pm = 1 := by rw [hPm, hPmi]; simp
  rw [← hPm, ← hPmi] at hmat
  have hdetN : (Pm * A * Pmi).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hA, mul_one, ← Matrix.det_mul, hPP]
    simp
  have hX : ∀ j, p j ≠ X := fun j hj => by
    have := det_zero_of_X_block p e σ (fun i => (hprops i).2.2) j hj
    rw [← hmat, hdetN] at this
    exact one_ne_zero this
  -- classify the irreducible factors
  have hcl : ∀ j, ∃ m ∈ irrBits3, p j = toPoly3 m := fun j =>
    irr_classify3 (p j) (hprops j).1 (hprops j).2.1 (hX j) (hp_le j)
  choose m hmI hpm using hcl
  have he16 : ∀ j, e j < 16 := fun j => by have := he_le j; omega
  let key0 : Fin r → ℕ := fun j => m j * 16 + e j
  have hkF : ∀ j, F j = toPolyL (kPolyL (key0 j)) := fun j => by
    simp only [key0, kPolyL_key _ _ (he16 j), toPolyL_lpow]
    show p j ^ e j = _
    rw [hpm j]; rfl
  have hmlt : ∀ j, 0 < m j ∧ m j < 3 ^ 9 := fun j => irrBits3_lt _ (hmI j)
  have hnd : ∀ j, (F j).natDegree = wt (key0 j) := fun j => by
    have h1 : (unpack3 (m j)).length - 1 = (p j).natDegree := by
      rw [hpm j, natDegree_toPoly3 _ (hmlt j).1.ne' (by
        have := (hmlt j).2
        calc m j < 3 ^ 9 := this
          _ ≤ 3 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by norm_num))]
    have hne : unpack3 (m j) ≠ [] := by
      intro h; rw [h] at h1; simp at h1
      have := hpdeg j; omega
    simp only [wt, key0, kPolyL_key _ _ (he16 j)]
    rw [length_lpow _ hne, h1, hFd]
    simp
  have hdK : ∀ j, dK (key0 j) = (-1) ^ (F j).natDegree * (F j).coeff 0 := fun j => by
    simp only [dK, hnd j]
    rw [hkF j, coeff_toPolyL]
  -- sort
  let π : Equiv.Perm (Fin r) := Tuple.sort key0
  have hmono : Monotone (key0 ∘ π) := Tuple.monotone_sort key0
  obtain ⟨θ, hθ⟩ := relabel_blocks (K := ZMod 3) (d := fun i => (F i).natDegree) π π.injective
    (fun i _ => ⟨π.symm i, by simp⟩) (fun i => compMat (F i))
  have hBsig : (Matrix.blockDiagonal' fun i => compMat (F i)) =
      (Matrix.blockDiagonal' fun k => compMat (F (π k))).submatrix θ.symm θ.symm := by
    rw [hθ]; ext x y; simp
  obtain ⟨h, ρ, hρ⟩ := block_eq_Nstd3 (n := n) (fun k => F (π k)) (key0 ∘ π)
    (fun k => hkF (π k)) (fun k => hnd (π k)) (σ.trans θ.symm)
  refine ⟨r, key0 ∘ π, Pm, Pmi, hPP, hPP', hmono, fun j => ⟨?_, ?_, ?_⟩, ?_, h, ρ, ?_⟩
  · simp only [Function.comp, keysN]
    rw [List.mem_flatMap]
    refine ⟨m (π j), hmI _, ?_⟩
    rw [List.mem_map]
    refine ⟨e (π j), ?_, rfl⟩
    rw [List.mem_range'_1]
    refine ⟨(hprops _).2.2, ?_⟩
    have hdeg : (unpack3 (m (π j))).length - 1 = (p (π j)).natDegree := by
      rw [hpm (π j), natDegree_toPoly3 _ (hmlt (π j)).1.ne' (by
        have := (hmlt (π j)).2
        calc m (π j) < 3 ^ 9 := this
          _ ≤ 3 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by norm_num))]
    rw [hdeg]
    have h1 := hFle (π j)
    rw [hFd] at h1
    have hpos := hpdeg (π j)
    have : e (π j) ≤ n / (p (π j)).natDegree := (Nat.le_div_iff_mul_le (by omega)).mpr h1
    omega
  · simp only [Function.comp]; rw [← hnd]; exact hFpos _
  · simp only [Function.comp]; rw [← hnd]; have := hFle (π j); omega
  · have hd : (Pm * A * Pmi).det = ∏ j, ((-1) ^ (F j).natDegree * (F j).coeff 0) := by
      rw [hmat]
      exact det_blocks F (fun j => ((hprops j).2.1).pow (e j)) σ
    rw [hdetN] at hd
    calc ∏ j, dK ((key0 ∘ ⇑π) j) = ∏ j, dK (key0 j) := Equiv.prod_comp π (fun j => dK (key0 j))
      _ = ∏ j, ((-1) ^ (F j).natDegree * (F j).coeff 0) := Finset.prod_congr rfl fun j _ => hdK j
      _ = 1 := hd.symm
  · rw [hmat]
    have : ((Matrix.blockDiagonal' fun i => compMat (p i ^ e i)).submatrix σ σ) =
        (Matrix.blockDiagonal' fun i => compMat (F i)).submatrix σ σ := rfl
    rw [this, hBsig]
    rw [Matrix.submatrix_submatrix]
    exact hρ

end CFSG.LeanEval.Ore.ExcResidue.F3
