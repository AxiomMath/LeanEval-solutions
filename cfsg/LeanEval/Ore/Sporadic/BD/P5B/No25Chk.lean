module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T5
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T2Check
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.No7Vpp
public import LeanEval.Ore.Sporadic.BD.P5B.No25Lin

/-!
# Finite checks for `gamma_no_V4_avoiding_neg`

* `rank5_ge_four`: every nonidentity row `Ω` of the Sylow-`5` table has `rank (Ω - 1) ≥ 4`
  (four independent columns).
* `v4_all`, `z4_all`: for every pair `X, Y` of commuting involution rows of the Sylow-`2` table `T`
  (resp. every order-`4` row `Y`) with `-1 ∉ ⟨X, Y⟩`, the character idempotents `¼ Σ χ(g)⁻¹ g` of
  `⟨X,Y⟩` give four orthogonal idempotents of which at least three are nonzero.  Hence any nilpotent
  matrix commuting with `X, Y` has rank `≤ 3` (`rank_le_three_of_idem`).
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B.No25

open T2

@[expose] def invIdx : List ℕ := [1, 2, 5, 14, 17, 22, 41, 44, 66, 79, 93, 102, 103, 107, 111, 165, 176, 181, 183, 200, 211, 217, 219]
@[expose] def ord4Idx : List ℕ := [3, 4, 6, 7, 9, 10, 11, 12, 15, 16, 19, 20, 23, 24, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40, 42, 43, 45, 46, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 71, 72, 74, 75, 77, 78, 80, 81, 82, 84, 85, 87, 88, 96, 97, 99, 101, 104, 105, 114, 115, 117, 118, 120, 122, 132, 133, 134, 136, 137, 140, 142, 143, 144, 145, 147, 153, 154, 156, 157, 158, 160, 161, 162, 163, 164, 166, 167, 168, 169, 170, 172, 173, 175, 177, 178, 179, 184, 185, 186, 187, 191, 192, 194, 195, 196, 197, 198, 199, 201, 203, 204, 205, 206, 207, 208, 209, 212, 213, 214, 218, 220, 223, 230, 231, 234, 235, 244, 245, 246, 247, 249, 251]
@[expose] def colIdx : List (List ℕ) := [[0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 4], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3]]

@[expose] def zeroM : List (List ℕ) := List.replicate 6 (List.replicate 6 0)

@[expose] def lc4 (c : List ℕ) (A B C D : List (List ℕ)) : List (List ℕ) :=
  (List.range 6).map fun i => (List.range 6).map fun k =>
    (c.getD 0 0 * (A.getD i []).getD k 0 + c.getD 1 0 * (B.getD i []).getD k 0 +
     c.getD 2 0 * (C.getD i []).getD k 0 + c.getD 3 0 * (D.getD i []).getD k 0) % 5

theorem toMat_lc4 (c : List ℕ) (A B C D : List (List ℕ)) :
    toMat (lc4 c A B C D) = (c.getD 0 0 : ZMod 5) • toMat A + (c.getD 1 0 : ZMod 5) • toMat B +
      (c.getD 2 0 : ZMod 5) • toMat C + (c.getD 3 0 : ZMod 5) • toMat D := by
  ext i k
  have hi : (i : ℕ) < 6 := i.2
  have hk : (k : ℕ) < 6 := k.2
  simp only [toMat, Amat, lc4, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hi, hk, if_true,
    Option.map_some, Option.getD_some, smul_eq_mul]
  rw [ZMod.natCast_mod]
  push_cast
  rfl

theorem WFM_lc4 (c : List ℕ) (A B C D : List (List ℕ)) : WFM (lc4 c A B C D) := by
  unfold WFM lc4
  refine ⟨by simp, ?_⟩
  intro r hr
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  refine ⟨by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact Nat.mod_lt _ (by norm_num)

theorem WFM_zeroM : WFM zeroM := by decide +kernel

theorem toMat_zeroM : toMat zeroM = 0 := by decide +kernel

theorem toMat_ne_zero_of_ne {A : List (List ℕ)} (hA : WFM A) (h : A ≠ zeroM) : toMat A ≠ 0 := by
  intro h0
  apply h
  apply List.ext_getElem (by rw [hA.1]; simp [zeroM])
  intro i hi hi'
  have hrow := hA.2 _ (List.getElem_mem hi)
  have e : zeroM[i] = List.replicate 6 0 := by simp only [zeroM, List.getElem_replicate]
  rw [e]
  apply List.ext_getElem (by rw [hrow.1]; simp)
  intro k hk hk'
  have hx := hrow.2 _ (List.getElem_mem hk)
  have h1 := congrFun (congrFun h0 ⟨i, by rw [hA.1] at hi; exact hi⟩) ⟨k, by rw [hrow.1] at hk; exact hk⟩
  simp only [toMat, Amat, Matrix.of_apply, Matrix.zero_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk, Option.getD_some] at h1
  have h2 : (A[i][k] : ℕ) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ 5).1 h1
    omega
  show A[i][k] = (List.replicate 6 0)[k]
  rw [List.getElem_replicate]; exact h2


theorem toMat_inj {A B : List (List ℕ)} (hA : WFM A) (hB : WFM B) (h : toMat A = toMat B) : A = B := by
  apply List.ext_getElem (by rw [hA.1, hB.1])
  intro i hi hi'
  have hrA := hA.2 _ (List.getElem_mem hi)
  have hrB := hB.2 _ (List.getElem_mem hi')
  apply List.ext_getElem (by rw [hrA.1, hrB.1])
  intro k hk hk'
  have hx := hrA.2 _ (List.getElem_mem hk)
  have hy := hrB.2 _ (List.getElem_mem hk')
  have h1 := congrFun (congrFun h ⟨i, by rw [hA.1] at hi; exact hi⟩) ⟨k, by rw [hrA.1] at hk; exact hk⟩
  simp only [toMat, Amat, Matrix.of_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hk', Option.getD_some] at h1
  have := (ZMod.natCast_eq_natCast_iff' _ _ 5).1 h1
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem toMat_negM : toMat negM = -1 := by decide +kernel

@[expose] def coV4 : List (List ℕ) := [[4, 4, 4, 4], [4, 4, 1, 1], [4, 1, 4, 1], [4, 1, 1, 4]]
@[expose] def coZ4 : List (List ℕ) := [[4, 4, 4, 4], [4, 2, 1, 3], [4, 3, 1, 2], [4, 1, 4, 1]]

@[expose] def fam (co : List (List ℕ)) (A B C D : List (List ℕ)) (a : Fin 4) : List (List ℕ) :=
  lc4 (co.getD a []) A B C D

/-- four orthogonal idempotents (character idempotents), at least three nonzero -/
@[expose] def FamOK (co : List (List ℕ)) (A B C D : List (List ℕ)) : Prop :=
  (∀ a b : Fin 4, mmul (fam co A B C D a) (fam co A B C D b) =
      if a = b then fam co A B C D a else zeroM) ∧
  3 ≤ (Finset.univ.filter fun a : Fin 4 => fam co A B C D a ≠ zeroM).card

instance (co A B C D) : Decidable (FamOK co A B C D) := by unfold FamOK; infer_instance

theorem rank_le_three_of_FamOK {co : List (List ℕ)} {A B C D : List (List ℕ)} (h : FamOK co A B C D)
    {N : M6} {m : ℕ} (hN : N ^ m = 0) (hA : N * toMat A = toMat A * N) (hB : N * toMat B = toMat B * N)
    (hC : N * toMat C = toMat C * N) (hD : N * toMat D = toMat D * N) : N.rank ≤ 3 := by
  classical
  refine rank_le_three_of_idem hN (fun a => toMat (fam co A B C D a)) ?_ ?_ ?_
  · intro a
    simp only [fam, toMat_lc4, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hA, hB, hC, hD]
  · intro a b
    rw [← toMat_mmul, h.1 a b]
    split_ifs <;> simp [toMat_zeroM]
  · refine le_trans h.2 (Finset.card_le_card ?_)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact toMat_ne_zero_of_ne (WFM_lc4 _ _ _ _ _) ha

@[expose] def V4Chk (i j : ℕ) : Prop :=
  mmul (Lat i) (Lat j) = mmul (Lat j) (Lat i) → i ≠ j →
    Lat i = negM ∨ Lat j = negM ∨ mmul (Lat i) (Lat j) = negM ∨
      FamOK coV4 idM (Lat i) (Lat j) (mmul (Lat i) (Lat j))

instance (i j) : Decidable (V4Chk i j) := by unfold V4Chk; infer_instance

@[expose] def Z4Chk (j : ℕ) : Prop :=
  mmul (Lat j) (Lat j) = negM ∨
    FamOK coZ4 idM (Lat j) (mmul (Lat j) (Lat j)) (mmul (Lat j) (mmul (Lat j) (Lat j)))

instance (j) : Decidable (Z4Chk j) := by unfold Z4Chk; infer_instance

end CFSG.LeanEval.Ore.M.C5B.No25
