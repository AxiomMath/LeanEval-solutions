module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.CoreOne

/-!
# Core lemma: `core_one`

For symmetric `M ∈ Mat_n(K)`, `n ≥ 3`, not an outer product, there is a symmetric `S` with
`det (1 + S M) = 1` and `1 + S M` servable.  Pair `(e_i, e_j)` of independent columns; if the Gram
matrix is `[[0,r],[r,0]]` with `2 = 0` use a third index (kernel vector, or another pair).
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem mulVec_e (M : Matrix (Fin n) (Fin n) K) (j l : Fin n) (c : K) :
    (M *ᵥ Pi.single j c) l = M l j * c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem exists_col_pair {M : Matrix (Fin n) (Fin n) K}
    (hr : ¬ ∃ u v : Fin n → K, vecMulVec u v = M) :
    ∃ i j : Fin n, Ind2 (fun l => M l i) (fun l => M l j) := by
  by_contra h
  push Not at h
  apply hr
  by_cases h0 : ∀ l i, M l i = 0
  · exact ⟨0, 0, by ext l i; simp [h0]⟩
  · push Not at h0
    obtain ⟨l0, i0, hne⟩ := h0
    refine ⟨fun l => M l i0, fun j => M l0 j / M l0 i0, ?_⟩
    ext l j
    have := h i0 j
    simp only [Ind2, not_exists, not_not] at this
    have h1 := this l l0
    simp only [vecMulVec_apply]
    field_simp
    linear_combination h1

theorem Ind2_single {i j : Fin n} (h : i ≠ j) :
    Ind2 (Pi.single i 1 : Fin n → K) (Pi.single j 1) :=
  ⟨i, j, by simp [Pi.single_apply, h, h.symm]⟩

theorem dot_e (a : Fin n → K) (i : Fin n) : a ⬝ᵥ (Pi.single i 1 : Fin n → K) = a i := by
  simp [dotProduct_single]


/-- exceptional case: `M i i = M j j = 0`, `M j i ≠ 0` (any characteristic) -/
theorem core_exc (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = M) {i j : Fin n}
    (hne : i ≠ j) (hij : Ind2 (fun l => M l i) (fun l => M l j))
    (hii : M i i = 0) (hjj : M j j = 0) (hr0 : M j i ≠ 0) :
    ∃ S : Matrix (Fin n) (Fin n) K, Sᵀ = S ∧ (1 + S * M).det = 1 ∧
      SiegelServable n K (1 + S * M) := by
  have hsym : ∀ a b, M a b = M b a := fun a b => by simpa using congrFun (congrFun hM b) a
  have hMu : M *ᵥ (Pi.single i 1 : Fin n → K) = fun l => M l i := by
    ext l; simpa using mulVec_e M i l 1
  have hMv : M *ᵥ (Pi.single j 1 : Fin n → K) = fun l => M l j := by
    ext l; simpa using mulVec_e M j l 1
  have hMuv : Ind2 (M *ᵥ (Pi.single i 1 : Fin n → K)) (M *ᵥ (Pi.single j 1 : Fin n → K)) := by
    rw [hMu, hMv]; exact hij
  obtain ⟨k, hki, hkj⟩ := exists_ne_ne hn i j
  set r := M j i with hrdef
  let x : K := -M k j / r
  let y : K := -M k i / r
  let w : Fin n → K := Pi.single k 1 + Pi.single i x + Pi.single j y
  have hc : ∀ l, (M *ᵥ w) l = M l k + M l i * x + M l j * y := by
    intro l
    simp only [w, Matrix.mulVec_add, Pi.add_apply, mulVec_e, mul_one]
  have hci : (M *ᵥ w) i = 0 := by
    rw [hc, hii, hsym i j, ← hrdef]
    simp only [x, y]
    rw [hsym i k]
    field_simp
    ring
  have hcj : (M *ᵥ w) j = 0 := by
    rw [hc, hjj, ← hrdef]
    simp only [x, y]
    rw [hsym j k]
    field_simp
    ring
  have hwk : w k = 1 := by simp [w, Pi.single_apply, hki, hkj]
  have hwi : w i = x := by simp [w, Pi.single_apply, hki.symm, hne]
  have hwj : w j = y := by simp [w, Pi.single_apply, hkj.symm, hne.symm]
  by_cases hc0 : M *ᵥ w = 0
  · -- kernel vector
    refine ⟨vecMulVec (Pi.single i 1) w + vecMulVec w (Pi.single i 1) +
      vecMulVec (Pi.single j 1) (Pi.single j 1), ?_, ?_⟩
    · simp only [Matrix.transpose_add, transpose_vecMulVec']
      rw [add_comm (vecMulVec _ _) (vecMulVec w _)]
    have hSM : (vecMulVec (Pi.single i 1) w + vecMulVec w (Pi.single i 1) +
        vecMulVec (Pi.single j 1) (Pi.single j 1)) * M =
        Nmat w (Pi.single j 1) (M *ᵥ (Pi.single i 1 : Fin n → K))
          (M *ᵥ (Pi.single j 1 : Fin n → K)) := by
      rw [Matrix.add_mul, Matrix.add_mul, vecMulVec_mul_sym hM, vecMulVec_mul_sym hM,
        vecMulVec_mul_sym hM, hc0]
      simp [Nmat]
    have hW : Ind2 w (Pi.single j 1 : Fin n → K) := by
      refine ⟨k, j, ?_⟩
      simp [hwk, Pi.single_apply, hkj]
    have hz1 : (M *ᵥ (Pi.single i 1 : Fin n → K)) ⬝ᵥ w = 0 := by
      rw [sym_dot hM, hc0]; simp
    have hz2 : (M *ᵥ (Pi.single j 1 : Fin n → K)) ⬝ᵥ w = 0 := by
      rw [sym_dot hM, hc0]; simp
    have hz3 : (M *ᵥ (Pi.single j 1 : Fin n → K)) ⬝ᵥ (Pi.single j 1 : Fin n → K) = 0 := by
      rw [dot_e, hMv]; exact hjj
    rw [hSM]
    refine ⟨?_, servable_of_N hn hW hMuv ?_⟩
    · rw [det_one_add_N, hz1, hz2, hz3]; ring
    · rw [hz1]; simp
  · -- another pair
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hc0
    have hli : l ≠ i := fun h => hl (h ▸ hci)
    have hlj : l ≠ j := fun h => hl (h ▸ hcj)
    have hu : Ind2 w (Pi.single i 1 : Fin n → K) := by
      refine ⟨k, i, ?_⟩
      simp [hwk, Pi.single_apply, hki]
    have hMwe : Ind2 (M *ᵥ w) (M *ᵥ (Pi.single i 1 : Fin n → K)) := by
      refine ⟨l, j, ?_⟩
      rw [hMu, hcj]
      simp only [mul_zero, zero_mul, sub_zero]
      exact mul_ne_zero hl hr0
    refine pair_ok hn hM hu hMwe ((M *ᵥ w) ⬝ᵥ w) 0 0 rfl ?_ ?_ ?_
    · rw [dot_e, hci]
    · rw [dot_e, hMu]; exact hii
    · rintro ⟨-, -, h, -⟩; exact h rfl

theorem core_one (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = M)
    (hr : ¬ ∃ u v : Fin n → K, vecMulVec u v = M) :
    ∃ S : Matrix (Fin n) (Fin n) K, Sᵀ = S ∧ (1 + S * M).det = 1 ∧
      SiegelServable n K (1 + S * M) := by
  have hsym : ∀ a b, M a b = M b a := fun a b => by simpa using congrFun (congrFun hM b) a
  obtain ⟨i, j, hij⟩ := exists_col_pair hr
  have hne : i ≠ j := by
    rintro rfl
    obtain ⟨p, q, hm⟩ := hij
    exact hm (by ring)
  have hMu : M *ᵥ (Pi.single i 1 : Fin n → K) = fun l => M l i := by
    ext l; simpa using mulVec_e M i l 1
  have hMv : M *ᵥ (Pi.single j 1 : Fin n → K) = fun l => M l j := by
    ext l; simpa using mulVec_e M j l 1
  have hMuv : Ind2 (M *ᵥ (Pi.single i 1 : Fin n → K)) (M *ᵥ (Pi.single j 1 : Fin n → K)) := by
    rw [hMu, hMv]; exact hij
  by_cases hex : M i i = 0 ∧ M j j = 0 ∧ M j i ≠ 0 ∧ (2 : K) = 0
  · obtain ⟨h1, h2, h3, h4⟩ := hex
    exact core_exc hn hM hne hij h1 h2 h3
  · refine pair_ok hn hM (Ind2_single hne) hMuv (M i i) (M j i) (M j j) ?_ ?_ ?_ ?_
    · rw [dot_e, hMu]
    · rw [dot_e, hMu]
    · rw [dot_e, hMv]
    · exact hex

end CFSG.LeanEval.Ore
