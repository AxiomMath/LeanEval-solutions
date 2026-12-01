module

public import LeanEval.Ore.Sporadic.M3B.Normal3.CheckBase

/-!
# M-3B P10′: every non-trivial central element of `P̄` has `-1` in its normal closure in `R`
-/

public section

namespace CFSG.LeanEval.Ore.M3B.N3

theorem winv_letters : ∀ w : List ℤ, (∀ l ∈ w, l ∈ [1, 2, 3, -1, -2, -3]) →
    ∀ l ∈ winv w, l ∈ [1, 2, 3, -1, -2, -3] := by
  intro w hw l hl
  unfold winv at hl
  simp only [List.mem_map, List.mem_reverse] at hl
  obtain ⟨m, hm, rfl⟩ := hl
  have := hw m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  omega

theorem Wg_winv (w : List ℤ) (hw : ∀ l ∈ w, l ∈ [1, 2, 3, -1, -2, -3])
    (h1 : mm (Wc w) (Wc (winv w)) = cId) : Wg (winv w) = (Wg w)⁻¹ := by
  symm
  rw [inv_eq_iff_mul_eq_one]
  apply Units.ext
  apply cMat_inj
  rw [Units.val_mul, cMat_mul, cMat_Wg w hw, cMat_Wg _ (winv_letters w hw), h1, Units.val_one,
    cId_ok]

theorem cMat_pow (x : GLt) (m : ℕ) : cMat ((x ^ m : GLt) : Mat) = powC (cMat (x : Mat)) m := by
  induction m with
  | zero => simp [powC, cId_ok]
  | succ m ih => rw [pow_succ, Units.val_mul, cMat_mul, ih]; rfl

theorem neg_one_of_central (N : Subgroup GLt)
    (hN : ∀ w : List ℤ, (∀ l ∈ w, l ∈ [1, 2, 3, -1, -2, -3]) → ∀ n ∈ N, Wg w * n * (Wg w)⁻¹ ∈ N)
    (z : GLt) (hzN : z ∈ N) (hz : cMat (z : Mat) ∈ Zlit) (hne : cMat (z : Mat) ≠ cId) :
    (-1 : GLt) ∈ N := by
  obtain ⟨hl9, hlW, hlM, h0, hall⟩ := ids_ok
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hz
  rw [hl9] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne
    rw [← hkz]
    exact (List.getD_eq_getElem _ _ _).symm.trans h0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j < 8 := by omega
  obtain ⟨hlet, hinv1, -, hpow⟩ := hall j hj
  have hzc : Zlit.getD (j + 1) 0 = cMat (z : Mat) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl9]; omega)]
    simpa using hkz
  set w := idW.getD j [] with hw
  have hgi := Wg_winv w hlet hinv1
  have hx : cMat ((z * (Wg w * z * (Wg w)⁻¹) : GLt) : Mat) = xcode (cMat (z : Mat)) w := by
    rw [Units.val_mul, Units.val_mul, Units.val_mul, cMat_mul, cMat_mul, cMat_mul, cMat_Wg w hlet,
      ← hgi, Units.val, cMat_Wg _ (winv_letters w hlet)]
    rfl
  have hxN : z * (Wg w * z * (Wg w)⁻¹) ∈ N := N.mul_mem hzN (hN w hlet z hzN)
  have hneg : (z * (Wg w * z * (Wg w)⁻¹)) ^ (idM.getD j 0) = (-1 : GLt) := by
    apply Units.ext
    apply cMat_inj
    rw [cMat_pow, hx]
    rw [hzc] at hpow
    rw [hpow]
    rw [Units.val_neg, Units.val_one]
    exact cNeg_ok.symm
  rw [← hneg]
  exact N.pow_mem hxN _

end CFSG.LeanEval.Ore.M3B.N3
