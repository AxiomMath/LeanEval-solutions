module

public import LeanEval.Ore.Sporadic.Co2.Sig

/-!
# Element orders from kernel checks
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

variable {D : VecData}

/-- Bitwise equality of two column lists. -/
@[expose] def eqD (D : VecData) (A B : List ℕ) : Bool :=
  (List.range D.d).all fun i => zeroD D.d (A.getD i 0 ^^^ B.getD i 0)

theorem eqD_iff {A B : List ℕ} {g h : J D} (hg : RepL D A g) (hh : RepL D B h) :
    eqD D A B = true ↔ g = h := by
  constructor
  · intro e
    apply mat_injective
    have key : rowsMatrix D.d A.toArray = rowsMatrix D.d B.toArray := by
      ext i j
      simp only [rowsMatrix_apply, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
      unfold eqD at e
      simp only [List.all_eq_true, List.mem_range] at e
      have := zeroD_sound (e i.1 i.2)
      rw [toVecD_xor, vec_add_eq_zero] at this
      exact congrFun this j
    rw [hg.2, hh.2] at key
    exact Matrix.transpose_inj.1 key
  · rintro rfl
    have key : rowsMatrix D.d A.toArray = rowsMatrix D.d B.toArray := by rw [hg.2, hh.2]
    unfold eqD
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    rw [zeroD_iff, toVecD_xor, vec_add_eq_zero]
    funext j
    have := congrFun (congrFun key ⟨i, hi⟩) j
    simpa [rowsMatrix_apply, List.getElem?_toArray, ← List.getD_eq_getElem?_getD] using this

theorem orderOf_of_data {E : List ℕ} {r : J D} (hr : RepL D E r) (n : ℕ) (hn : 0 < n)
    (h1 : eqD D (powL D E n) (idL D) = true)
    (h2 : ∀ p ∈ n.primeFactors, eqD D (powL D E (n / p)) (idL D) = false) :
    orderOf r = n := by
  apply orderOf_eq_of_pow_and_pow_div_prime hn
  · exact (eqD_iff (repL_powL hr n) repL_one).1 h1
  · intro p hp hpn hone
    have := h2 p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn.ne'⟩)
    have h3 := (eqD_iff (repL_powL hr (n / p)) repL_one).2 hone
    rw [h3] at this
    exact Bool.noConfusion this

end CFSG.LeanEval.Ore.Co2M
