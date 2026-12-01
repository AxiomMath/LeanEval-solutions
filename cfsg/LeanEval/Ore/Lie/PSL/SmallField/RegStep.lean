module

public import LeanEval.Ore.Lie.PSL.SmallField.RegBlk

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

variable {K : Type*} [Field K]

/-- `A = B * E` with `B`, `E` regular unipotent, `c0` outside the image of `B - 1`
and `r0` not killing the fixed vector of `E`. -/
@[expose] def RFact {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c0 r0 : Fin n → K) : Prop :=
  ∃ B E : Matrix (Fin n) (Fin n) K, CFSG.LeanEval.Ore.IsRegUnip B ∧ CFSG.LeanEval.Ore.IsRegUnip E ∧
    A = B * E ∧ ((B - 1) ^ (n - 1)) *ᵥ c0 ≠ 0 ∧ r0 ᵥ* ((E - 1) ^ (n - 1)) ≠ 0

theorem rblk_zero_eq {m : ℕ} : rblk (0 : K) (0 : Fin m → K) (0 : Fin m → K) (0 : Matrix (Fin m) (Fin m) K) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem rblk_ne_zero_of_col {m : ℕ} (v : Fin m → K) (N : Matrix (Fin m) (Fin m) K) (hv : v ≠ 0) :
    rblk (0 : K) 0 v N ≠ 0 := by
  intro h
  apply hv
  funext i
  have := congrFun (congrFun h i.succ) 0
  simpa using this

theorem rblk_ne_zero_of_row {m : ℕ} (w : Fin m → K) (N : Matrix (Fin m) (Fin m) K) (hw : w ≠ 0) :
    rblk (0 : K) w 0 N ≠ 0 := by
  intro h
  apply hw
  funext j
  have := congrFun (congrFun h 0) j.succ
  simpa using this

theorem step {k : ℕ} (D' : Matrix (Fin (k+1)) (Fin (k+1)) K) (c r : Fin (k+1) → K)
    (h : RFact D' c r) (c0 r0 : Fin (k+2) → K) (hc0 : c0 0 = 1) (hr0 : r0 0 = 1) :
    RFact (rblk 1 r c (D' + vecMulVec c r)) c0 r0 := by
  obtain ⟨B', E', ⟨hB1, hB2⟩, ⟨hE1, hE2⟩, hD, hc, hr⟩ := h
  simp only [Nat.add_sub_cancel] at hB1 hB2 hE1 hE2 hc hr
  have e1 : rblk (1 : K) 0 c B' - 1 = rblk 0 0 c (B' - 1) := by
    rw [← rblk_one, rblk_sub]; simp
  have e2 : rblk (1 : K) r 0 E' - 1 = rblk 0 r 0 (E' - 1) := by
    rw [← rblk_one, rblk_sub]; simp
  have pB : (rblk (1 : K) 0 c B' - 1) ^ (k + 1) = rblk 0 0 ((B' - 1) ^ k *ᵥ c) 0 := by
    rw [e1, rblk_pow_lower, hB2]
  have pB2 : (rblk (1 : K) 0 c B' - 1) ^ (k + 2) = 0 := by
    have h1 : (rblk (1 : K) 0 c B' - 1) ^ (k + 2)
        = (rblk (1 : K) 0 c B' - 1) ^ (k + 1) * (rblk (1 : K) 0 c B' - 1) := pow_succ _ (k + 1)
    rw [h1, e1, rblk_pow_lower, hB2, rblk_mul]
    exact (rblk_congr (m := k + 1) (by simp) (by funext j; simp) (by funext i; simp)
      (by ext i j; simp)).trans rblk_zero_eq
  have pE : (rblk (1 : K) r 0 E' - 1) ^ (k + 1) = rblk 0 (r ᵥ* (E' - 1) ^ k) 0 0 := by
    rw [e2, rblk_pow_upper, hE2]
  have pE2 : (rblk (1 : K) r 0 E' - 1) ^ (k + 2) = 0 := by
    have h1 : (rblk (1 : K) r 0 E' - 1) ^ (k + 2)
        = (rblk (1 : K) r 0 E' - 1) ^ (k + 1) * (rblk (1 : K) r 0 E' - 1) := pow_succ _ (k + 1)
    rw [h1, e2, rblk_pow_upper, hE2, rblk_mul]
    refine (rblk_congr (m := k + 1) (by simp) ?_ (by funext i; simp) (by ext i j; simp)).trans
      rblk_zero_eq
    funext j
    have : (r ᵥ* (E' - 1) ^ k) ᵥ* (E' - 1) = 0 := by
      rw [vecMul_vecMul, ← pow_succ, hE2, vecMul_zero]
    simp [this]
  refine ⟨rblk 1 0 c B', rblk 1 r 0 E', ⟨?_, pB2⟩, ⟨?_, pE2⟩, ?_, ?_, ?_⟩
  · show (rblk (1 : K) 0 c B' - 1) ^ (k + 1) ≠ 0
    rw [pB]; exact rblk_ne_zero_of_col _ _ hc
  · show (rblk (1 : K) r 0 E' - 1) ^ (k + 1) ≠ 0
    rw [pE]; exact rblk_ne_zero_of_row _ _ hr
  · rw [rblk_mul]
    refine rblk_congr (by simp) (by funext j; simp) (by funext i; simp) ?_
    ext i j
    simp [hD, vecMulVec_apply, add_comm]
  · show ((rblk (1 : K) 0 c B' - 1) ^ (k + 1)) *ᵥ c0 ≠ 0
    rw [pB]
    intro hz
    apply hc
    funext i
    have := congrFun hz i.succ
    simpa [mulVec, dotProduct, Fin.sum_univ_succ, hc0] using this
  · show r0 ᵥ* ((rblk (1 : K) r 0 E' - 1) ^ (k + 1)) ≠ 0
    rw [pE]
    intro hz
    apply hr
    funext j
    have := congrFun hz j.succ
    simpa [vecMul, dotProduct, Fin.sum_univ_succ, hr0] using this

end CFSG.LeanEval.Ore.F2
