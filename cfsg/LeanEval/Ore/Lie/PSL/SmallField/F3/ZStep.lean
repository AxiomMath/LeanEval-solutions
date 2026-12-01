module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZStepAux
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZCent
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycBasic

/-!
Conjugation invariance and the Schur-complement step for `RFactZ` (statements; sorried).

`stepZ`: `B_new = rblk 1 0 c B'`, `E_new = rblk 1 r 0 E'`; `ClsZ B_new` needs the cyclicity argument
(`B'` cyclic with vector `v'`, `c ∉ im (B'-1)`; take `u = (1, Q(B')v')` with `Q` chosen so that
`P + (X-1)Q` is coprime to the charpoly, where `c = P(B')v'`), `c0_new ∉ im (B_new - 1)` because
`im (B_new - 1) ⊆ {first coordinate 0}`, and `ker (E_new - 1) = K e_0` because `r` does not vanish on
`ker (E' - 1)`.  Same proof as F2 `step` (RegStep.lean) plus the cyclicity.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Polynomial CFSG.LeanEval.Ore.F2 CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K]

theorem clsZ_unit_conj {m : ℕ} {M : Matrix (Fin m) (Fin m) K} (P : (Matrix (Fin m) (Fin m) K)ˣ)
    (h : ClsZ M) : ClsZ ((P : Matrix (Fin m) (Fin m) K) * M * (↑P⁻¹ : Matrix (Fin m) (Fin m) K)) := by
  obtain ⟨h1, v, hv⟩ := h
  refine ⟨?_, _, isCyclicVec_conj P hv⟩
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]; exact h1

theorem clsZ_isUnit_det_of_inv {m : ℕ} (hm : 2 ≤ m) {E : Matrix (Fin m) (Fin m) K}
    (h : ClsZ E⁻¹) : IsUnit E.det := by
  by_contra hne
  have h0 : E⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit E hne
  have hd := clsZ_det hm h
  rw [h0] at hd
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [Matrix.det_zero] at hd
  exact zero_ne_one hd

theorem rfactZ_conj {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) K} {c0 r0 : Fin n → K}
    (T Ti : Matrix (Fin n) (Fin n) K) (h1 : T * Ti = 1) (h2 : Ti * T = 1)
    (h : RFactZ A c0 r0) : RFactZ (T * A * Ti) (T *ᵥ c0) (r0 ᵥ* Ti) := by
  obtain ⟨B, E, hB, hE, hAeq, hc, f, hf0, hf, hrf⟩ := h
  let P : (Matrix (Fin n) (Fin n) K)ˣ := ⟨T, Ti, h1, h2⟩
  have hPT : (P : Matrix (Fin n) (Fin n) K) = T := rfl
  have hPi : (↑P⁻¹ : Matrix (Fin n) (Fin n) K) = Ti := rfl
  have hEu := clsZ_isUnit_det_of_inv hn hE
  have hEE : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hEu
  have hinv : (T * E * Ti)⁻¹ = T * E⁻¹ * Ti := by
    apply Matrix.inv_eq_right_inv
    calc T * E * Ti * (T * E⁻¹ * Ti) = T * E * (Ti * T) * E⁻¹ * Ti := by simp only [Matrix.mul_assoc]
      _ = T * (E * E⁻¹) * Ti := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEE, Matrix.mul_one, h1]
  refine ⟨T * B * Ti, T * E * Ti, ?_, ?_, ?_, ?_, T *ᵥ f, ?_, ?_, ?_⟩
  · have := clsZ_unit_conj P hB; rwa [hPT, hPi] at this
  · rw [hinv]; have := clsZ_unit_conj P hE; rwa [hPT, hPi] at this
  · rw [hAeq]
    calc T * (B * E) * Ti = T * B * (Ti * T) * E * Ti := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro hmem
    apply hc
    obtain ⟨u, hu⟩ := hmem
    refine ⟨Ti *ᵥ u, ?_⟩
    show (B - 1) *ᵥ (Ti *ᵥ u) = c0
    have e1 : (T * B * Ti - 1) = T * (B - 1) * Ti := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
    have : (T * (B - 1) * Ti) *ᵥ u = T *ᵥ c0 := by rw [← e1]; exact hu
    have h3 : Ti *ᵥ ((T * (B - 1) * Ti) *ᵥ u) = Ti *ᵥ (T *ᵥ c0) := by rw [this]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h3
    have e2 : Ti * (T * (B - 1) * Ti) = (B - 1) * Ti := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [e2, h2, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h3
    exact h3
  · intro h0
    apply hf0
    have := congrArg (fun w => Ti *ᵥ w) h0
    simpa [Matrix.mulVec_mulVec, h2] using this
  · have e1 : (T * E * Ti - 1) = T * (E - 1) * Ti := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
    rw [e1, Matrix.mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_one, ← Matrix.mulVec_mulVec, hf]
    simp
  · rw [Matrix.dotProduct_mulVec, vecMul_vecMul, h2, vecMul_one]
    simpa using hrf

theorem det_isUnit_of_clsZ {m : ℕ} {N : Matrix (Fin m) (Fin m) K} (h : ClsZ N) : IsUnit N.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, h.1, Polynomial.coeff_zero_eq_eval_zero]
  refine (isUnit_one.neg.pow _).mul (isUnit_iff_ne_zero.2 ?_)
  simp

theorem stepZ {k : ℕ} (hk : 2 ≤ k) (D' : Matrix (Fin (k+1)) (Fin (k+1)) K) (c r : Fin (k+1) → K)
    (h : RFactZ D' c r) (c0 r0 : Fin (k+2) → K) (hc0 : c0 0 = 1) (hr0 : r0 0 = 1) :
    RFactZ (rblk 1 r c (D' + vecMulVec c r)) c0 r0 := by
  obtain ⟨B', E', hB', hE', hD, hcB, f, hf0, hEf, hrf⟩ := h
  have hIB := isCyc_of_clsZ hB'
  have hIE := isCyc_of_clsZ hE'
  have hg1 : B'.charpoly = (X - 1) * ((X - 1) ^ (k - 2) * (X ^ 2 + 1)) := by
    rw [hB'.1]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show j + 2 + 1 - 2 = j + 1 by omega, pow_succ]
    ring
  have hg1' : (E'⁻¹).charpoly = (X - 1) * ((X - 1) ^ (k - 2) * (X ^ 2 + 1)) := by
    rw [hE'.1]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show j + 2 + 1 - 2 = j + 1 by omega, pow_succ]
    ring
  have hdetN : IsUnit (E'⁻¹).det := det_isUnit_of_clsZ hE'
  have hdetE : IsUnit E'.det := by
    by_contra hne
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hne] at hdetN
    simp at hdetN
  have hEN : E' * E'⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetE
  have hNf : E'⁻¹ *ᵥ f = f := by
    have : E' *ᵥ f = f := by
      have := sub_eq_zero.1 (by simpa [Matrix.sub_mulVec] using hEf)
      exact this
    calc E'⁻¹ *ᵥ f = E'⁻¹ *ᵥ (E' *ᵥ f) := by rw [this]
      _ = f := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetE, Matrix.one_mulVec]
  -- the inverse of `E_new`
  have hEinv : (rblk (1 : K) r 0 E')⁻¹ = rblk 1 (-(r ᵥ* E'⁻¹)) 0 E'⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [rblk_mul, ← rblk_one]
    refine rblk_congr (by simp) ?_ (by funext i; simp) ?_
    · funext j; simp
    · ext i j; simp [hEN]
  refine ⟨rblk 1 0 c B', rblk 1 r 0 E', ?_, ?_, ?_, ?_, ?_⟩
  · refine clsZ_of_isCyc (isCyc_rblk_lower B' hIB hg1 c hcB) ?_
    rw [hg1]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show j + 2 + 1 - 2 = j + 1 by omega, pow_succ,
      show j + 2 + 2 - 2 = j + 2 by omega]
    ring
  · rw [hEinv]
    refine clsZ_of_isCyc (isCyc_rblk_upper E'⁻¹ hIE hg1' (-(r ᵥ* E'⁻¹)) ⟨f, ?_, ?_⟩) ?_
    · rw [Matrix.sub_mulVec, hNf, Matrix.one_mulVec, sub_self]
    · rw [neg_dotProduct, ← Matrix.dotProduct_mulVec, hNf]
      exact neg_ne_zero.2 hrf
    · rw [hg1']
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp only [Nat.add_sub_cancel, show j + 2 + 1 - 2 = j + 1 by omega, pow_succ,
        show j + 2 + 2 - 2 = j + 2 by omega]
      ring
  · rw [rblk_mul]
    refine rblk_congr (by simp) (by funext j; simp) (by funext i; simp) ?_
    ext i j
    simp [hD, vecMulVec_apply, add_comm]
  · rintro ⟨x, hx⟩
    have e1 : rblk (1 : K) 0 c B' - 1 = rblk 0 0 c (B' - 1) := by
      rw [← rblk_one, rblk_sub]; simp
    have hx' : (rblk (1 : K) 0 c B' - 1) *ᵥ x = c0 := hx
    rw [e1] at hx'
    have := congrFun hx' 0
    simp [mulVec, dotProduct, Fin.sum_univ_succ, hc0] at this
  · refine ⟨Fin.cons 1 0, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · have e2 : rblk (1 : K) r 0 E' - 1 = rblk 0 r 0 (E' - 1) := by
        rw [← rblk_one, rblk_sub]; simp
      rw [e2, rblk_mulVec_cons]
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [dotProduct, Fin.sum_univ_succ, hr0]

end CFSG.LeanEval.Ore.F3
