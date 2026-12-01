module

public import LeanEval.Ore.Lie.PSL.SmallField.RegMain
public import LeanEval.Ore.Lie.PSL.SmallField.RegTrans
public import Mathlib.RingTheory.Nilpotent.Basic

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

universe u

variable {K : Type u} [Field K]

/-- the standard transvection `1 + e_last e_0ᵀ` -/
def stdTrans (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) K :=
  1 + vecMulVec (Pi.single (Fin.last (k + 1)) 1) (Pi.single 0 1)

theorem shift_lower (k : ℕ) :
    (∀ i j : Fin (k + 2), i.val ≤ j.val → (CFSG.LeanEval.Ore.shiftMat (k + 2) K) i j = 0) ∧
    (∀ i j : Fin (k + 2), i.val = j.val + 1 → (CFSG.LeanEval.Ore.shiftMat (k + 2) K) i j = 1) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · simp only [CFSG.LeanEval.Ore.shiftMat, Matrix.of_apply]
    rw [if_neg (by omega)]
  · simp only [CFSG.LeanEval.Ore.shiftMat, Matrix.of_apply]
    rw [if_pos h]

theorem std_regUnip_shift (k : ℕ) :
    CFSG.LeanEval.Ore.IsRegUnip (CFSG.LeanEval.Ore.shiftMat (k + 2) K + 1) :=
  isRegUnip_of_lower _ (shift_lower k).1 (shift_lower k).2

theorem regUnip_exists_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (h : CFSG.LeanEval.Ore.IsRegUnip M) : ∃ Mi : Matrix (Fin n) (Fin n) K, M * Mi = 1 ∧ Mi * M = 1 := by
  have hn : IsNilpotent (M - 1) := ⟨n, h.2⟩
  have hu : IsUnit M := by
    have := IsNilpotent.isUnit_one_add hn
    rwa [add_sub_cancel] at this
  obtain ⟨u, hu⟩ := hu
  exact ⟨↑u⁻¹, by rw [← hu]; exact u.mul_inv, by rw [← hu]; exact u.inv_mul⟩

theorem id_fact (k : ℕ) :
    ∃ B E : Matrix (Fin (k + 2)) (Fin (k + 2)) K, CFSG.LeanEval.Ore.IsRegUnip B ∧
      CFSG.LeanEval.Ore.IsRegUnip E ∧ (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) K) = B * E := by
  obtain ⟨Ri, h1, h2⟩ := regUnip_exists_inv (std_regUnip_shift (K := K) k)
  exact ⟨_, Ri, std_regUnip_shift k, isRegUnip_inv h1 h2 (std_regUnip_shift k), h1.symm⟩

theorem std_trans_fact (k : ℕ) (hk : 1 ≤ k) :
    ∃ B E : Matrix (Fin (k + 2)) (Fin (k + 2)) K, CFSG.LeanEval.Ore.IsRegUnip B ∧
      CFSG.LeanEval.Ore.IsRegUnip E ∧ stdTrans k = B * E := by
  set S : Matrix (Fin (k + 2)) (Fin (k + 2)) K := CFSG.LeanEval.Ore.shiftMat (k + 2) K with hS
  set Ev : Matrix (Fin (k + 2)) (Fin (k + 2)) K :=
    vecMulVec (Pi.single (Fin.last (k + 1)) 1) (Pi.single 0 1) with hEv
  obtain ⟨Ri, h1, h2⟩ := regUnip_exists_inv (std_regUnip_shift (K := K) k)
  have hES : Ev * S = 0 := by
    rw [hEv, vecMulVec_mul]
    have : (Pi.single (0 : Fin (k + 2)) (1 : K)) ᵥ* S = 0 := by
      funext j
      rw [Matrix.single_one_vecMul]
      exact (shift_lower (K := K) k).1 0 j (Nat.zero_le _)
    rw [this]; ext i j; simp [vecMulVec_apply]
  have hC : stdTrans k * (S + 1) = (S + Ev) + 1 := by
    unfold stdTrans
    rw [← hEv, add_mul, one_mul, mul_add, mul_one, hES]
    abel
  have hreg : CFSG.LeanEval.Ore.IsRegUnip ((S + Ev) + 1) := by
    apply isRegUnip_of_lower
    · intro i j hij
      have h0 := (shift_lower (K := K) k).1 i j hij
      simp only [hS] at h0 ⊢
      rw [Matrix.add_apply, h0, hEv, vecMulVec_apply]
      by_cases hi : i = Fin.last (k + 1)
      · subst hi
        have : j ≠ 0 := by
          intro hj; subst hj
          simp at hij <;> omega
        simp [Pi.single_apply, this]
      · simp [Pi.single_apply, hi]
    · intro i j hij
      have h0 := (shift_lower (K := K) k).2 i j hij
      simp only [hS] at h0 ⊢
      rw [Matrix.add_apply, h0, hEv, vecMulVec_apply]
      have : ¬ (i = Fin.last (k + 1) ∧ j = 0) := by
        rintro ⟨hi, hj⟩
        subst hi; subst hj
        simp at hij <;> omega
      by_cases hi : i = Fin.last (k + 1)
      · have hj : j ≠ 0 := fun hj => this ⟨hi, hj⟩
        simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, hi]
  refine ⟨(S + Ev) + 1, Ri, hreg, isRegUnip_inv h1 h2 (std_regUnip_shift k), ?_⟩
  rw [← hC, mul_assoc, h1, mul_one]

theorem trans_fact [Fintype K] (hK : Fintype.card K = 2) (k : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hdet : IsUnit A.det) (hr : RankOne A) :
    ∃ B E : Matrix (Fin (k + 2)) (Fin (k + 2)) K, CFSG.LeanEval.Ore.IsRegUnip B ∧
      CFSG.LeanEval.Ore.IsRegUnip E ∧ A = B * E := by
  classical
  obtain ⟨a, b, ha, hb, hAab⟩ := hr
  have hA : A = 1 + vecMulVec a b := by rw [← hAab]; abel
  have hK2 : ∀ x : K, x = 0 ∨ x = 1 := by
    intro x
    by_contra h
    push Not at h
    have h1 : Fintype.card K ≥ 3 := by
      have : ({0, 1, x} : Finset K).card = 3 := by
        rw [Finset.card_eq_three]
        exact ⟨0, 1, x, zero_ne_one, Ne.symm h.1, Ne.symm h.2, rfl⟩
      calc 3 = ({0, 1, x} : Finset K).card := this.symm
        _ ≤ Fintype.card K := Finset.card_le_univ _
    omega
  have h11 : (1 : K) + 1 = 0 := by
    rcases hK2 (1 + 1) with h | h
    · exact h
    · exfalso
      have : (1 : K) = 0 := by
        have h' : (1 : K) + 1 = 1 + 0 := by rw [h, add_zero]
        exact add_left_cancel h'
      exact one_ne_zero this
  have hba : b ⬝ᵥ a = 0 := by
    by_contra hne
    have hs : b ⬝ᵥ a = 1 := (hK2 _).resolve_left hne
    have h0 : A *ᵥ a = 0 := by
      funext i
      simp [hA, add_mulVec, vecMulVec_mulVec, hs, h11]
      have := congrArg (fun t => a i * t) h11
      simpa [mul_add] using this
    have hinj := (Matrix.mulVec_injective_iff_isUnit (A := A)).2
      ((Matrix.isUnit_iff_isUnit_det A).2 hdet)
    exact ha (hinj (by rw [h0, mulVec_zero]))
  obtain ⟨Ti, Tm, h1, h2, hT1, hT2⟩ := exists_adapted k a b ha hb hba
  have hTa : Tm *ᵥ a = Pi.single (Fin.last (k + 1)) 1 := by
    rw [← hT1, mulVec_mulVec, h2, one_mulVec]
  have hconj : Tm * A * Ti = stdTrans k := by
    rw [hA, mul_add, add_mul, mul_one, h2, stdTrans, mul_vecMulVec, vecMulVec_mul, hTa, hT2]
  obtain ⟨B0, E0, hB0, hE0, hAB⟩ := std_trans_fact (K := K) k hk
  refine ⟨Ti * B0 * Tm, Ti * E0 * Tm, isRegUnip_conj Ti Tm h1 h2 hB0,
    isRegUnip_conj Ti Tm h1 h2 hE0, ?_⟩
  have : A = Ti * stdTrans k * Tm := by
    rw [← hconj]
    calc A = (Ti * Tm) * A * (Ti * Tm) := by rw [h1]; simp
      _ = Ti * (Tm * A * Ti) * Tm := by simp only [mul_assoc]
  rw [this, hAB]
  calc Ti * (B0 * E0) * Tm = Ti * B0 * (Tm * Ti) * E0 * Tm := by rw [h2, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem regunip_matrix [Fintype K] (hK : Fintype.card K = 2) (j : ℕ)
    (A : Matrix (Fin (j + 3)) (Fin (j + 3)) K) (hdet : IsUnit A.det) :
    ∃ B E : Matrix (Fin (j + 3)) (Fin (j + 3)) K, CFSG.LeanEval.Ore.IsRegUnip B ∧
      CFSG.LeanEval.Ore.IsRegUnip E ∧ A = B * E := by
  by_cases h1 : A = 1
  · subst h1
    exact id_fact (j + 1)
  by_cases hr : RankOne A
  · exact trans_fact hK (j + 1) (by omega) A hdet hr
  · have hg : Good A := ⟨hdet, hr, fun _ => h1⟩
    have hne : (Pi.single 0 1 : Fin (j + 3) → K) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp at this
    obtain ⟨B, E, hB, hE, hAB, -, -⟩ := T_all hK j A hg _ _ hne hne
    exact ⟨B, E, hB, hE, hAB⟩

theorem det_one_of_isUnit [Fintype K] (hK : Fintype.card K = 2) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : IsUnit M.det) : M.det = 1 := by
  classical
  have hsub : Subsingleton Kˣ :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_units, hK])
  obtain ⟨u, hu⟩ := h
  rw [← hu, Subsingleton.elim u 1]; rfl

theorem isUnit_det_of_regUnip {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (h : CFSG.LeanEval.Ore.IsRegUnip M) : IsUnit M.det := by
  obtain ⟨Mi, h1, h2⟩ := regUnip_exists_inv h
  exact Matrix.isUnit_det_of_right_inverse h1

end CFSG.LeanEval.Ore.F2
