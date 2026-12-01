module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegOdd

/-!
# `repair_C_neg`, `n ≥ 5` odd: the move
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

theorem neg_odd [Finite K] (hn5 : 5 ≤ n) (ho : Odd n) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (hCs : Cᵀ = C) (hC : C ≠ 0)
    (hq : Nat.card K = 3) (hdet : (A : Matrix (Fin n) (Fin n) K).det = 1)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (u v : Fin n → K) (huv : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1) :
    SiegelCell n K g := by
  obtain ⟨h3z, h2ne⟩ := three_zero_two_ne hq
  have hu : u ≠ 0 := by
    rintro rfl
    apply hA (-1)
    have : (A : Matrix (Fin n) (Fin n) K) + 1 = 0 := by rw [← huv]; ext i j; simp [vecMulVec_apply]
    rw [neg_smul, one_smul]; exact eq_neg_of_add_eq_zero_left this
  have hv : v ≠ 0 := by
    rintro rfl
    apply hA (-1)
    have : (A : Matrix (Fin n) (Fin n) K) + 1 = 0 := by rw [← huv]; ext i j; simp [vecMulVec_apply]
    rw [neg_smul, one_smul]; exact eq_neg_of_add_eq_zero_left this
  obtain ⟨w, hQw, hw⟩ := exists_aniso_w h2ne (by omega) C hCs hC u hu
  set Q : K := w ⬝ᵥ (C *ᵥ w) with hQ
  set t : K := Q⁻¹ with ht
  have htQ : t * Q = 1 := inv_mul_cancel₀ hQw
  set Am : Matrix (Fin n) (Fin n) K := (A : Matrix (Fin n) (Fin n) K) with hAm
  set y : Fin n → K := w ᵥ* (C * Am) with hy
  set B₀ : Matrix (Fin n) (Fin n) K := t • vecMulVec w w with hB₀
  have hB₀s : B₀ᵀ = B₀ := by
    ext i j; simp [hB₀, vecMulVec_apply, mul_comm]
  have hAu : Am = vecMulVec u v - 1 := by rw [huv]; abel
  have ht0 : t ≠ 0 := inv_ne_zero hQw
  have hE : (1 + B₀ * C) * Am = Am + t • vecMulVec w y := by
    rw [Matrix.add_mul, Matrix.one_mul, hB₀, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
      vecMulVec_mul]
  have hdetT : (1 + B₀ * C).det = 2 := by
    have : B₀ * C = vecMulVec (t • w) (w ᵥ* C) := by
      rw [hB₀, Matrix.smul_mul, vecMulVec_mul]
      ext i j; simp [vecMulVec_apply, mul_assoc]
    rw [this, vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
      dotProduct_smul, ← Matrix.dotProduct_mulVec, smul_eq_mul]
    linear_combination htQ
  have hEa : ∀ a : Fin n → K, v ⬝ᵥ a = 0 → y ⬝ᵥ a = 0 → ((1 + B₀ * C) * Am) *ᵥ a = -a := by
    intro a h1 h2
    rw [hE, Matrix.add_mulVec, Matrix.smul_mulVec, vmv_mulVec, h2, hAu, Matrix.sub_mulVec, vmv_mulVec,
      h1, Matrix.one_mulVec]
    simp
  refine cell_up_mat g hg k0 C B A hform B₀ hB₀s (-1) (Or.inr rfl) (-((1 + B₀ * C) * Am)) ?_ ?_
    (by rw [neg_smul, one_smul, neg_neg])
  · rw [Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow, Matrix.det_mul, hdetT, hdet]
    linear_combination (-1 : K) * h3z
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, ha0, ha⟩ := exists_common_ker (m := 2) (by omega) ![v, y]
    have e1 := ha 0
    have e2 := ha 1
    simp at e1 e2
    have hEc : (1 + B₀ * C) * Am = (-c) • (1 : Matrix (Fin n) (Fin n) K) := by
      rw [neg_smul]; exact neg_eq_iff_eq_neg.1 hc
    have h1 := hEa a e1 e2
    rw [hEc, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    have hc1 : c = 1 := by
      have : (1 - c) • a = 0 := by rw [sub_smul, one_smul]; rw [neg_smul] at h1; 
                                   exact sub_eq_zero.2 (neg_inj.1 h1).symm
      exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right ha0)).symm
    subst hc1
    have hEm : Am + t • vecMulVec w y = -1 := by
      rw [← hE, hEc]; simp
    have hz : vecMulVec u v + t • vecMulVec w y = 0 := by
      have : Am = vecMulVec u v - 1 := hAu
      rw [this] at hEm
      calc _ = vecMulVec u v - 1 + t • vecMulVec w y + 1 := by abel
        _ = 0 := by rw [hEm]; simp
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hb := congrArg (fun M => M *ᵥ (Pi.single i (1 : K) : Fin n → K)) hz
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, vmv_mulVec, Matrix.zero_mulVec] at hb
    by_cases hyb : y ⬝ᵥ (Pi.single i (1 : K) : Fin n → K) = 0
    · rw [hyb] at hb
      simp [dotProduct_single] at hb
      exact hu (hb.resolve_left hi)
    · apply hw (-((v ⬝ᵥ (Pi.single i (1 : K) : Fin n → K)) / (t * (y ⬝ᵥ (Pi.single i (1 : K) : Fin n → K)))))
      have hne : t * (y ⬝ᵥ (Pi.single i (1 : K) : Fin n → K)) ≠ 0 := mul_ne_zero ht0 hyb
      have h5 : (t * (y ⬝ᵥ (Pi.single i (1 : K) : Fin n → K))) • w =
          -((v ⬝ᵥ (Pi.single i (1 : K) : Fin n → K)) • u) := by
        rw [smul_smul, add_comm] at hb; exact eq_neg_of_add_eq_zero_left hb
      calc w = (t * (y ⬝ᵥ (Pi.single i (1 : K) : Fin n → K)))⁻¹ •
            ((t * (y ⬝ᵥ (Pi.single i (1 : K) : Fin n → K))) • w) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = _ := by rw [h5, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> omega
  · rintro - ⟨u', v', h⟩
    obtain ⟨a, ha0, ha⟩ := exists_common_ker (m := 3) (by omega) ![v, y, v']
    have e1 := ha 0
    have e2 := ha 1
    have e3 := ha 2
    simp at e1 e2 e3
    have e : vecMulVec u v + t • vecMulVec w y + vecMulVec u' v' = (2 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
      rw [h, hE, hAu]
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> ring
    have h1 : (vecMulVec u v + t • vecMulVec w y + vecMulVec u' v') *ᵥ a = 0 := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, vmv_mulVec, vmv_mulVec, vmv_mulVec,
        e1, e2, e3]
      simp
    rw [e, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    rcases smul_eq_zero.1 h1 with h1 | h1
    · exact h2ne h1
    · exact ha0 h1

end CFSG.LeanEval.Ore
