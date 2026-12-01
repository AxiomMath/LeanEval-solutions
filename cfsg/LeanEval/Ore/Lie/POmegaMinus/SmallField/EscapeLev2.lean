module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeAlg
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeMain
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeSelAux

/-!
# Escape, case `H = Lev(R)`: conjugation by the `Q⁻` Eichler element `E(f_y, a_α)`, `yᵀa = 1`

For `H` with `um = up = 1`, the conjugate `g⁻¹ H g` is again a cell element with the same `R`
but `tAE = -α bᵀ ≠ 0`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem qa_eq_zero (hc : ∀ c : K, c = 0 ∨ c = 1) (h2 : (2 : K) = 0) (w : Fin 2 → K)
    (h : QA (1 : K) 1 w = 0) : w = 0 := by
  have h3 : (1 : K) + 1 + 1 = 1 := by linear_combination h2
  ext i; fin_cases i <;> simp <;>
  · rcases hc (w 0) with h0 | h0 <;> rcases hc (w 1) with h1 | h1 <;>
      simp [QA, h0, h1, h3] at h ⊢ <;> assumption

/-- the conjugating element -/
theorem lev_step (hK2 : Nat.card K = 2) (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1)
    (hC : CellB (H : Matrix (Idx m) (Idx m) K))
    (hr : (tEE (H : Matrix (Idx m) (Idx m) K) - 1).rank = 1)
    (hum : tAE (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tFE (H : Matrix (Idx m) (Idx m) K) = 0)
    (hup : tEA (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tEF (H : Matrix (Idx m) (Idx m) K) = 0) :
    ∃ g : GL (Idx m) K, g ∈ Iso m K 1 1 ∧
      CellB ((g⁻¹ * H * g : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) ∧
      (tEE ((g⁻¹ * H * g : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) - 1).rank = 1 ∧
      ¬ (tAE ((g⁻¹ * H * g : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 0 ∧
        tFE ((g⁻¹ * H * g : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 0) := by
  classical
  obtain ⟨hc, h2⟩ := sel_char hK2
  have hiso := (iso_blocks 1 1 H).1 hI
  obtain ⟨hu, hpiv⟩ := hC
  obtain ⟨a, b, ha, hb, hRab⟩ := exists_vecMulVec_of_rank_eq_one _ hr
  generalize hM : (H : Matrix (Idx m) (Idx m) K) = M at *
  have hAA : tAA M = 1 := by rw [hpiv, hum.1, hup.1]; simp
  have hAF : tAF M = 0 := by
    have hq : ∀ y : Fin m → K, tAF M *ᵥ y = 0 := fun y => by
      apply qa_eq_zero hc h2
      have := hiso 0 y 0
      simpa [hup.2, hum.1, hum.2, hup.1, QA] using this
    ext i j
    simpa [Matrix.mulVec_single_one] using congrFun (hq (Pi.single j 1)) i
  obtain ⟨R, S, T, hMeq⟩ : ∃ (R : Matrix (Fin m) (Fin m) K) (S T : _), M = blk3 R 0 0 0 1 0 0 S T := by
    refine ⟨tEE M, tFA M, tFF M, ?_⟩
    conv_lhs => rw [← blk3_toBlk M]
    rw [hup.1, hup.2, hum.1, hum.2, hAA, hAF]
  subst hMeq
  simp only [tEE_blk3] at hRab hr hu
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; push_neg at h; exact ha (funext h)
  have hai : a i = 1 := (hc _).resolve_left hi
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push_neg at h; exact hb (funext h)
  have hbj : b j = 1 := (hc _).resolve_left hj
  set α : Fin 2 → K := ![1, 0] with hα
  have hQα : QA (1 : K) 1 α = 1 := by simp [QA, hα]
  set y : Fin m → K := Pi.single i 1 with hy
  have hya : y ⬝ᵥ a = 1 := by simp [hy, single_dotProduct, hai]
  set D0 : Matrix (Fin 2) (Fin m) K := Matrix.vecMulVec α y with hD0
  set F0 : Matrix (Fin m) (Fin m) K := Matrix.vecMulVec y y with hF0
  have h0 : ∀ x : Fin m → K, x ⬝ᵥ (F0 *ᵥ x) + QA 1 1 (D0 *ᵥ x) = 0 := by
    intro x
    rw [hF0, hD0, mulVec_vecMulVec', mulVec_vecMulVec', QA_smul, hQα, dotProduct_smul,
      dotProduct_comm x y]
    simp only [smul_eq_mul, mul_one]
    linear_combination (y ⬝ᵥ x) ^ 2 * h2
  refine ⟨umGL D0 F0 (Gm 1 1 D0), umGL_mem_iso 1 1 D0 F0 h0, ?_⟩
  have hM1 : (((umGL D0 F0 (Gm 1 1 D0))⁻¹ * H * umGL D0 F0 (Gm 1 1 D0) : GL (Idx m) K) :
      Matrix (Idx m) (Idx m) K) =
      umInvM D0 F0 (Gm 1 1 D0) * blk3 R 0 0 0 1 0 0 S T * umM D0 F0 (Gm 1 1 D0) := by
    rw [Units.val_mul, Units.val_mul, hM]; rfl
  rw [hM1]
  have hEE : tEE (umInvM D0 F0 (Gm 1 1 D0) * blk3 R 0 0 0 1 0 0 S T * umM D0 F0 (Gm 1 1 D0)) = R := by
    simp only [umInvM, umM, mul_blocks, tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3,
      tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
    simp
  have hEA : tEA (umInvM D0 F0 (Gm 1 1 D0) * blk3 R 0 0 0 1 0 0 S T * umM D0 F0 (Gm 1 1 D0)) = 0 := by
    simp only [umInvM, umM, mul_blocks, tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3,
      tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
    simp
  have hAE : tAE (umInvM D0 F0 (Gm 1 1 D0) * blk3 R 0 0 0 1 0 0 S T * umM D0 F0 (Gm 1 1 D0)) =
      -(D0 * (R - 1)) := by
    simp only [umInvM, umM, mul_blocks, tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3,
      tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
    simp
    rw [Matrix.mul_sub, Matrix.mul_one]; abel
  have hAA1 : tAA (umInvM D0 F0 (Gm 1 1 D0) * blk3 R 0 0 0 1 0 0 S T * umM D0 F0 (Gm 1 1 D0)) = 1 := by
    simp only [umInvM, umM, mul_blocks, tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3,
      tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
    simp
  refine ⟨⟨by rw [hEE]; exact hu, by rw [hAA1, hEA]; simp⟩, by rw [hEE]; exact hr, ?_⟩
  rintro ⟨h, -⟩
  rw [hAE, hRab, hD0, vMV_mul_vMV, hya, one_smul] at h
  have := congrFun (congrFun h 0) j
  have hα0 : α 0 = 1 := by simp [hα]
  simp only [Matrix.neg_apply, Matrix.vecMulVec_apply, hα0, hbj] at this
  simp at this

end CFSG.LeanEval.Ore.OmegaMinus
