module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeCell

/-!
# Escape, block algebra: conjugating a cell element by the Eichler element `c(α, x)`

Over `𝔽₂` (`b = c = 1`, `2 = 0`), for `x ∈ E` and `α ∈ A ∖ 0`, the matrix
`cMat α x = upM (x ⊗ Jα) (x ⊗ x) (α ⊗ x)` is the Eichler element `E(e_x, a_α)`: an involutive isometry in `Q⁺`.
If `H = umM D F (Gm D) · Lev(R) · upM Bu Cu Yu` and `D x = 0`, then `c H c` is again a cell element,
with `E`-block `(1 + x τᵀ) R`, `τ = Dᵀ J α + Fᵀ x`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

/-- the Eichler element `E(e_x, a_α)` (over `𝔽₂`). -/
@[expose] def cMat (α : Fin 2 → K) (x : Fin m → K) : Matrix (Idx m) (Idx m) K :=
  upM (Matrix.vecMulVec x (JA 1 1 *ᵥ α)) (Matrix.vecMulVec x x) (Matrix.vecMulVec α x)

/-- the row vector `τ` -/
@[expose] def tauV (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K) (α : Fin 2 → K)
    (x : Fin m → K) : Fin m → K :=
  Dᵀ *ᵥ (JA 1 1 *ᵥ α) + Fᵀ *ᵥ x

theorem mulVec_vecMulVec' {n : ℕ} (a : Fin m → K) (b v : Fin n → K) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
    mul_comm, mul_left_comm]

theorem QA_smul (b c : K) (s : K) (z : Fin 2 → K) : QA b c (s • z) = s ^ 2 * QA b c z := by
  simp [QA]; ring

theorem cMat_mul_self (h2 : (2 : K) = 0) (α : Fin 2 → K) (x : Fin m → K) :
    cMat α x * cMat α x = 1 := by
  have hαJ : α ⬝ᵥ (JA 1 1 *ᵥ α) = 0 := by
    simp [JA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (α 0 ^ 2 + α 0 * α 1 + α 1 ^ 2) * h2
  have h2' : ∀ a : K, a + a = 0 := fun a => by linear_combination a * h2
  unfold cMat
  rw [upM, mul_blocks, ← blk3_one]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1
  all_goals first
    | simp
    | skip
  all_goals
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, JA, Matrix.mulVec, dotProduct]
    ring_nf
    simp [h2]

theorem cMat_mem_iso (h2 : (2 : K) = 0) (α : Fin 2 → K) (hq : QA 1 1 α = 1) (x : Fin m → K) :
    ∃ c : GL (Idx m) K, (c : Matrix (Idx m) (Idx m) K) = cMat α x ∧ c ∈ Iso m K 1 1 ∧ c⁻¹ = c := by
  let c : GL (Idx m) K := ⟨cMat α x, cMat α x, cMat_mul_self h2 α x, cMat_mul_self h2 α x⟩
  have hc : (c : Matrix (Idx m) (Idx m) K) = cMat α x := rfl
  refine ⟨c, hc, ?_, ?_⟩
  · rw [iso_blocks, hc]
    intro y z w
    unfold cMat
    simp only [upM, tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3,
      tFA_blk3, tFF_blk3, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    simp only [mulVec_vecMulVec', add_dotProduct, smul_dotProduct, QA_add, mulVec_smul, dotProduct_smul,
      QA_smul, smul_eq_mul]
    rw [dotProduct_comm w (JA 1 1 *ᵥ α)]
    linear_combination (((JA 1 1 *ᵥ α) ⬝ᵥ w) * (x ⬝ᵥ z) + (x ⬝ᵥ z) ^ 2) * h2 + (x ⬝ᵥ z) ^ 2 * hq
  · exact inv_eq_of_mul_eq_one_right (Units.ext (cMat_mul_self h2 α x))

section blocks
variable (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K) (G : Matrix (Fin m) (Fin 2) K)
  (R S : Matrix (Fin m) (Fin m) K) (Bu : Matrix (Fin m) (Fin 2) K) (Cu : Matrix (Fin m) (Fin m) K)
  (Yu : Matrix (Fin 2) (Fin m) K)

theorem H_blocks :
    tEE (umM D F G * levMat R S * upM Bu Cu Yu) = R ∧ tAE (umM D F G * levMat R S * upM Bu Cu Yu) = D * R ∧
    tFE (umM D F G * levMat R S * upM Bu Cu Yu) = F * R ∧ tEA (umM D F G * levMat R S * upM Bu Cu Yu) = R * Bu ∧
    tAA (umM D F G * levMat R S * upM Bu Cu Yu) = 1 + D * R * Bu ∧
    tFA (umM D F G * levMat R S * upM Bu Cu Yu) = F * R * Bu + G := by
  rw [umM, levMat_eq_blk3, upM, mul_blocks, mul_blocks]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add] <;> abel

theorem conj_up_blocks (B : Matrix (Fin m) (Fin 2) K) (C : Matrix (Fin m) (Fin m) K)
    (Y : Matrix (Fin 2) (Fin m) K) (M : Matrix (Idx m) (Idx m) K) :
    tEE (upM B C Y * M * upM B C Y) = tEE M + B * tAE M + C * tFE M ∧
    tAE (upM B C Y * M * upM B C Y) = tAE M + Y * tFE M ∧
    tEA (upM B C Y * M * upM B C Y) =
      (tEE M + B * tAE M + C * tFE M) * B + (tEA M + B * tAA M + C * tFA M) ∧
    tAA (upM B C Y * M * upM B C Y) = (tAE M + Y * tFE M) * B + (tAA M + Y * tFA M) := by
  rw [upM, mul_blocks, mul_blocks]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add]

end blocks

theorem vMV_mul_vMV {ι κ l : Type} [Fintype κ] (a : ι → K) (b c : κ → K) (d : l → K) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc]

theorem vMV_add_right {ι κ : Type} (a : ι → K) (b c : κ → K) :
    Matrix.vecMulVec a (b + c) = Matrix.vecMulVec a b + Matrix.vecMulVec a c := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_add]

theorem vMV_mul_mat {ι κ l : Type} [Fintype κ] [Fintype l] (a : ι → K) (b : κ → K)
    (M : Matrix κ l K) : Matrix.vecMulVec a b * M = Matrix.vecMulVec a (Mᵀ *ᵥ b) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_comm, mul_left_comm]

theorem mat_mul_vMV {ι κ l : Type} [Fintype κ] [Fintype ι] (M : Matrix l κ K) (a : κ → K) (b : ι → K) :
    M * Matrix.vecMulVec a b = Matrix.vecMulVec (M *ᵥ a) b := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- **block algebra** -/
theorem cellB_conj_cMat (h2 : (2 : K) = 0) (α : Fin 2 → K) (hq : QA 1 1 α = 1) (x : Fin m → K)
    (R : Matrix (Fin m) (Fin m) K) (hR : IsUnit R)
    (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K) (Bu : Matrix (Fin m) (Fin 2) K)
    (Cu : Matrix (Fin m) (Fin m) K) (Yu : Matrix (Fin 2) (Fin m) K)
    (h0 : ∀ y : Fin m → K, y ⬝ᵥ (F *ᵥ y) + QA 1 1 (D *ᵥ y) = 0)
    (hDx : D *ᵥ x = 0) :
    CellB (cMat α x * (umM D F (Gm 1 1 D) * levMat R (R⁻¹)ᵀ * upM Bu Cu Yu) * cMat α x) ∧
    tEE (cMat α x * (umM D F (Gm 1 1 D) * levMat R (R⁻¹)ᵀ * upM Bu Cu Yu) * cMat α x) =
      (1 + Matrix.vecMulVec x (tauV D F α x)) * R := by
  classical
  have hFx : x ⬝ᵥ (F *ᵥ x) = 0 := by
    have := h0 x
    rw [hDx, show (0 : Fin 2 → K) = 0 from rfl] at this
    simpa [QA_zero] using this
  set G := Gm 1 1 D with hG
  have hGx : Gᵀ *ᵥ x = 0 := by
    funext j
    have := dot_Gm 1 1 D x (Pi.single j 1)
    rw [hDx] at this
    simpa [Matrix.mulVec_single_one, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct] using this
  set τ := tauV D F α x with hτ
  have hτx : τ ⬝ᵥ x = 0 := by
    rw [hτ, tauV, add_dotProduct]
    rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      ← Matrix.dotProduct_mulVec, hDx, hFx]
    simp
  set w := JA 1 1 *ᵥ α with hw
  set B : Matrix (Fin m) (Fin 2) K := Matrix.vecMulVec x w with hB
  set C : Matrix (Fin m) (Fin m) K := Matrix.vecMulVec x x with hC
  set Y : Matrix (Fin 2) (Fin m) K := Matrix.vecMulVec α x with hY
  set T : Matrix (Fin m) (Fin m) K := 1 + Matrix.vecMulVec x τ with hT
  have hcM : cMat α x = upM B C Y := rfl
  have hBD : B * D = Matrix.vecMulVec x (Dᵀ *ᵥ w) := vMV_mul_mat _ _ _
  have hCF : C * F = Matrix.vecMulVec x (Fᵀ *ᵥ x) := vMV_mul_mat _ _ _
  have hT0 : 1 + B * D + C * F = T := by
    rw [hBD, hCF, hT, add_assoc, ← vMV_add_right]
    rfl
  have hCG : C * G = 0 := by
    rw [hC, vMV_mul_mat, hGx]; ext i j; simp [Matrix.vecMulVec_apply]
  have hYG : Y * G = 0 := by
    rw [hY, vMV_mul_mat, hGx]; ext i j; simp [Matrix.vecMulVec_apply]
  have hVV : Matrix.vecMulVec x τ * Matrix.vecMulVec x τ = 0 := by
    rw [vMV_mul_vMV, hτx, zero_smul]
  have hTT : T * T = 1 := by
    have h22 : Matrix.vecMulVec x τ + Matrix.vecMulVec x τ = 0 := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.zero_apply]
      linear_combination (x i * τ j) * h2
    have e : (1 + Matrix.vecMulVec x τ) * (1 + Matrix.vecMulVec x τ) =
        1 + (Matrix.vecMulVec x τ + Matrix.vecMulVec x τ) +
          Matrix.vecMulVec x τ * Matrix.vecMulVec x τ := by noncomm_ring
    rw [hT, e, h22, hVV]; simp
  have hTB : T * B = B := by
    rw [hT, Matrix.add_mul, Matrix.one_mul, hB, vMV_mul_vMV, hτx, zero_smul, add_zero]
  have hDYB : (D + Y * F) * B = 0 := by
    have e1 : D * B = 0 := by rw [hB, mat_mul_vMV, hDx]; ext i j; simp [Matrix.vecMulVec_apply]
    have e2 : Y * F * B = 0 := by
      rw [hB, Matrix.mul_assoc, mat_mul_vMV, hY, vMV_mul_vMV, hFx, zero_smul]
    rw [Matrix.add_mul, e1, e2, add_zero]
  obtain ⟨hEE, hAE, hFE, hEA, hAA, hFA⟩ := H_blocks D F G R (R⁻¹)ᵀ Bu Cu Yu
  obtain ⟨c1, c2, c3, c4⟩ := conj_up_blocks B C Y (umM D F G * levMat R (R⁻¹)ᵀ * upM Bu Cu Yu)
  rw [hcM]
  have e1 : tEE (upM B C Y * (umM D F G * levMat R (R⁻¹)ᵀ * upM Bu Cu Yu) * upM B C Y) = T * R := by
    rw [c1, hEE, hAE, hFE, ← hT0]; simp [Matrix.add_mul, Matrix.mul_assoc]
  have e2 : tAE (upM B C Y * (umM D F G * levMat R (R⁻¹)ᵀ * upM Bu Cu Yu) * upM B C Y) =
      (D + Y * F) * R := by
    rw [c2, hAE, hFE]; simp [Matrix.add_mul, Matrix.mul_assoc]
  have e3 : tEA (upM B C Y * (umM D F G * levMat R (R⁻¹)ᵀ * upM Bu Cu Yu) * upM B C Y) =
      T * R * (B + Bu) + (B + C * G) := by
    rw [c3, hEE, hAE, hFE, hEA, hAA, hFA, ← hT0]
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have e4 : tAA (upM B C Y * (umM D F G * levMat R (R⁻¹)ᵀ * upM Bu Cu Yu) * upM B C Y) =
      (D + Y * F) * R * (B + Bu) + 1 := by
    rw [c4, hAE, hFE, hAA, hFA]
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hYG]
    abel
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).1 hR)
  have hRR' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).1 hR)
  have h1 : T * R * (R⁻¹ * T) = 1 := by
    calc T * R * (R⁻¹ * T) = T * (R * R⁻¹) * T := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRR, Matrix.mul_one, hTT]
  have h2' : R⁻¹ * T * (T * R) = 1 := by
    calc R⁻¹ * T * (T * R) = R⁻¹ * (T * T) * R := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTT, Matrix.mul_one, hRR']
  have hinv : (T * R)⁻¹ = R⁻¹ * T := Matrix.inv_eq_right_inv h1
  refine ⟨⟨?_, ?_⟩, e1⟩
  · rw [e1]
    exact (Units.mk (T * R) (R⁻¹ * T) h1 h2').isUnit
  · rw [e1, e2, e3, e4, hinv, hCG, add_zero]
    have k1 : (D + Y * F) * R * (R⁻¹ * T) * (T * R * (B + Bu) + B) =
        (D + Y * F) * R * (B + Bu) := by
      have : (D + Y * F) * R * (R⁻¹ * T) * (T * R * (B + Bu) + B) =
          (D + Y * F) * (R * R⁻¹) * (T * (T * R * (B + Bu))) + (D + Y * F) * (R * R⁻¹) * (T * B) := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
      rw [this, hRR, hTB, Matrix.mul_one]
      have : T * (T * R * (B + Bu)) = R * (B + Bu) := by
        calc T * (T * R * (B + Bu)) = (T * T) * R * (B + Bu) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hTT, Matrix.one_mul]
      rw [this, Matrix.mul_assoc, hDYB, add_zero]
    rw [k1]
    abel
end CFSG.LeanEval.Ore.OmegaMinus
