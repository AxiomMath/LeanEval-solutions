module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Conj
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Disp
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.R1Alg
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.R1Pm
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.R1Step
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Dual
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegOdd

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- (iii) `C = l c cᵀ` with `c ∥ v`: first `low(s z zᵀ)` (making `rank C₁ = 2`), then the rank-≥2 dispatch. -/
theorem neg3_Rk1b (hn : n = 3) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (hCs : Cᵀ = C) (hBs : Bᵀ = B) (hdet : (A : Matrix (Fin n) (Fin n) K).det = 1) (hC : C ≠ 0)
    (hq : Nat.card K = 3) (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (u v : Fin n → K) (huv : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1)
    (c : Fin n → K) (l : K) (hl : l ≠ 0) (hc : c ≠ 0) (hCc : C = l • vecMulVec c c)
    (hcv : ∃ α : K, c = α • v) : SiegelCell n K g := by
  obtain ⟨h3z, h2ne⟩ := three_zero_two_ne hq
  have hAu : (A : Matrix (Fin n) (Fin n) K) = vecMulVec u v - 1 := by rw [huv]; abel
  have hvu : v ⬝ᵥ u = -1 := det_A_vv hn u v h3z (by rw [← hAu]; exact hdet)
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hA (-1)
    rw [hAu]; ext i j
    by_cases h : i = j <;> simp [vecMulVec_apply, Matrix.one_apply, h]
  obtain ⟨α, hα⟩ := hcv
  have hα0 : α ≠ 0 := by rintro rfl; exact hc (by simpa using hα)
  set μ : K := l * α * α with hμdef
  have hμ0 : μ ≠ 0 := mul_ne_zero (mul_ne_zero hl hα0) hα0
  have hμμ : μ * μ = 1 := K3_sq hq μ hμ0
  have hCm : C = μ • vecMulVec v v := by
    rw [hCc, hα, vmv_smul_left, vmv_smul_right, smul_smul, smul_smul]
  -- the form `Q = u uᵀ + μ B`
  set Q : Matrix (Fin n) (Fin n) K := vecMulVec u u + μ • B with hQdef
  have hQs : Qᵀ = Q := by
    rw [hQdef, Matrix.transpose_add, Matrix.transpose_smul, hBs]
    congr 1; ext i j; simp [vecMulVec_apply, mul_comm]
  have hQ0 : Q ≠ 0 := by
    intro hQ0
    have hB : μ • B = -vecMulVec u u := by
      have : vecMulVec u u + μ • B = 0 := hQ0
      exact eq_neg_of_add_eq_zero_right this
    obtain ⟨X, Y, hXY⟩ := plus_one_rank1 A u v μ B hAu hvu h3z hμμ hB
    rw [← hCm, ← hform] at hXY
    apply (h3 hq hn).2
    refine ⟨_, _, conj_vecMulVec ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K).val
      (((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹).val g.val 1 X Y
      (Units.inv_mul _) (by simp [← Matrix.mul_assoc, Units.inv_mul]) ?_⟩
    simpa [mul_assoc] using hXY
  obtain ⟨z, hzQ, hz⟩ := exists_aniso_w h2ne (by omega) Q hQs hQ0 v hv0
  set a : K := z ⬝ᵥ u with ha
  set β : K := z ⬝ᵥ (B *ᵥ z) with hβ
  have hΔ0 : a * a + μ * β ≠ 0 := by
    intro h0
    apply hzQ
    have : z ⬝ᵥ (Q *ᵥ z) = a * a + μ * β := by
      rw [hQdef, Matrix.add_mulVec, vmv_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u z]
    rw [this, h0]
  have hvz : ∀ α' β' : K, α' • v + β' • z = 0 → α' = 0 ∧ β' = 0 := by
    intro α' β' h0
    have hb : β' = 0 := by
      by_contra hb
      apply hz (-(α' / β'))
      have : β' • z = -(α' • v) := eq_neg_of_add_eq_zero_right h0
      calc z = β'⁻¹ • (β' • z) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = _ := by rw [this, smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp
    refine ⟨?_, hb⟩
    rw [hb, zero_smul, add_zero] at h0
    exact (smul_eq_zero.1 h0).resolve_right hv0
  -- the sign `s` and `d = 1 - s β`
  obtain ⟨s, hs, hd0, hdd⟩ : ∃ s : K, s * s = 1 ∧ 1 - s * β ≠ 0 ∧ (1 - s * β) * (1 - s * β) = 1 := by
    rcases K3_cases hq β with h | h | h
    · exact ⟨1, by ring, by rw [h]; simp, by rw [h]; ring⟩
    · refine ⟨-1, by ring, ?_, ?_⟩
      · rw [h]; intro h'; apply h2ne; linear_combination h'
      · rw [h]; linear_combination h3z
    · refine ⟨1, by ring, ?_, ?_⟩
      · rw [h]; intro h'; apply h2ne; linear_combination h'
      · rw [h]; linear_combination h3z
  set d : K := 1 - s * β with hd
  set C0 : Matrix (Fin n) (Fin n) K := s • vecMulVec z z with hC0def
  have hC0 : C0ᵀ = C0 := by
    rw [hC0def, Matrix.transpose_smul]; congr 1; ext i j; simp [vecMulVec_apply, mul_comm]
  set Am : Matrix (Fin n) (Fin n) K := (A : Matrix (Fin n) (Fin n) K) with hAm
  have hDm : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = Amᵀ := by
    rw [lev_inv_val A u v hAu hvu h3z]
  set E : Matrix (Fin n) (Fin n) K := Am * (1 - B * C0) with hEdef
  have hdetT : (1 - B * C0).det = d := by
    have : 1 - B * C0 = 1 + vecMulVec (-(s • (B *ᵥ z))) z := by
      rw [hC0def, Matrix.mul_smul, Matrix.mul_vecMulVec]
      ext i j; simp [vecMulVec_apply]; ring
    rw [this, vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct_neg, dotProduct_smul, hd, hβ]
    ring
  have hdetE : E.det = d := by rw [hEdef, Matrix.det_mul, hdet, hdetT, one_mul]
  set s' : StatedSp n K := spGL (uL C0) (isSp_uL hC0) * k0 with hs'
  have hM1 := conj_low_mat g k0 C B A hform C0 hC0
  set g1 : GL (Fin n ⊕ Fin n) K :=
    (s' : GL (Fin n ⊕ Fin n) K) * g * (s' : GL (Fin n ⊕ Fin n) K)⁻¹ with hg1
  have hg1sp : g1 ∈ StatedSp n K := mul_mem (mul_mem s'.2 hg) (inv_mem s'.2)
  have hsp : IsSp (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
    have := isSp_of_mem (s' * ⟨g, hg⟩ * s'⁻¹)
    simpa [hg1] using this
  have hblk : (g1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).toBlocks₁₁ = E := by
    rw [hM1, block_low_move]
  have hdetA1 : (d • E).det = 1 := by
    rw [Matrix.det_smul, hdetE, Fintype.card_fin]
    have : d ^ n = d ^ 3 := by rw [hn]
    rw [this]; linear_combination (d * d + 1) * hdd
  set A1 : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (d • E) (by rw [hdetA1]; exact one_ne_zero)
    with hA1
  have hA1v : (A1 : Matrix (Fin n) (Fin n) K) = d • E := rfl
  obtain ⟨C1, B1, hC1s, hB1s, hM1d⟩ := siegel_core hsp d hdd A1 (by rw [hA1v]; exact hdetA1)
    (by rw [hblk, hA1v, smul_smul, hdd, one_smul])
  have hLL : (C + C0) * E - Amᵀ * C0 = C1 * E := by
    have h1 := congrArg Matrix.toBlocks₂₁ hM1d
    rw [hM1, block21_low_move, hDm] at h1
    rw [blk21_smul, blk21_cell, hA1v, Matrix.mul_smul C1 d E, smul_smul, hdd, one_smul] at h1
    exact h1
  have hLx : ∀ x : Fin n → K, ((C + C0) * E - Amᵀ * C0) *ᵥ x =
      (rhoV v z (B *ᵥ z) u μ s ⬝ᵥ x) • v + (tauV v z (B *ᵥ z) u s ⬝ᵥ x) • z := by
    intro x
    rw [hCm]
    exact L_apply Am Amᵀ B u v z μ s hAu rfl hvu h3z hs x
  have hrho : rhoV v z (B *ᵥ z) u μ s =
      μ • v + (-(μ * s * (v ⬝ᵥ (B *ᵥ z)) + s * a)) • z := by
    unfold rhoV; rw [sub_eq_add_neg, neg_smul]
  have htau : tauV v z (B *ᵥ z) u s =
      (s * a) • v + (-(-β + a * (v ⬝ᵥ (B *ᵥ z)))) • z := by
    unfold tauV; rw [sub_eq_add_neg, neg_smul]
  have hΔ : μ * (-(-β + a * (v ⬝ᵥ (B *ᵥ z)))) - (-(μ * s * (v ⬝ᵥ (B *ᵥ z)) + s * a)) * (s * a) ≠ 0 := by
    have : μ * (-(-β + a * (v ⬝ᵥ (B *ᵥ z)))) - (-(μ * s * (v ⬝ᵥ (B *ᵥ z)) + s * a)) * (s * a) =
        a * a + μ * β := by
      linear_combination (μ * a * (v ⬝ᵥ (B *ᵥ z)) + a * a) * hs
    rw [this]; exact hΔ0
  have hrk1 : ∀ (c' : Fin n → K) (l' : K), C1 ≠ l' • vecMulVec c' c' := by
    intro c' l' hC1
    refine not_rank_one v z hvz μ (-(μ * s * (v ⬝ᵥ (B *ᵥ z)) + s * a)) (s * a)
      (-(-β + a * (v ⬝ᵥ (B *ᵥ z)))) hΔ c' (c' ᵥ* E) l' ?_
    intro x
    have h1 := hLx x
    rw [hLL, hC1, hrho, htau] at h1
    rw [Matrix.smul_mul, vecMulVec_mul, Matrix.smul_mulVec, vmv_mulVec, smul_smul] at h1
    exact h1.symm
  have hC1_ne : C1 ≠ 0 := fun h => hrk1 0 0 (by rw [h]; ext i j; simp [vecMulVec_apply])
  have hdetA1' : (A1 : Matrix (Fin n) (Fin n) K).det = 1 := by rw [hA1v]; exact hdetA1
  have hd1 : d = 1 ∨ d = -1 := by
    have : (d - 1) * (d + 1) = 0 := by linear_combination hdd
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hgZ1 := hgZ_conj g (s' : GL (Fin n ⊕ Fin n) K) hgZ
  have h31 := h3_conj g (s' : GL (Fin n ⊕ Fin n) K) h3
  refine cell_of_conj g s' ?_
  rcases hd1 with hd1 | hd1
  · refine cell_of_rank2 hn hq g1 hg1sp hgZ1 h31 C1 B1 A1 ⟨hC1s, hB1s, hdetA1', 1, ?_⟩ hC1_ne hrk1
    simp only [Subgroup.coe_one, one_mul, inv_one, mul_one]
    rw [hM1d, hd1, one_smul]
  · refine siegelCell_of_neg g1 ?_
    refine cell_of_rank2 hn hq (-g1) (neg_mem_stated hg1sp) (neg_hgZ hgZ1) (neg_h3 h31) C1 B1 A1
      ⟨hC1s, hB1s, hdetA1', 1, ?_⟩ hC1_ne hrk1
    simp only [Subgroup.coe_one, one_mul, inv_one, mul_one, Units.val_neg]
    rw [hM1d, hd1]
    simp

end CFSG.LeanEval.Ore
