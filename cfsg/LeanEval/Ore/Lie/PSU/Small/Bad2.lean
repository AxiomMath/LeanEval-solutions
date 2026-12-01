module

public import LeanEval.Ore.Lie.PSU.Small.Bad1

/-!
# Bad Levi elements: transvections and `l = 1`

Single-eigenvalue witnesses `a = λ (1 + x w vᵀ)`, `Q = 1 + (s - 1) w yᵀ`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem vmv_mul (a b c d : Fin m → K) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc]

theorem det_one_add_vmv (c : K) (u v : Fin m → K) :
    (1 + c • Matrix.vecMulVec u v : Matrix (Fin m) (Fin m) K).det = 1 + c * (v ⬝ᵥ u) := by
  have : c • Matrix.vecMulVec u v = Matrix.replicateCol Unit (c • u) * Matrix.replicateRow Unit v := by
    rw [← Matrix.vecMulVec_eq]; ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct_smul, mul_comm]

/-- a `GL` element from an explicit inverse -/
@[expose] def glOf (A Ai : Matrix (Fin m) (Fin m) K) (h1 : A * Ai = 1) (h2 : Ai * A = 1) :
    GL (Fin m) K := ⟨A, Ai, h1, h2⟩

theorem unip_mul (N : Matrix (Fin m) (Fin m) K) (hN : N * N = 0) (c d : K) :
    (1 + c • N) * (1 + d • N) = 1 + (c + d) • N := by
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    hN, smul_zero, add_zero, add_smul]
  abel

theorem proj_mul (M : Matrix (Fin m) (Fin m) K) (hM : M * M = M) (c d : K) :
    (1 + c • M) * (1 + d • M) = 1 + (c + d + c * d) • M := by
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    hM, smul_smul, add_smul]
  rw [mul_comm d c]; abel

theorem nilp_smul_sq (N : Matrix (Fin m) (Fin m) K) (hN : N * N = 0) (c : K) :
    IsNilpotent (c • N) := ⟨2, by rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, hN]; simp⟩

theorem leviFactor_transvection (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) (w v y : Fin m → K)
    (hvw : v ⬝ᵥ w = 0) (hyw : y ⬝ᵥ w = 1)
    (hl : (l : Matrix (Fin m) (Fin m) K) = 1 + Matrix.vecMulVec w v)
    (lam x : K) (hlam0 : lam ≠ 0) (hlamσ : σ lam = lam) (hlam2 : lam * σ lam ≠ 1)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxσ : σ x = x) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) := by
  set N := Matrix.vecMulVec w v with hNdef
  set M := Matrix.vecMulVec w y with hMdef
  have hNN : N * N = 0 := by rw [hNdef, vmv_mul, hvw]; simp
  have hMM : M * M = M := by rw [hMdef, vmv_mul, hyw]; simp
  have hMN : M * N = N := by rw [hMdef, hNdef, vmv_mul, hyw]; simp
  have hNM : N * M = 0 := by rw [hMdef, hNdef, vmv_mul, hvw]; simp
  set s : K := (x - 1) / x with hsdef
  have hs0 : s ≠ 0 := div_ne_zero (sub_ne_zero.2 hx1) hx0
  have hxs : x * s = x - 1 := by rw [hsdef]; field_simp
  have hσs : σ s = s := by rw [hsdef, map_div₀, map_sub, map_one, hxσ]
  have hli : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam0
  have hl' : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0
  -- a
  have a1 : (lam • (1 + x • N)) * (lam⁻¹ • (1 + (-x) • N)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hl', unip_mul N hNN]; simp
  have a2 : (lam⁻¹ • (1 + (-x) • N)) * (lam • (1 + x • N)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hli, unip_mul N hNN]; simp
  let a : GL (Fin m) K := glOf _ _ a1 a2
  have ha_c : (a : Matrix (Fin m) (Fin m) K) = lam • (1 + x • N) := rfl
  have hai_c : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = lam⁻¹ • (1 + (-x) • N) := rfl
  -- Q
  have q1 : (1 + (s - 1) • M) * (1 + (s⁻¹ - 1) • M) = 1 := by
    rw [proj_mul M hMM]
    have : s - 1 + (s⁻¹ - 1) + (s - 1) * (s⁻¹ - 1) = 0 := by field_simp; ring
    rw [this]; simp
  have q2 : (1 + (s⁻¹ - 1) • M) * (1 + (s - 1) • M) = 1 := by
    rw [proj_mul M hMM]
    have : s⁻¹ - 1 + (s - 1) + (s⁻¹ - 1) * (s - 1) = 0 := by field_simp; ring
    rw [this]; simp
  let Q : GL (Fin m) K := glOf _ _ q1 q2
  have hQ_c : (Q : Matrix (Fin m) (Fin m) K) = 1 + (s - 1) • M := rfl
  have hQi_c : ((Q⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 + (s⁻¹ - 1) • M := rfl
  have hQN : (1 + (s - 1) • M) * N = s • N := by
    rw [add_mul, Matrix.one_mul, Matrix.smul_mul, hMN, sub_smul, one_smul]; abel
  have hNQ : N * (1 + (s⁻¹ - 1) • M) = N := by
    rw [mul_add, Matrix.mul_one, Matrix.mul_smul, hNM]; simp
  have hAl : (lam⁻¹ • (1 + (-x) • N)) * (1 + N) = lam⁻¹ • (1 + (1 - x) • N) := by
    rw [Matrix.smul_mul, show (1 + N) = 1 + (1 : K) • N by simp, unip_mul N hNN]
    congr 2; ring_nf
  have hconj : Q * a⁻¹ * Q⁻¹ = a⁻¹ * l := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hQ_c, hai_c, hQi_c, hl]
    have : (1 + (s - 1) • M) * (lam⁻¹ • (1 + (-x) • N)) * (1 + (s⁻¹ - 1) • M) =
        lam⁻¹ • (1 + (-x * s) • N) := by
      have e : (1 + (s - 1) • M) * (1 + (-x) • N) * (1 + (s⁻¹ - 1) • M) = 1 + (-x * s) • N := by
        have e1 : (1 + (s - 1) • M) * (1 + (-x) • N) =
            (1 + (s - 1) • M) + ((-x) * s) • N := by
          rw [mul_add, Matrix.mul_one, Matrix.mul_smul, hQN, smul_smul]
        rw [e1, add_mul, q1, Matrix.smul_mul, hNQ]
      rw [Matrix.mul_smul, Matrix.smul_mul, e]
    rw [this, hAl]
    congr 2
    rw [neg_mul, hxs]; ring_nf
  -- nilpotency data
  have hb_c : (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      lam • (1 + (x - 1) • N) := by
    rw [Matrix.coe_units_inv]
    apply Matrix.inv_eq_right_inv
    rw [Units.val_mul, hai_c, hl, hAl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hli,
      unip_mul N hNN]
    have : (1 - x) + (x - 1) = (0 : K) := by ring
    rw [this]; simp
  refine leviFactor_of_nilp hσ a l Q lam lam ?_ ?_ hlam2 hlam2 ?_ ?_ hconj
  · rw [ha_c]
    have : lam • (1 + x • N) - lam • (1 : Matrix (Fin m) (Fin m) K) = (lam * x) • N := by
      rw [smul_add, smul_smul]; abel_nf
    rw [this]; exact nilp_smul_sq N hNN _
  · rw [hb_c]
    have : lam • (1 + (x - 1) • N) - lam • (1 : Matrix (Fin m) (Fin m) K) = (lam * (x - 1)) • N := by
      rw [smul_add, smul_smul]; abel_nf
    rw [this]; exact nilp_smul_sq N hNN _
  · rw [ha_c, Matrix.det_smul, det_one_add_vmv, hvw]
    simp [hlamσ, hxσ]
  · rw [hQ_c, hMdef, det_one_add_vmv, hyw]
    simp [hσs]

end CFSG.LeanEval.Ore.SUn.Cell
