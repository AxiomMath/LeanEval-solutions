module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeMain

/-!
# Escape, case `um = 1`, `up ≠ 1`: symmetry `H ↦ w H⁻¹ w` (`w` swaps `E` and `F`)

For `H ∈ Iso`, `w H⁻¹ w = Ĵ Hᵀ Ĵ` with `Ĵ = diag(1,1,JA)`; this maps cell elements to cell elements,
`E`-block `R ↦ Rᵀ`, and `um ↔ up`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

/-- matrix of the swap `E ↔ F` -/
@[expose] def wMat (m : ℕ) (K : Type) [Field K] : Matrix (Idx m) (Idx m) K :=
  blk3 0 0 1 0 1 0 1 0 0

theorem wMat_mul_self : wMat m K * wMat m K = 1 := by
  rw [wMat, mul_blocks, ← blk3_one]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp

/-- the swap `E ↔ F` -/
@[expose] noncomputable def wSwap (m : ℕ) (K : Type) [Field K] : GL (Idx m) K :=
  ⟨wMat m K, wMat m K, wMat_mul_self, wMat_mul_self⟩

theorem wSwap_coe : ((wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = wMat m K := rfl

theorem wSwap_inv : (wSwap m K)⁻¹ = wSwap m K :=
  inv_eq_of_mul_eq_one_right (Units.ext wMat_mul_self)

theorem vec_add (x y x' y' : Fin m → K) (z z' : Fin 2 → K) :
    vec x y z + vec x' y' z' = vec (x + x') (y + y') (z + z') := by
  funext a; rcases a with i | i | i <;> rfl

theorem vec_dot (x y x' y' : Fin m → K) (z z' : Fin 2 → K) :
    vec x y z ⬝ᵥ vec x' y' z' = x ⬝ᵥ x' + y ⬝ᵥ y' + z ⬝ᵥ z' := by
  simp only [dotProduct, vec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

theorem vec_eta (v : Idx m → K) :
    v = vec (fun i => v (.inl i)) (fun i => v (.inr (.inl i))) (fun i => v (.inr (.inr i))) := by
  funext a; rcases a with i | i | i <;> rfl

theorem wSwap_mem_iso (b c : K) : wSwap m K ∈ Iso m K b c := by
  rw [mem_Iso_iff]
  intro v
  rw [vec_eta v, wSwap_coe, wMat, blk3_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, add_zero]
  rw [Q_vec, Q_vec, dotProduct_comm]

theorem JA_sq (h2 : (2 : K) = 0) : JA 1 1 * JA 1 1 = (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JA, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination (2 : K) * h2 | linear_combination (-2 : K) * h2 |
      linear_combination (3 : K) * h2 | linear_combination (-3 : K) * h2 |
      linear_combination (1 : K) * h2 | linear_combination (-1 : K) * h2

/-- the Gram matrix of the polar form -/
@[expose] def Jh (m : ℕ) (K : Type) [Field K] : Matrix (Idx m) (Idx m) K :=
  blk3 0 0 1 0 (JA 1 1) 0 1 0 0

/-- `Ĵ = diag(1_E, JA, 1_F)` -/
@[expose] def Jhat (m : ℕ) (K : Type) [Field K] : Matrix (Idx m) (Idx m) K :=
  blk3 1 0 0 0 (JA 1 1) 0 0 0 1

theorem Jh_mul_self (h2 : (2 : K) = 0) : Jh m K * Jh m K = 1 := by
  rw [Jh, mul_blocks, ← blk3_one]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp [JA_sq h2]

theorem Jhat_mul_self (h2 : (2 : K) = 0) : Jhat m K * Jhat m K = 1 := by
  rw [Jhat, mul_blocks, ← blk3_one]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp [JA_sq h2]

theorem wMat_mul_Jh : wMat m K * Jh m K = Jhat m K := by
  rw [wMat, Jh, Jhat, mul_blocks]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp

theorem Jh_mul_wMat : Jh m K * wMat m K = Jhat m K := by
  rw [wMat, Jh, Jhat, mul_blocks]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp

theorem Jh_mulVec (y x : Fin m → K) (z : Fin 2 → K) :
    (Jh m K) *ᵥ vec x y z = vec y x (JA 1 1 *ᵥ z) := by
  rw [Jh, blk3_mulVec]
  simp

theorem Q_add_polar (u v : Idx m → K) :
    Q m K 1 1 (u + v) = Q m K 1 1 u + Q m K 1 1 v + u ⬝ᵥ (Jh m K *ᵥ v) := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, u = vec x y z := ⟨_, _, _, vec_eta u⟩
  obtain ⟨x', y', z', rfl⟩ : ∃ x y z, v = vec x y z := ⟨_, _, _, vec_eta v⟩
  rw [vec_add, Jh_mulVec]
  simp only [Q_vec, vec_dot, QA_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_comm y x']
  ring


theorem iso_transpose (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1) :
    (H : Matrix (Idx m) (Idx m) K)ᵀ * Jh m K * (H : Matrix (Idx m) (Idx m) K) = Jh m K := by
  have hQ := (mem_Iso_iff 1 1 H).1 hI
  have hpol : ∀ u v : Idx m → K, ((H : Matrix (Idx m) (Idx m) K) *ᵥ u) ⬝ᵥ
      (Jh m K *ᵥ ((H : Matrix (Idx m) (Idx m) K) *ᵥ v)) = u ⬝ᵥ (Jh m K *ᵥ v) := by
    intro u v
    have h1 := Q_add_polar (m := m) (K := K) (H *ᵥ u) (H *ᵥ v)
    have h2 := Q_add_polar (m := m) (K := K) u v
    rw [← Matrix.mulVec_add] at h1
    simp only [hQ] at h1
    linear_combination h2 - h1
  rw [← sub_eq_zero]
  apply eq_of_dot_fm
  intro x z
  have := hpol x z
  have e : x ⬝ᵥ ((Matrix.transpose (H : Matrix (Idx m) (Idx m) K) * Jh m K * (H : Matrix (Idx m) (Idx m) K) - Jh m K) *ᵥ z) =
      ((H : Matrix (Idx m) (Idx m) K) *ᵥ x) ⬝ᵥ (Jh m K *ᵥ ((H : Matrix (Idx m) (Idx m) K) *ᵥ z)) -
        x ⬝ᵥ (Jh m K *ᵥ z) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [e, this, sub_self]

theorem iso_inv_coe (h2 : (2 : K) = 0) (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1) :
    ((H⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) =
      Jh m K * (H : Matrix (Idx m) (Idx m) K)ᵀ * Jh m K := by
  have h1 : (Jh m K * (H : Matrix (Idx m) (Idx m) K)ᵀ * Jh m K) * (H : Matrix (Idx m) (Idx m) K) = 1 := by
    calc (Jh m K * (H : Matrix (Idx m) (Idx m) K)ᵀ * Jh m K) * (H : Matrix (Idx m) (Idx m) K)
        = Jh m K * ((H : Matrix (Idx m) (Idx m) K)ᵀ * Jh m K * (H : Matrix (Idx m) (Idx m) K)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [iso_transpose H hI, Jh_mul_self h2]
  calc ((H⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K)
      = 1 * ((H⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) := by rw [Matrix.one_mul]
    _ = ((Jh m K * (H : Matrix (Idx m) (Idx m) K)ᵀ * Jh m K) * (H : Matrix (Idx m) (Idx m) K)) *
          ((H⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) := by rw [h1]
    _ = (Jh m K * (H : Matrix (Idx m) (Idx m) K)ᵀ * Jh m K) *
          ((H : Matrix (Idx m) (Idx m) K) * ((H⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K)) := by
        rw [Matrix.mul_assoc]
    _ = _ := by rw [Units.mul_inv, Matrix.mul_one]

theorem swap_conj_coe (h2 : (2 : K) = 0) (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1) :
    ((wSwap m K * H⁻¹ * wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) =
      Jhat m K * (H : Matrix (Idx m) (Idx m) K)ᵀ * Jhat m K := by
  rw [Units.val_mul, Units.val_mul, iso_inv_coe h2 H hI, wSwap_coe]
  calc wMat m K * (Jh m K * (H : Matrix (Idx m) (Idx m) K)ᵀ * Jh m K) * wMat m K
      = (wMat m K * Jh m K) * (H : Matrix (Idx m) (Idx m) K)ᵀ * (Jh m K * wMat m K) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [wMat_mul_Jh, Jh_mul_wMat]

section symblocks
variable (M : Matrix (Idx m) (Idx m) K)

theorem tEE_T : tEE Mᵀ = (tEE M)ᵀ := by ext; rfl
theorem tEA_T : tEA Mᵀ = (tAE M)ᵀ := by ext; rfl
theorem tEF_T : tEF Mᵀ = (tFE M)ᵀ := by ext; rfl
theorem tAE_T : tAE Mᵀ = (tEA M)ᵀ := by ext; rfl
theorem tAA_T : tAA Mᵀ = (tAA M)ᵀ := by ext; rfl
theorem tAF_T : tAF Mᵀ = (tFA M)ᵀ := by ext; rfl
theorem tFE_T : tFE Mᵀ = (tEF M)ᵀ := by ext; rfl
theorem tFA_T : tFA Mᵀ = (tAF M)ᵀ := by ext; rfl
theorem tFF_T : tFF Mᵀ = (tFF M)ᵀ := by ext; rfl

theorem sym_blocks :
    tEE (Jhat m K * Mᵀ * Jhat m K) = (tEE M)ᵀ ∧
    tAE (Jhat m K * Mᵀ * Jhat m K) = JA (1 : K) 1 * (tEA M)ᵀ ∧
    tFE (Jhat m K * Mᵀ * Jhat m K) = (tEF M)ᵀ ∧
    tEA (Jhat m K * Mᵀ * Jhat m K) = (tAE M)ᵀ * JA (1 : K) 1 ∧
    tAA (Jhat m K * Mᵀ * Jhat m K) = JA (1 : K) 1 * (tAA M)ᵀ * JA (1 : K) 1 := by
  rw [Jhat, mul_blocks, mul_blocks]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3,
    tEE_T, tEA_T, tEF_T, tAE_T, tAA_T, tAF_T, tFE_T, tFA_T, tFF_T]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_assoc]

end symblocks

theorem two_eq_zero_of_card (hK2 : Nat.card K = 2) : (2 : K) = 0 := by
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  haveI := Fintype.ofFinite K
  have h := FiniteField.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, hK2] at h
  exact_mod_cast h

theorem JA_mul_eq_zero (h2 : (2 : K) = 0) {n : ℕ} (X : Matrix (Fin 2) (Fin n) K) :
    JA (1 : K) 1 * X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have : X = JA (1 : K) 1 * (JA (1 : K) 1 * X) := by rw [← Matrix.mul_assoc, JA_sq h2, Matrix.one_mul]
    rw [this, h, Matrix.mul_zero]
  · intro h; rw [h, Matrix.mul_zero]

/-- the symmetry as a transposition: blocks -/
theorem tau_cell (hK2 : Nat.card K = 2) (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1)
    (hC : CellB (H : Matrix (Idx m) (Idx m) K)) :
    CellB ((wSwap m K * H⁻¹ * wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) ∧
    tEE ((wSwap m K * H⁻¹ * wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) =
      (tEE (H : Matrix (Idx m) (Idx m) K))ᵀ ∧
    (tAE ((wSwap m K * H⁻¹ * wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 0 ∧
      tFE ((wSwap m K * H⁻¹ * wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 0 ↔
      tEA (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tEF (H : Matrix (Idx m) (Idx m) K) = 0) := by
  have h2 := two_eq_zero_of_card hK2
  rw [swap_conj_coe h2 H hI]
  obtain ⟨b1, b2, b3, b4, b5⟩ := sym_blocks (H : Matrix (Idx m) (Idx m) K)
  refine ⟨⟨?_, ?_⟩, b1, ?_⟩
  · rw [b1]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 hC.1)
  · rw [b5, b2, b1, b4, ← Matrix.transpose_nonsing_inv]
    have hp := hC.2
    rw [hp]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, JA_sq h2]
  · rw [b2, b3, JA_mul_eq_zero h2, Matrix.transpose_eq_zero, Matrix.transpose_eq_zero]

theorem escape_sym (hK2 : Nat.card K = 2) (hm : 5 ≤ m) (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1)
    (hC : CellB (H : Matrix (Idx m) (Idx m) K))
    (hr : (tEE (H : Matrix (Idx m) (Idx m) K) - 1).rank = 1)
    (hup : ¬ (tEA (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tEF (H : Matrix (Idx m) (Idx m) K) = 0)) :
    ∃ c : GL (Idx m) K, c ∈ Iso m K 1 1 ∧ CellB ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) ∧
      (tEE ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) - 1).rank ≠ 1 := by
  obtain ⟨hC', hE', hiff⟩ := tau_cell hK2 H hI hC
  have hw : wSwap m K ∈ Iso m K 1 1 := wSwap_mem_iso 1 1
  have hI' : wSwap m K * H⁻¹ * wSwap m K ∈ Iso m K 1 1 :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hw (Subgroup.inv_mem _ hI)) hw
  have hrT : ∀ E : Matrix (Fin m) (Fin m) K, (Eᵀ - 1).rank = (E - 1).rank := by
    intro E
    have : Eᵀ - 1 = (E - 1)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [this, Matrix.rank_transpose]
  have hr' : (tEE ((wSwap m K * H⁻¹ * wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) - 1).rank = 1 := by
    rw [hE', hrT]; exact hr
  have hum : ¬ (tAE ((wSwap m K * H⁻¹ * wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 0 ∧
      tFE ((wSwap m K * H⁻¹ * wSwap m K : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 0) :=
    fun h => hup (hiff.1 h)
  obtain ⟨c, hc, hCc, hrc⟩ := escape_main hK2 hm _ hI' hC' hr' hum
  have hI'' : c⁻¹ * (wSwap m K * H⁻¹ * wSwap m K) * c ∈ Iso m K 1 1 :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) hI') hc
  obtain ⟨hC3, hE3, -⟩ := tau_cell hK2 _ hI'' hCc
  have key : (wSwap m K * c * wSwap m K)⁻¹ * H * (wSwap m K * c * wSwap m K) =
      wSwap m K * (c⁻¹ * (wSwap m K * H⁻¹ * wSwap m K) * c)⁻¹ * wSwap m K := by
    simp only [_root_.mul_inv_rev, inv_inv, wSwap_inv, mul_assoc]
  refine ⟨wSwap m K * c * wSwap m K, Subgroup.mul_mem _ (Subgroup.mul_mem _ hw hc) hw, ?_, ?_⟩
  · rw [key]; exact hC3
  · rw [key, hE3, hrT]; exact hrc

end CFSG.LeanEval.Ore.OmegaMinus
