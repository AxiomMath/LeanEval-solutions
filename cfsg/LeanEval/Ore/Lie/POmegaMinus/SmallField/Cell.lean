module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Blk
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.CellAlg

/-!
# The cell: an isometry with `E`-block `1` and pivot `1` is `um · up` with `um ∈ Q⁻`, `up ∈ Q⁺`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem triR_true_blk3 {EE EA EF AE AA AF FE FA FF}
    (h1 : EE = 1) (h2 : EA = 0) (h3 : EF = 0) (h4 : AA = 1) (h5 : AF = 0) (h6 : FF = 1) :
    TriR m true (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) := by
  intro a b hab
  rcases a with i | i | i <;> rcases b with j | j | j <;> simp [rk] at hab <;>
    simp [blk3, h1, h2, h3, h4, h5, h6, Matrix.one_apply]

theorem triR_false_blk3 {EE EA EF AE AA AF FE FA FF}
    (h1 : EE = 1) (h2 : AE = 0) (h3 : FE = 0) (h4 : AA = 1) (h5 : FA = 0) (h6 : FF = 1) :
    TriR m false (blk3 EE EA EF AE AA AF FE FA FF : Matrix (Idx m) (Idx m) K) := by
  intro a b hab
  rcases a with i | i | i <;> rcases b with j | j | j <;> simp [rk] at hab <;>
    simp [blk3, h1, h2, h3, h4, h5, h6, Matrix.one_apply]

theorem blk3_one : (blk3 (1 : Matrix (Fin m) (Fin m) K) 0 0 0 (1 : Matrix (Fin 2) (Fin 2) K) 0 0 0
    (1 : Matrix (Fin m) (Fin m) K) : Matrix (Idx m) (Idx m) K) = 1 := by
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp [blk3, Matrix.one_apply]

/-- lower block-unitriangular element `um`. -/
@[expose] def umM (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K) (G : Matrix (Fin m) (Fin 2) K) :
    Matrix (Idx m) (Idx m) K := blk3 1 0 0 D 1 0 F G 1
@[expose] def umInvM (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K) (G : Matrix (Fin m) (Fin 2) K) :
    Matrix (Idx m) (Idx m) K := blk3 1 0 0 (-D) 1 0 (-F + G * D) (-G) 1

theorem um_mul_inv (D F G) : umM D F G * umInvM D F G = (1 : Matrix (Idx m) (Idx m) K) := by
  rw [umM, umInvM, mul_blocks, ← blk3_one]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp <;> first | abel | noncomm_ring

theorem um_inv_mul (D F G) : umInvM D F G * umM D F G = (1 : Matrix (Idx m) (Idx m) K) := by
  rw [umM, umInvM, mul_blocks, ← blk3_one]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp <;> first | abel | noncomm_ring

/-- upper block-unitriangular element `up`. -/
@[expose] def upM (B : Matrix (Fin m) (Fin 2) K) (C : Matrix (Fin m) (Fin m) K) (Y : Matrix (Fin 2) (Fin m) K) :
    Matrix (Idx m) (Idx m) K := blk3 1 B C 0 1 Y 0 0 1
@[expose] def upInvM (B : Matrix (Fin m) (Fin 2) K) (C : Matrix (Fin m) (Fin m) K) (Y : Matrix (Fin 2) (Fin m) K) :
    Matrix (Idx m) (Idx m) K := blk3 1 (-B) (B * Y - C) 0 1 (-Y) 0 0 1

theorem up_mul_inv (B C Y) : upM B C Y * upInvM B C Y = (1 : Matrix (Idx m) (Idx m) K) := by
  rw [upM, upInvM, mul_blocks, ← blk3_one]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp <;> first | abel | noncomm_ring

theorem up_inv_mul (B C Y) : upInvM B C Y * upM B C Y = (1 : Matrix (Idx m) (Idx m) K) := by
  rw [upM, upInvM, mul_blocks, ← blk3_one]
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3, tFF_blk3]
  congr 1 <;> simp <;> first | abel | noncomm_ring

/-- `um` as an element of `GL`. -/
@[expose] def umGL (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K)
    (G : Matrix (Fin m) (Fin 2) K) : GL (Idx m) K :=
  ⟨umM D F G, umInvM D F G, um_mul_inv _ _ _, um_inv_mul _ _ _⟩

theorem umGL_val (D F G) : ((umGL D F G : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = umM D F G := rfl
theorem umGL_inv_val (D F G) :
    (((umGL D F G)⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = umInvM D F G := rfl

/-- `up` as an element of `GL`. -/
@[expose] def upGL (B : Matrix (Fin m) (Fin 2) K) (C : Matrix (Fin m) (Fin m) K)
    (Y : Matrix (Fin 2) (Fin m) K) : GL (Idx m) K :=
  ⟨upM B C Y, upInvM B C Y, up_mul_inv _ _ _, up_inv_mul _ _ _⟩

theorem upGL_val (B C Y) : ((upGL B C Y : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = upM B C Y := rfl
theorem upGL_inv_val (B C Y) :
    (((upGL B C Y)⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = upInvM B C Y := rfl

theorem umGL_mem_iso (b c : K) (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K)
    (h0 : ∀ x : Fin m → K, x ⬝ᵥ (F *ᵥ x) + QA b c (D *ᵥ x) = 0) :
    umGL D F (Gm b c D) ∈ Iso m K b c := by
  rw [iso_blocks]
  intro x y z
  simp only [umGL_val, umM, tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3,
    tFA_blk3, tFF_blk3, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, Matrix.mulVec_add]
  have h1 := h0 x
  have h2 := dot_Gm b c D x z
  rw [QA_add]
  simp only [dotProduct_add]
  linear_combination h1 + h2

/-- Core: an isometry with `E`-block `1` and pivot `1` is `um · up`. -/
theorem cell_core (b c : K) (h : GL (Idx m) K) (hI : h ∈ Iso m K b c)
    (hEE : tEE (h : Matrix (Idx m) (Idx m) K) = 1)
    (hpiv : tAA (h : Matrix (Idx m) (Idx m) K) =
      1 + tAE (h : Matrix (Idx m) (Idx m) K) * tEA (h : Matrix (Idx m) (Idx m) K)) :
    ∃ um ∈ Qs m K b c true, ∃ up ∈ Qs m K b c false, h = um * up := by
  set M : Matrix (Idx m) (Idx m) K := (h : Matrix (Idx m) (Idx m) K) with hM
  have hI' := (iso_blocks b c h).1 hI
  rw [← hM, hEE] at hI'
  simp only [Matrix.one_mulVec] at hI'
  have Zid := cell_Zid b c hI' hpiv
  have Wid := cell_Wid b c hI'
  have i0 := cell_i0 b c hI'
  have hprod : h = umGL (tAE M) (tFE M) (Gm b c (tAE M)) *
      upGL (tEA M) (tEF M) (tAF M - tAE M * tEF M) := by
    apply Units.ext
    show M = umM _ _ _ * upM _ _ _
    rw [umM, upM, mul_blocks]
    simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3,
      tFF_blk3]
    conv_lhs => rw [← blk3_toBlk M]
    congr 1 <;> simp [hEE, hpiv, Zid, Wid] <;> first | abel | noncomm_ring
  have humI := umGL_mem_iso b c (tAE M) (tFE M) i0
  have hupI : upGL (tEA M) (tEF M) (tAF M - tAE M * tEF M) ∈ Iso m K b c := by
    have : upGL (tEA M) (tEF M) (tAF M - tAE M * tEF M) =
        (umGL (tAE M) (tFE M) (Gm b c (tAE M)))⁻¹ * h := by rw [hprod]; group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ humI) hI
  refine ⟨_, ⟨humI, ?_, ?_⟩, _, ⟨hupI, ?_, ?_⟩, hprod⟩
  · rw [umGL_val]; exact triR_true_blk3 rfl rfl rfl rfl rfl rfl
  · rw [umGL_inv_val]; exact triR_true_blk3 rfl rfl rfl rfl rfl rfl
  · rw [upGL_val]; exact triR_false_blk3 rfl rfl rfl rfl rfl rfl
  · rw [upGL_inv_val]; exact triR_false_blk3 rfl rfl rfl rfl rfl rfl

theorem lev_eq_blk3 (A : GL (Fin m) K) :
    (lev A : Matrix (Idx m) (Idx m) K) =
      blk3 (A : Matrix (Fin m) (Fin m) K) 0 0 0 1 0 0 0 (invT A) := by
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp [lev, levMat, blk3, Matrix.one_apply, invT]

/-- General cell: `E`-block invertible and pivot `1` give `h = um · Lev(R) · up`. -/
theorem cell_of_cond (b c : K) (h : GL (Idx m) K) (hI : h ∈ Iso m K b c) (R : GL (Fin m) K)
    (hR : (R : Matrix (Fin m) (Fin m) K) = tEE (h : Matrix (Idx m) (Idx m) K))
    (hpiv : tAA (h : Matrix (Idx m) (Idx m) K) =
      1 + tAE (h : Matrix (Idx m) (Idx m) K) * ((R⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
        tEA (h : Matrix (Idx m) (Idx m) K)) :
    ∃ um ∈ Qs m K b c true, ∃ up ∈ Qs m K b c false, h = um * lev R * up := by
  set h₁ : GL (Idx m) K := lev R⁻¹ * h with hh₁
  have hI₁ : h₁ ∈ Iso m K b c := Subgroup.mul_mem _ (lev_mem_iso b c _) hI
  have hmat : (h₁ : Matrix (Idx m) (Idx m) K) =
      (lev R⁻¹ : Matrix (Idx m) (Idx m) K) * (h : Matrix (Idx m) (Idx m) K) := rfl
  rw [lev_eq_blk3, mul_blocks] at hmat
  simp only [tEE_blk3, tEA_blk3, tEF_blk3, tAE_blk3, tAA_blk3, tAF_blk3, tFE_blk3, tFA_blk3,
    tFF_blk3] at hmat
  have hRinv : ((R⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * tEE (h : Matrix (Idx m) (Idx m) K) = 1 := by
    rw [← hR]; exact R.inv_mul
  have e1 : tEE (h₁ : Matrix (Idx m) (Idx m) K) = 1 := by
    rw [hmat, tEE_blk3]; simpa using hRinv
  have e2 : tAE (h₁ : Matrix (Idx m) (Idx m) K) = tAE (h : Matrix (Idx m) (Idx m) K) := by
    rw [hmat, tAE_blk3]; simp
  have e3 : tEA (h₁ : Matrix (Idx m) (Idx m) K) =
      ((R⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * tEA (h : Matrix (Idx m) (Idx m) K) := by
    rw [hmat, tEA_blk3]; simp
  have e4 : tAA (h₁ : Matrix (Idx m) (Idx m) K) = tAA (h : Matrix (Idx m) (Idx m) K) := by
    rw [hmat, tAA_blk3]; simp
  obtain ⟨um₁, hum₁, up₁, hup₁, hprod⟩ := cell_core b c h₁ hI₁ e1 (by
    rw [e4, e2, e3, hpiv, Matrix.mul_assoc])
  refine ⟨lev R * um₁ * (lev R)⁻¹, Qs_conj b c true R hum₁, up₁, hup₁, ?_⟩
  have : h = lev R * h₁ := by rw [hh₁, lev_inv']; group
  rw [this, hprod]; group

end CFSG.LeanEval.Ore.OmegaMinus
