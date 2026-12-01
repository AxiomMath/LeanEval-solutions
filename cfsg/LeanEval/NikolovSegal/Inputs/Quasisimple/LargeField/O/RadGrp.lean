module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.RadParam

/-!
# Group structure of `R⁺` (node `om_lf_radgrp`)

`uN : R⁺ → (K^{κ×m}, +)` is a homomorphism; on its kernel `uT` is additive with alternating values;
sections exist.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

section entries

variable {M₀ : Matrix κ κ K} {u : GL (OI m κ) K}

theorem Rp_XX (hu : u ∈ Rp m M₀) (i i' : Fin m) :
    (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inl i')) = if i = i' then 1 else 0 :=
        by
  rw [hu.2 _ _ (by simp [rk])]; simp [Matrix.one_apply]

theorem Rp_VX (hu : u ∈ Rp m M₀) (k : κ) (i' : Fin m) :
    (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inl i')) = 0 := by
  rw [hu.2 _ _ (by simp [rk])]; simp [Matrix.one_apply]

theorem Rp_VV (hu : u ∈ Rp m M₀) (k k' : κ) :
    (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inr k')) = if k = k' then 1 else 0 :=
        by
  rw [hu.2 _ _ (by simp [rk])]; simp [Matrix.one_apply]

theorem Rp_YX (hu : u ∈ Rp m M₀) (j : Fin m) (i' : Fin m) :
    (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inl i')) = 0 := by
  rw [hu.2 _ _ (by simp [rk])]; simp [Matrix.one_apply]

theorem Rp_YV (hu : u ∈ Rp m M₀) (j : Fin m) (k' : κ) :
    (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k')) = 0 := by
  rw [hu.2 _ _ (by simp [rk])]; simp [Matrix.one_apply]

theorem Rp_YY (hu : u ∈ Rp m M₀) (j j' : Fin m) :
    (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inr j') = if j = j' then 1 else 0 := by
  rw [hu.2 _ _ (by simp [rk])]; simp [Matrix.one_apply]

end entries

theorem om_uN_mul (M₀ : Matrix κ κ K) {u v : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (hv : v ∈ Rp m M₀) :
    uN (u * v) = uN u + uN v := by
  ext k j
  simp only [uN, Matrix.of_apply, Units.val_mul, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.add_apply, Rp_VX hu, zero_mul, Finset.sum_const_zero, Rp_VV hu, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Rp_YY hv, mul_ite, mul_one,
        mul_zero]
  ring

theorem om_uN_one : uN (1 : GL (OI m κ) K) = 0 := by
  ext k j; simp [uN, Matrix.one_apply]

theorem om_uN_inv (M₀ : Matrix κ κ K) {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    uN u⁻¹ = -uN u := by
  have h := om_uN_mul M₀ (inv_mem hu) hu
  rw [inv_mul_cancel, om_uN_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- An alternating matrix: zero diagonal and `S i j = - S j i`. -/
@[expose] def IsAltM (S : Matrix (Fin m) (Fin m) K) : Prop :=
  (∀ i, S i i = 0) ∧ ∀ i j, S i j = - S j i

theorem om_isAlt_form {S : Matrix (Fin m) (Fin m) K} (hS : IsAltM S) (y : Fin m → K) :
    (S *ᵥ y) ⬝ᵥ y = 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    simp only
    rw [hS.2 p.1 p.2]; ring
  · intro p _ hp heq
    apply hp
    have : p.2 = p.1 := (Prod.mk.inj heq).1
    rw [← this, hS.1]; ring
  · intro p _; simp
  · intro p _; simp

theorem om_uT_alt (M₀ : Matrix κ κ K) {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (hN : uN u = 0) :
    IsAltM (uT u) := by
  have hT := (om_Rp_param M₀ hu).1
  rw [hN] at hT
  simp only [Matrix.zero_mulVec, zero_dotProduct, add_zero] at hT
  have hd : ∀ i, uT u i i = 0 := by
    intro i
    have := hT (Pi.single i 1)
    simpa [Matrix.mulVec_single_one, dotProduct_single, Matrix.col_apply] using this
  refine ⟨hd, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hd]; simp
  · have := hT (Pi.single i 1 + Pi.single j 1)
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single_one,
      Matrix.col_apply, dotProduct_single, Pi.add_apply, Pi.single_apply] at this
    simp [hij, Ne.symm hij, hd] at this
    linear_combination this

theorem om_uT_mul (M₀ : Matrix κ κ K) {u v : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (hv : v ∈ Rp m M₀)
    (hNu : uN u = 0) (hNv : uN v = 0) : uT (u * v) = uT u + uT v := by
  ext i j
  have hNv' : ∀ k j, (v : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j) = 0 := fun k j => by
    have := congrFun (congrFun hNv k) j
    simpa [uN] using this
  simp only [uT, Matrix.of_apply, Units.val_mul, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.add_apply, Rp_XX hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_eq', hNv', mul_zero, Finset.sum_const_zero, Rp_YY hv, mul_ite, mul_one]
  ring

theorem om_uT_one : uT (1 : GL (OI m κ) K) = 0 := by
  ext i j; simp [uT, Matrix.one_apply]

theorem om_uT_inv (M₀ : Matrix κ κ K) {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (hN : uN u = 0) :
    uT u⁻¹ = -uT u := by
  have hN' : uN u⁻¹ = 0 := by rw [om_uN_inv M₀ hu, hN, neg_zero]
  have h := om_uT_mul M₀ (inv_mem hu) hu hN' hN
  rw [inv_mul_cancel, om_uT_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Section of `uN`. -/
theorem om_exists_Rp_N (M₀ : Matrix κ κ K) (N : Matrix κ (Fin m) K) :
    ∃ u ∈ Rp m M₀, uN u = N := by
  have hT : ∀ y, ((-(Nᵀ * M₀ * N)) *ᵥ y) ⬝ᵥ y + (N *ᵥ y) ⬝ᵥ (M₀ *ᵥ (N *ᵥ y)) = 0 := by
    intro y
    have e : (Nᵀ * M₀ * N) *ᵥ y = Nᵀ *ᵥ (M₀ *ᵥ (N *ᵥ y)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e2 : ∀ w : κ → K, (Nᵀ *ᵥ w) ⬝ᵥ y = w ⬝ᵥ (N *ᵥ y) := fun w => by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    rw [Matrix.neg_mulVec, neg_dotProduct, e, e2, dotProduct_comm (M₀ *ᵥ (N *ᵥ y))]
    ring
  obtain ⟨u, hu, hu'⟩ := omp_u_mem M₀ (-(Nᵀ * M₀ * N)) N hT
  refine ⟨u, hu, ?_⟩
  ext k j
  simp [uN, hu', omp_u, Matrix.fromBlocks]

/-- Section of `uT` on the kernel of `uN`. -/
theorem om_exists_Rp_T (M₀ : Matrix κ κ K) {S : Matrix (Fin m) (Fin m) K} (hS : IsAltM S) :
    ∃ u ∈ Rp m M₀, uN u = 0 ∧ uT u = S := by
  have hT : ∀ y, (S *ᵥ y) ⬝ᵥ y + ((0 : Matrix κ (Fin m) K) *ᵥ y) ⬝ᵥ
      (M₀ *ᵥ ((0 : Matrix κ (Fin m) K) *ᵥ y)) = 0 := by
    intro y
    simp [om_isAlt_form hS y]
  obtain ⟨u, hu, hu'⟩ := omp_u_mem M₀ S 0 hT
  refine ⟨u, hu, ?_, ?_⟩
  · ext k j
    simp [uN, hu', omp_u, Matrix.fromBlocks]
  · ext i j
    simp [uT, hu', omp_u, Matrix.fromBlocks]

end NikolovSegal.Quasisimple.LargeField.O
