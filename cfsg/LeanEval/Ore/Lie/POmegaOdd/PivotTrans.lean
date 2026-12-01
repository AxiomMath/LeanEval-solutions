module

public import LeanEval.Ore.Lie.POmegaOdd.PivotCore
public import LeanEval.Ore.Lie.POmegaOdd.Swap

/-!
# Transitivity of the isometry group on nonzero singular vectors (elementary, via Eichler maps)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K] {n : ℕ}

theorem act_pOdd (v : Ix n → K) : act (pOdd n K) v = fun a => v (swapOdd a) := by
  ext a
  simp [act, pOdd_val, Matrix.mulVec, dotProduct]

theorem pOdd_mul_self : pOdd n K * pOdd n K = 1 := by
  ext a b
  simp only [Units.val_mul, pOdd_val, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.one_apply, swapOdd_swapOdd, Units.val_one]

theorem act_hOdd_const_e1 (u : Kˣ) :
    act (hOdd (fun _ : Fin (n + 1) => u)) (e1 n) = (u : K) • e1 n := by
  ext a
  simp only [act, hOdd_val, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rcases a with i | i | ⟨⟩ <;> simp [wOdd, e1, Pi.single_apply]

theorem Q_sub_e1 (v : Ix (n + 1) → K) (hv : StatedQuadOdd (n + 1) K v = 0) :
    StatedQuadOdd (n + 1) K (v - e1 n) = - v (.inr (.inl 0)) := by
  have h := Q_add v ((-1 : K) • e1 n)
  rw [Q_smul, Bf_smul_right, Q_e1, hv, Bf_e1_right] at h
  have : v + (-1 : K) • e1 n = v - e1 n := by module
  rw [this] at h
  rw [h]; ring

theorem exists_act_e1_of_ne (v : Ix (n + 1) → K) (hv : StatedQuadOdd (n + 1) K v = 0)
    (hx : v (.inl 0) ≠ 0) :
    ∃ h ∈ IsoGrp (StatedQuadOdd (n + 1) K), act h (e1 n) = v := by
  set x := v (.inl 0) with hxdef
  set v' := x⁻¹ • v with hv'
  have hQv' : StatedQuadOdd (n + 1) K v' = 0 := by
    rw [hv', Q_smul, hv, mul_zero]
  have hv'0 : v' (.inl 0) = 1 := by
    simp only [hv', Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hx
  set w := v' - e1 n with hw
  have hw0 : w (.inl 0) = 0 := by
    simp [hw, hv'0, e1]
  have hfw : Bf (f1 n) w = 0 := by rw [Bf_f1_left, hw0]
  have hQw := Q_sub_e1 v' hQv'
  rw [← hw] at hQw
  refine ⟨eichGL (f1 n) w Q_f1 hfw * hOdd (fun _ : Fin (n + 1) => Units.mk0 x hx),
    Subgroup.mul_mem _ (eichGL_mem_iso _ _ _ _) (hOdd_mem_iso _), ?_⟩
  rw [act_mul, act_hOdd_const_e1, act_smul, act_eichGL]
  unfold eichFun
  rw [Bf_e1_f1, Bf_e1_left, hQw]
  have hwy : w (.inr (.inl 0)) = v' (.inr (.inl 0)) := by simp [hw, e1]
  rw [hwy]
  have : e1 n + (1 : K) • w - v' (.inr (.inl 0)) • f1 n - (-v' (.inr (.inl 0)) * 1) • f1 n = v' := by
    have h2 : e1 n + w = v' := by rw [hw]; abel
    rw [← h2]; module
  rw [this, Units.val_mk0, hv', smul_smul, mul_inv_cancel₀ hx, one_smul]


theorem Bf_single_inr_inl (v : Ix n → K) (j : Fin n) :
    Bf v (Pi.single (.inr (.inl j)) 1) = v (.inl j) := by
  simp [Bf, Pi.single_apply]

theorem Bf_single_inl (v : Ix n → K) (j : Fin n) :
    Bf v (Pi.single (.inl j) 1) = v (.inr (.inl j)) := by
  simp [Bf, Pi.single_apply]

theorem Bf_single_z (v : Ix n → K) :
    Bf v (Pi.single (.inr (.inr ())) 1) = 2 * v (.inr (.inr ())) := by
  simp [Bf, Pi.single_apply]

theorem exists_basis_B_ne (h2 : (2 : K) ≠ 0) (v : Ix (n + 1) → K) (hv0 : v ≠ 0)
    (hx : v (.inl 0) = 0) (hy : v (.inr (.inl 0)) = 0) :
    ∃ w : Ix (n + 1) → K, w (.inr (.inl 0)) = 0 ∧ Bf v w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hv0
  ext b
  rcases b with j | j | ⟨⟩
  · by_cases hj : j = 0
    · subst hj; exact hx
    · have := hcon (Pi.single (.inr (.inl j)) 1) (by simp [Pi.single_apply, Ne.symm hj])
      rwa [Bf_single_inr_inl] at this
  · by_cases hj : j = 0
    · subst hj; exact hy
    · have := hcon (Pi.single (.inl j) 1) (by simp [Pi.single_apply])
      rwa [Bf_single_inl] at this
  · have := hcon (Pi.single (.inr (.inr ())) 1) (by simp [Pi.single_apply])
    rw [Bf_single_z] at this
    exact (mul_eq_zero.1 this).resolve_left h2

theorem exists_act_e1_of_singular (h2 : (2 : K) ≠ 0) (v : Ix (n + 1) → K)
    (hv : StatedQuadOdd (n + 1) K v = 0) (hv0 : v ≠ 0) :
    ∃ h ∈ IsoGrp (StatedQuadOdd (n + 1) K), act h (e1 n) = v := by
  by_cases hx : v (.inl 0) = 0
  swap
  · exact exists_act_e1_of_ne v hv hx
  by_cases hy : v (.inr (.inl 0)) = 0
  swap
  · -- swap `e₁ ↔ f₁` first
    have hv2 : StatedQuadOdd (n + 1) K (act (pOdd (n + 1) K) v) = 0 := by
      rw [Q_act_of_mem pOdd_mem_iso, hv]
    have hx2 : act (pOdd (n + 1) K) v (.inl 0) ≠ 0 := by
      rw [act_pOdd]; exact hy
    obtain ⟨h, hh, hhe⟩ := exists_act_e1_of_ne _ hv2 hx2
    refine ⟨pOdd (n + 1) K * h, Subgroup.mul_mem _ pOdd_mem_iso hh, ?_⟩
    rw [act_mul, hhe]
    simp only [act_pOdd, swapOdd_swapOdd]
  · obtain ⟨w, hw, hB⟩ := exists_basis_B_ne h2 v hv0 hx hy
    set E := eichGL (e1 n) w Q_e1 (by rw [Bf_e1_left, hw]) with hE
    have hEv : act E v = v - Bf v w • e1 n := by
      rw [hE, act_eichGL]
      unfold eichFun
      rw [Bf_e1_right, hy]; simp
    have hQ2 : StatedQuadOdd (n + 1) K (act E v) = 0 := by
      rw [Q_act_of_mem (eichGL_mem_iso _ _ _ _), hv]
    have hx2 : act E v (.inl 0) ≠ 0 := by
      rw [hEv]; simp [e1, hx, hB]
    obtain ⟨h, hh, hhe⟩ := exists_act_e1_of_ne _ hQ2 hx2
    refine ⟨E⁻¹ * h, Subgroup.mul_mem _ (Subgroup.inv_mem _ (eichGL_mem_iso _ _ _ _)) hh, ?_⟩
    rw [act_mul, hhe, act_inv_act]

end CFSG.LeanEval.Ore
