module

public import LeanEval.Ore.Lie.PSU.Small.Swap1

/-!
# The transposition conjugates `levBlk D₁` to `levBlk D₂` (entrywise form)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem Jm_mul_apply (X : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (Jm K m * X) i j = X (Fin.rev i) j := by
  have hi := i.isLt
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · have h1 : i.val + (Fin.rev i).val + 1 = m := by simp [Fin.val_rev]; omega
    simp only [Jm, Matrix.of_apply, h1, if_true, one_mul]
  · intro k _ hk
    have : ¬ (i.val + k.val + 1 = m) := by
      intro h; apply hk; ext; simp [Fin.val_rev]; omega
    simp [Jm, this]
  · simp

theorem mul_Jm_apply (X : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (X * Jm K m) i j = X i (Fin.rev j) := by
  have hj := j.isLt
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · have h1 : (Fin.rev j).val + j.val + 1 = m := by simp [Fin.val_rev]; omega
    simp only [Jm, Matrix.of_apply, h1, if_true, mul_one]
  · intro k _ hk
    have : ¬ (k.val + j.val + 1 = m) := by
      intro h; apply hk; ext; simp [Fin.val_rev]; omega
    simp [Jm, this]
  · simp

theorem JXJ_apply (X : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (Jm K m * X * Jm K m) i j = X (Fin.rev i) (Fin.rev j) := by
  rw [mul_Jm_apply, Jm_mul_apply]

theorem tau_inl_e0 (e0 : Fin m) : tauSw e0 (Sum.inl e0) = Sum.inr (Fin.rev e0) :=
  Equiv.swap_apply_left _ _

theorem tau_inr_el (e0 : Fin m) : tauSw e0 (Sum.inr (Fin.rev e0)) = Sum.inl e0 :=
  Equiv.swap_apply_right _ _

theorem tau_inl_ne (e0 i : Fin m) (h : i ≠ e0) : tauSw e0 (Sum.inl i) = Sum.inl i :=
  Equiv.swap_apply_of_ne_of_ne (by simpa using h) (by simp)

theorem tau_inr_ne (e0 j : Fin m) (h : j ≠ Fin.rev e0) : tauSw e0 (Sum.inr j) = Sum.inr j :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)

theorem levBlk_ee (l : GL (Fin m) K) (i j : Fin m) :
    levBlk σ m l (Sum.inl i) (Sum.inl j) = (l : Matrix (Fin m) (Fin m) K) i j := rfl
theorem levBlk_ef (l : GL (Fin m) K) (i j : Fin m) :
    levBlk σ m l (Sum.inl i) (Sum.inr j) = 0 := rfl
theorem levBlk_fe (l : GL (Fin m) K) (i j : Fin m) :
    levBlk σ m l (Sum.inr i) (Sum.inl j) = 0 := rfl
theorem levBlk_ff (l : GL (Fin m) K) (i j : Fin m) :
    levBlk σ m l (Sum.inr i) (Sum.inr j) =
      σ (((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (Fin.rev j) (Fin.rev i)) := by
  simp only [levBlk, Matrix.fromBlocks_apply₂₂, JXJ_apply, adjM, Matrix.transpose_apply,
    Matrix.map_apply]

theorem swap_conj_levBlk (hσσ : ∀ x, σ (σ x) = x) (e0 : Fin m) (D1 D2 : GL (Fin m) K)
    (hA : ∀ j, j ≠ e0 →
      (D1 : Matrix (Fin m) (Fin m) K) e0 j = 0 ∧ (D1 : Matrix (Fin m) (Fin m) K) j e0 = 0)
    (hC : ∀ j, j ≠ e0 →
      ((D1⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) e0 j = 0 ∧
      ((D1⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) j e0 = 0)
    (hD2 : ∀ i j, ¬ (i = e0 ∧ j = e0) →
      (D2 : Matrix (Fin m) (Fin m) K) i j = (D1 : Matrix (Fin m) (Fin m) K) i j)
    (hC2 : ∀ i j, ¬ (i = e0 ∧ j = e0) →
      ((D2⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j =
        ((D1⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j)
    (hD2e : (D2 : Matrix (Fin m) (Fin m) K) e0 e0 =
      σ (((D1⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) e0 e0))
    (hC2e : ((D2⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) e0 e0 =
      σ ((D1 : Matrix (Fin m) (Fin m) K) e0 e0)) :
    Sb K e0 * levBlk σ m D1 * Sb K e0 = levBlk σ m D2 := by
  ext a b
  rw [Sb, perm_conj _ (tauSw_sq e0)]
  have hrne : ∀ j : Fin m, j ≠ Fin.rev e0 → Fin.rev j ≠ e0 := fun j hj h => hj (by
    rw [← h, Fin.rev_rev])
  rcases a with i | i <;> rcases b with j | j
  · by_cases hi : i = e0 <;> by_cases hj : j = e0
    · subst hi; subst hj
      rw [tau_inl_e0, levBlk_ff, levBlk_ee, Fin.rev_rev, hD2e]
    · subst hi
      rw [tau_inl_e0, tau_inl_ne _ _ hj, levBlk_fe, levBlk_ee, hD2 _ _ (fun h => hj h.2),
        (hA j hj).1]
    · subst hj
      rw [tau_inl_e0, tau_inl_ne _ _ hi, levBlk_ef, levBlk_ee, hD2 _ _ (fun h => hi h.1),
        (hA i hi).2]
    · rw [tau_inl_ne _ _ hi, tau_inl_ne _ _ hj, levBlk_ee, levBlk_ee, hD2 _ _ (fun h => hi h.1)]
  · by_cases hj : j = Fin.rev e0 <;> by_cases hi : i = e0
    · subst hj; subst hi
      rw [tau_inl_e0, tau_inr_el, levBlk_fe, levBlk_ef]
    · subst hj
      rw [tau_inl_ne _ _ hi, tau_inr_el, levBlk_ee, levBlk_ef, (hA i hi).2]
    · subst hi
      rw [tau_inl_e0, tau_inr_ne _ _ hj, levBlk_ff, levBlk_ef, Fin.rev_rev,
        (hC _ (hrne j hj)).2, map_zero]
    · rw [tau_inl_ne _ _ hi, tau_inr_ne _ _ hj, levBlk_ef, levBlk_ef]
  · by_cases hi : i = Fin.rev e0 <;> by_cases hj : j = e0
    · subst hi; subst hj
      rw [tau_inr_el, tau_inl_e0, levBlk_ef, levBlk_fe]
    · subst hi
      rw [tau_inr_el, tau_inl_ne _ _ hj, levBlk_ee, levBlk_fe, (hA j hj).1]
    · subst hj
      rw [tau_inr_ne _ _ hi, tau_inl_e0, levBlk_ff, levBlk_fe, Fin.rev_rev,
        (hC _ (hrne i hi)).1, map_zero]
    · rw [tau_inr_ne _ _ hi, tau_inl_ne _ _ hj, levBlk_fe, levBlk_fe]
  · by_cases hi : i = Fin.rev e0 <;> by_cases hj : j = Fin.rev e0
    · subst hi; subst hj
      rw [tau_inr_el, levBlk_ee, levBlk_ff, Fin.rev_rev, hC2e, hσσ]
    · subst hi
      rw [tau_inr_el, tau_inr_ne _ _ hj, levBlk_ef, levBlk_ff, Fin.rev_rev,
        hC2 _ _ (fun h => hrne j hj h.1), (hC _ (hrne j hj)).2, map_zero]
    · subst hj
      rw [tau_inr_ne _ _ hi, tau_inr_el, levBlk_fe, levBlk_ff, Fin.rev_rev,
        hC2 _ _ (fun h => hrne i hi h.2), (hC _ (hrne i hi)).1, map_zero]
    · rw [tau_inr_ne _ _ hi, tau_inr_ne _ _ hj, levBlk_ff, levBlk_ff,
        hC2 _ _ (fun h => hrne j hj h.1)]

end CFSG.LeanEval.Ore.SUn.Cell
