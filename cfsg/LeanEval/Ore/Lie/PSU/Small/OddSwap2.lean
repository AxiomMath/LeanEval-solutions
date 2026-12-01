module

public import LeanEval.Ore.Lie.PSU.Small.OddSwap1
public import LeanEval.Ore.Lie.PSU.Small.Swap2

/-!
# Odd `n`: the transposition conjugates `levBlkO D₁ 1` to `levBlkO D₂ 1`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

section entries
variable (l : GL (Fin m) K) (d : Kˣ)

theorem levBlkO_ee (i j : Fin m) :
    levBlkO σ m l d (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = (l : Matrix (Fin m) (Fin m) K) i j := rfl
theorem levBlkO_em (i : Fin m) (z : Fin 1) :
    levBlkO σ m l d (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr z)) = 0 := rfl
theorem levBlkO_me (i : Fin m) (z : Fin 1) :
    levBlkO σ m l d (Sum.inl (Sum.inr z)) (Sum.inl (Sum.inl i)) = 0 := rfl
theorem levBlkO_mm (z z' : Fin 1) :
    levBlkO σ m l d (Sum.inl (Sum.inr z)) (Sum.inl (Sum.inr z')) = (d : K) * (if z = z' then 1 else 0) := by
  simp [levBlkO, lamBlk, sc, Matrix.one_apply]
theorem levBlkO_ef (i j : Fin m) :
    levBlkO σ m l d (Sum.inl (Sum.inl i)) (Sum.inr j) = 0 := rfl
theorem levBlkO_mf (z : Fin 1) (j : Fin m) :
    levBlkO σ m l d (Sum.inl (Sum.inr z)) (Sum.inr j) = 0 := rfl
theorem levBlkO_fe (i j : Fin m) :
    levBlkO σ m l d (Sum.inr i) (Sum.inl (Sum.inl j)) = 0 := rfl
theorem levBlkO_fm (i : Fin m) (z : Fin 1) :
    levBlkO σ m l d (Sum.inr i) (Sum.inl (Sum.inr z)) = 0 := rfl
theorem levBlkO_ff (i j : Fin m) :
    levBlkO σ m l d (Sum.inr i) (Sum.inr j) =
      σ (((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (Fin.rev j) (Fin.rev i)) := by
  simp only [levBlkO, Matrix.fromBlocks_apply₂₂, JXJ_apply, adjM, Matrix.transpose_apply,
    Matrix.map_apply]

end entries

theorem swap_conj_levBlkO (hσσ : ∀ x, σ (σ x) = x) (e0 : Fin m) (D1 D2 : GL (Fin m) K)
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
      σ ((D1 : Matrix (Fin m) (Fin m) K) e0 e0)) (d : Kˣ) :
    SbO K e0 * levBlkO σ m D1 d * SbO K e0 = levBlkO σ m D2 d := by
  ext a b
  rw [SbO, perm_conj _ (tauO_sq e0)]
  have hrne : ∀ j : Fin m, j ≠ Fin.rev e0 → Fin.rev j ≠ e0 := fun j hj h => hj (by
    rw [← h, Fin.rev_rev])
  rcases a with (i | z) | i <;> rcases b with (j | z') | j
  · by_cases hi : i = e0 <;> by_cases hj : j = e0
    · subst hi; subst hj
      rw [tauO_e0, levBlkO_ff, levBlkO_ee, Fin.rev_rev, hD2e]
    · subst hi
      rw [tauO_e0, tauO_ne_inl _ _ hj, levBlkO_fe, levBlkO_ee, hD2 _ _ (fun h => hj h.2),
        (hA j hj).1]
    · subst hj
      rw [tauO_e0, tauO_ne_inl _ _ hi, levBlkO_ef, levBlkO_ee, hD2 _ _ (fun h => hi h.1),
        (hA i hi).2]
    · rw [tauO_ne_inl _ _ hi, tauO_ne_inl _ _ hj, levBlkO_ee, levBlkO_ee,
        hD2 _ _ (fun h => hi h.1)]
  · by_cases hi : i = e0
    · subst hi; rw [tauO_e0, tauO_mid, levBlkO_fm, levBlkO_em]
    · rw [tauO_ne_inl _ _ hi, tauO_mid, levBlkO_em, levBlkO_em]
  · by_cases hj : j = Fin.rev e0 <;> by_cases hi : i = e0
    · subst hj; subst hi
      rw [tauO_e0, tauO_el, levBlkO_fe, levBlkO_ef]
    · subst hj
      rw [tauO_ne_inl _ _ hi, tauO_el, levBlkO_ee, levBlkO_ef, (hA i hi).2]
    · subst hi
      rw [tauO_e0, tauO_ne_inr _ _ hj, levBlkO_ff, levBlkO_ef, Fin.rev_rev,
        (hC _ (hrne j hj)).2, map_zero]
    · rw [tauO_ne_inl _ _ hi, tauO_ne_inr _ _ hj, levBlkO_ef, levBlkO_ef]
  · by_cases hj : j = e0
    · subst hj; rw [tauO_mid, tauO_e0, levBlkO_mf, levBlkO_me]
    · rw [tauO_mid, tauO_ne_inl _ _ hj, levBlkO_me, levBlkO_me]
  · rw [tauO_mid, tauO_mid, levBlkO_mm, levBlkO_mm]
  · by_cases hj : j = Fin.rev e0
    · subst hj; rw [tauO_mid, tauO_el, levBlkO_me, levBlkO_mf]
    · rw [tauO_mid, tauO_ne_inr _ _ hj, levBlkO_mf, levBlkO_mf]
  · by_cases hi : i = Fin.rev e0 <;> by_cases hj : j = e0
    · subst hi; subst hj
      rw [tauO_el, tauO_e0, levBlkO_ef, levBlkO_fe]
    · subst hi
      rw [tauO_el, tauO_ne_inl _ _ hj, levBlkO_ee, levBlkO_fe, (hA j hj).1]
    · subst hj
      rw [tauO_ne_inr _ _ hi, tauO_e0, levBlkO_ff, levBlkO_fe, Fin.rev_rev,
        (hC _ (hrne i hi)).1, map_zero]
    · rw [tauO_ne_inr _ _ hi, tauO_ne_inl _ _ hj, levBlkO_fe, levBlkO_fe]
  · by_cases hi : i = Fin.rev e0
    · subst hi; rw [tauO_el, tauO_mid, levBlkO_em, levBlkO_fm]
    · rw [tauO_ne_inr _ _ hi, tauO_mid, levBlkO_fm, levBlkO_fm]
  · by_cases hi : i = Fin.rev e0 <;> by_cases hj : j = Fin.rev e0
    · subst hi; subst hj
      rw [tauO_el, levBlkO_ee, levBlkO_ff, Fin.rev_rev, hC2e, hσσ]
    · subst hi
      rw [tauO_el, tauO_ne_inr _ _ hj, levBlkO_ef, levBlkO_ff, Fin.rev_rev,
        hC2 _ _ (fun h => hrne j hj h.1), (hC _ (hrne j hj)).2, map_zero]
    · subst hj
      rw [tauO_ne_inr _ _ hi, tauO_el, levBlkO_fe, levBlkO_ff, Fin.rev_rev,
        hC2 _ _ (fun h => hrne i hi h.2), (hC _ (hrne i hi)).1, map_zero]
    · rw [tauO_ne_inr _ _ hi, tauO_ne_inr _ _ hj, levBlkO_ff, levBlkO_ff,
        hC2 _ _ (fun h => hrne j hj h.1)]

end CFSG.LeanEval.Ore.SUn.Cell
