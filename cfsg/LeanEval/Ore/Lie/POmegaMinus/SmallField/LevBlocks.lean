module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Levi

/-!
# Coordinates relative to a side `s` and the block structure of `Lev(A)`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- side coordinate (`false`: `eᵢ`, `true`: `fᵢ`) -/
@[expose] def eI (m : ℕ) (s : Bool) (j : Fin m) : Idx m := if s then .inr (.inl j) else .inl j
/-- opposite-side coordinate -/
@[expose] def oI (m : ℕ) (s : Bool) (j : Fin m) : Idx m := if s then .inl j else .inr (.inl j)
/-- anisotropic-plane coordinate -/
@[expose] def aI (m : ℕ) (j : Fin 2) : Idx m := .inr (.inr j)

theorem rk_eI (s : Bool) (j : Fin m) : rk m s (eI m s j) = 0 := by cases s <;> simp [rk, eI]
theorem rk_oI (s : Bool) (j : Fin m) : rk m s (oI m s j) = 2 := by cases s <;> simp [rk, oI]
theorem rk_aI (s : Bool) (j : Fin 2) : rk m s (aI m j) = 1 := by cases s <;> simp [rk, aI]

theorem idx_cases (s : Bool) (a : Idx m) :
    (∃ i, a = eI m s i) ∨ (∃ i, a = oI m s i) ∨ ∃ j, a = aI m j := by
  rcases a with i | i | j <;> cases s <;> simp [eI, oI, aI]

theorem sum_idx (s : Bool) (f : Idx m → K) :
    ∑ k, f k = ∑ i, f (eI m s i) + ∑ i, f (oI m s i) + ∑ j, f (aI m j) := by
  cases s <;> simp [eI, oI, aI, Fintype.sum_sum_type, add_comm, add_left_comm, add_assoc]

/-- inverse transpose -/
@[expose] noncomputable def invT (A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K := ((A⁻¹ : GL (Fin m) K) : Matrix _ _ K)ᵀ

/-- the Levi block acting on the side coordinates -/
@[expose] noncomputable def Ms (s : Bool) (A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  if s then invT A else (A : Matrix _ _ K)
/-- the Levi block acting on the opposite coordinates -/
@[expose] noncomputable def Mo (s : Bool) (A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  if s then (A : Matrix _ _ K) else invT A

variable (A : GL (Fin m) K) (s : Bool)

theorem lev_ee (i j : Fin m) : (lev A : Matrix _ _ K) (eI m s i) (eI m s j) = Ms s A i j := by
  cases s <;> simp [lev, levMat, eI, Ms, invT]
theorem lev_oo (i j : Fin m) : (lev A : Matrix _ _ K) (oI m s i) (oI m s j) = Mo s A i j := by
  cases s <;> simp [lev, levMat, oI, Mo, invT]
theorem lev_aa (i j : Fin 2) : (lev A : Matrix _ _ K) (aI m i) (aI m j) = (1 : Matrix (Fin 2) (Fin 2) K) i j := by
  simp [lev, levMat, aI]
theorem lev_eo (i j : Fin m) : (lev A : Matrix _ _ K) (eI m s i) (oI m s j) = 0 := by
  cases s <;> simp [lev, levMat, eI, oI]
theorem lev_oe (i j : Fin m) : (lev A : Matrix _ _ K) (oI m s i) (eI m s j) = 0 := by
  cases s <;> simp [lev, levMat, eI, oI]
theorem lev_ea (i : Fin m) (j : Fin 2) : (lev A : Matrix _ _ K) (eI m s i) (aI m j) = 0 := by
  cases s <;> simp [lev, levMat, eI, aI]
theorem lev_ae (i : Fin 2) (j : Fin m) : (lev A : Matrix _ _ K) (aI m i) (eI m s j) = 0 := by
  cases s <;> simp [lev, levMat, eI, aI]
theorem lev_oa (i : Fin m) (j : Fin 2) : (lev A : Matrix _ _ K) (oI m s i) (aI m j) = 0 := by
  cases s <;> simp [lev, levMat, oI, aI]
theorem lev_ao (i : Fin 2) (j : Fin m) : (lev A : Matrix _ _ K) (aI m i) (oI m s j) = 0 := by
  cases s <;> simp [lev, levMat, oI, aI]

/-- `Lev(A)` is block diagonal for the rank function. -/
theorem lev_bd (a b : Idx m) (h : rk m s a ≠ rk m s b) : (lev A : Matrix _ _ K) a b = 0 := by
  rcases idx_cases s a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases idx_cases s b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  all_goals first
    | (exfalso; apply h; simp [rk_eI, rk_oI, rk_aI]; done)
    | simp [lev_eo, lev_oe, lev_ea, lev_ae, lev_oa, lev_ao]

end CFSG.LeanEval.Ore.OmegaMinus
