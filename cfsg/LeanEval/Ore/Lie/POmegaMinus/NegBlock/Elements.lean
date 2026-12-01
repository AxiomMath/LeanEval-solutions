module

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.Corr

/-!
# The group elements `x`, `y' = y c` with `y' x y'⁻¹ = -x` and `[x,y'] = -1`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {K : Type} [Field K] {b c d : K} {k : ℕ}

theorem xM_mul_inv (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) :
    xM k b c d * fromBlocks (diagonal (sgn k)) 0 0 (fromBlocks (diagonal (sgn k)) 0 0 (-Rm b c d))
      = (1 : Matrix (Idx (k + k)) (Idx (k + k)) K) := by
  have h1 : (diagonal (sgn (K := K) k) : Matrix (Fin (k + k)) (Fin (k + k)) K) *
      diagonal (sgn k) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sgn_mul_self]
    · simp [Matrix.diagonal_apply, hij]
  have h2 : Rm b c d * (-Rm b c d) = (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [Matrix.mul_neg, Rm_sq hd hdd, neg_neg]
  simp [xM, fromBlocks_multiply, h1, h2, ← fromBlocks_one]

theorem inv_mul_xM (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) :
    fromBlocks (diagonal (sgn k)) 0 0 (fromBlocks (diagonal (sgn k)) 0 0 (-Rm b c d)) *
      xM k b c d = (1 : Matrix (Idx (k + k)) (Idx (k + k)) K) := by
  have h1 : (diagonal (sgn (K := K) k) : Matrix (Fin (k + k)) (Fin (k + k)) K) *
      diagonal (sgn k) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sgn_mul_self]
    · simp [Matrix.diagonal_apply, hij]
  have h2 : (-Rm b c d) * Rm b c d = (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [Matrix.neg_mul, Rm_sq hd hdd, neg_neg]
  simp [xM, fromBlocks_multiply, h1, h2, ← fromBlocks_one]

/-- The element `x`. -/
@[expose] noncomputable def xG (k : ℕ) (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) :
    GL (Idx (k + k)) K :=
  ⟨xM k b c d,
    fromBlocks (diagonal (sgn k)) 0 0 (fromBlocks (diagonal (sgn k)) 0 0 (-Rm b c d)),
    xM_mul_inv hd hdd, inv_mul_xM hd hdd⟩

/-- The element `y`. -/
@[expose] def yG (k : ℕ) (b : K) : GL (Idx (k + k)) K := ⟨yM k b, yM k b, yM_sq, yM_sq⟩

/-- The correcting reflection. -/
@[expose] def cG (k : ℕ) (j : Fin (k + k)) : GL (Idx (k + k)) K :=
  ⟨cM k j, cM k j, cM_sq j, cM_sq j⟩

theorem coe_xG (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) :
    ((xG k hd hdd : GL (Idx (k + k)) K) : Matrix (Idx (k + k)) (Idx (k + k)) K) = xM k b c d := rfl

theorem coe_yG : ((yG k b : GL (Idx (k + k)) K) : Matrix (Idx (k + k)) (Idx (k + k)) K) = yM k b :=
  rfl

theorem coe_cG (j : Fin (k + k)) :
    ((cG k j : GL (Idx (k + k)) K) : Matrix (Idx (k + k)) (Idx (k + k)) K) = cM k j := rfl

theorem yG_inv : (yG k b : GL (Idx (k + k)) K)⁻¹ = yG k b := rfl
theorem cG_inv (j : Fin (k + k)) : (cG k j : GL (Idx (k + k)) K)⁻¹ = cG k j := rfl

theorem xG_mem (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) :
    xG k hd hdd ∈ IsoG (Q (k + k) K b c) := fun v => Q_xM hd hdd v
theorem yG_mem : (yG k b : GL (Idx (k + k)) K) ∈ IsoG (Q (k + k) K b c) := fun v => Q_yM v
theorem cG_mem (j : Fin (k + k)) : (cG k j : GL (Idx (k + k)) K) ∈ IsoG (Q (k + k) K b c) :=
  fun v => Q_cM j v

/-- `y x y⁻¹ = -x`. -/
theorem yxy (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) :
    (yG k b : GL (Idx (k + k)) K) * xG k hd hdd * (yG k b)⁻¹ = -(xG k hd hdd) := by
  refine Units.ext ?_
  rw [yG_inv]
  simp only [Units.val_mul, coe_yG, coe_xG, Units.val_neg]
  rw [yM_xM hd, neg_mul, mul_assoc, yM_sq, mul_one]

theorem xc (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) (j : Fin (k + k)) :
    xG k hd hdd * cG k j = (cG k j : GL (Idx (k + k)) K) * xG k hd hdd := by
  refine Units.ext ?_
  simp only [Units.val_mul, coe_xG, coe_cG]
  exact xM_cM_comm j

/-- `y' = y c` conjugates `x` to `-x`. -/
theorem y'xy' (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) (j : Fin (k + k)) :
    ((yG k b : GL (Idx (k + k)) K) * cG k j) * xG k hd hdd * ((yG k b) * cG k j)⁻¹ =
      -(xG k hd hdd) := by
  have hc : (cG k j : GL (Idx (k + k)) K) * xG k hd hdd * (cG k j)⁻¹ = xG k hd hdd := by
    rw [← xc hd hdd j, mul_inv_cancel_right]
  have e : ((yG k b : GL (Idx (k + k)) K) * cG k j) * xG k hd hdd * ((yG k b) * cG k j)⁻¹ =
      yG k b * (cG k j * xG k hd hdd * (cG k j)⁻¹) * (yG k b)⁻¹ := by group
  rw [e, hc, yxy hd hdd]

/-- `[x, y'] = -1`. -/
theorem comm_x_y' (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) (j : Fin (k + k)) :
    xG k hd hdd * ((yG k b : GL (Idx (k + k)) K) * cG k j) * (xG k hd hdd)⁻¹ *
      ((yG k b) * cG k j)⁻¹ = -1 := by
  have h := y'xy' (b := b) hd hdd j
  have hinv : ((yG k b : GL (Idx (k + k)) K) * cG k j) * (xG k hd hdd)⁻¹ *
      ((yG k b) * cG k j)⁻¹ = (-(xG k hd hdd))⁻¹ := by
    rw [← h]; group
  have hneg : (-(xG k hd hdd))⁻¹ = -((xG k hd hdd)⁻¹) := by
    apply inv_eq_of_mul_eq_one_right
    rw [neg_mul_neg, mul_inv_cancel]
  have e : xG k hd hdd * ((yG k b : GL (Idx (k + k)) K) * cG k j) * (xG k hd hdd)⁻¹ *
      ((yG k b) * cG k j)⁻¹ = xG k hd hdd * (((yG k b) * cG k j) * (xG k hd hdd)⁻¹ *
      ((yG k b) * cG k j)⁻¹) := by group
  rw [e, hinv, hneg, mul_neg, mul_inv_cancel]

end CFSG.LeanEval.Ore.OmegaMinus
