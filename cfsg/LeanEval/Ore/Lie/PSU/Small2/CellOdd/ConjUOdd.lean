module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Help
public import LeanEval.Ore.Lie.PSU.Small.Cell30

/-!
# Conjugating `x · lev(l,d) · z` by a Heisenberg element of `radUO` (odd `n`, leaf (II))

If `c ∈ radUO` has parameters `(u, X1, X2)` and `z` has lower block `(Y1 | Y2)`, then the `W'`-corner
of `c g c⁻¹` is `Dm · (1 + Y1(−X1 + uX2) + Y2(−X2))`.  We re-apply `ldu_odd`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the corner `Dm(l) = J (l†)⁻¹ J` -/
@[expose] def Dm (σ : K →+* K) (l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m

theorem Dm_unit (l : GL (Fin m) K) : IsUnit (Dm σ l) := by
  have j := Jm_mul_Jm (K := K) m
  have a1 : adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      adjM σ (l : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjM_one]
  have a2 : adjM σ (l : Matrix (Fin m) (Fin m) K) *
      adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, adjM_one]
  refine ⟨⟨Dm σ l, Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m, ?_, ?_⟩, rfl⟩
  · unfold Dm
    calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            adjM σ (l : Matrix (Fin m) (Fin m) K)) * Jm K m := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
      _ = 1 := by rw [a1, Matrix.mul_one, j]
  · unfold Dm
    calc _ = Jm K m * (adjM σ (l : Matrix (Fin m) (Fin m) K) *
            adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) * Jm K m := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
      _ = 1 := by rw [a2, Matrix.mul_one, j]

theorem lowB_fromCols {v v' : Matrix (Fin 1) (Fin m) K} {Y1 Y1' : Matrix (Fin m) (Fin m) K}
    {Y2 Y2' : Matrix (Fin m) (Fin 1) K} (h : lowB m v Y1 Y2 = lowB m v' Y1' Y2') :
    fromCols Y1 Y2 = fromCols Y1' Y2' := by
  have := (fromBlocks_inj.1 h).2.2.1
  exact this

/-- **Heisenberg conjugation, odd.** -/
theorem conjU_odd (hσ : ∀ x, σ (σ x) = x) {x z : GL (Fin (m + 1 + m)) K} (hx : x ∈ radUO σ m)
    (hz : z ∈ radVO σ m) {v : Matrix (Fin 1) (Fin m) K} {Y1 : Matrix (Fin m) (Fin m) K}
    {Y2 : Matrix (Fin m) (Fin 1) K}
    (hzY : rrO K m (z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = lowB m v Y1 Y2)
    (l : GL (Fin m) K) (d : Kˣ)
    (hg : x * levEltO σ m l d * z ∈ SUn σ (m + 1 + m))
    {u : Matrix (Fin m) (Fin 1) K} {X1 : Matrix (Fin m) (Fin m) K} {X2 : Matrix (Fin 1) (Fin m) K}
    (hX2 : X2 = -(adjM σ u * Jm K m))
    (hX1 : Jm K m * X1 + adjM σ (Jm K m * X1) + (Jm K m * u) * adjM σ (Jm K m * u) = 0)
    (hunit : IsUnit (1 + (Y1 * (-X1 + u * X2) + Y2 * (-X2)))) :
    ∃ c ∈ radUO σ m, ∃ x' ∈ radUO σ m, ∃ z' ∈ radVO σ m, ∃ (l' : GL (Fin m) K) (d' : Kˣ),
      (d' : K) * σ d' = 1 ∧
      (l' : Matrix (Fin m) (Fin m) K).det * d' = σ (l' : Matrix (Fin m) (Fin m) K).det ∧
      c * (x * levEltO σ m l d * z) * c⁻¹ = x' * levEltO σ m l' d' * z' ∧
      Dm σ l' = Dm σ l * (1 + (Y1 * (-X1 + u * X2) + Y2 * (-X2))) := by
  obtain ⟨c, hc, hcr, hcir⟩ := exists_radUO hσ u X1 X2 hX2 hX1
  obtain ⟨A, B, Y1', Y2', hblk, v', hzY'⟩ := ldu_blocks hx hz l d
  have hYY : fromCols Y1' Y2' = fromCols Y1 Y2 := lowB_fromCols (hzY'.symm.trans hzY)
  have hcS : c ∈ SUn σ (m + 1 + m) := radUO_le_SUn hc
  have hg' : c * (x * levEltO σ m l d * z) * c⁻¹ ∈ SUn σ (m + 1 + m) :=
    (SUn σ _).mul_mem ((SUn σ _).mul_mem hcS hg) ((SUn σ _).inv_mem hcS)
  have hcorner : toBlocks₂₂ (rrO K m ((c * (x * levEltO σ m l d * z) * c⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) =
      Dm σ l * (1 + (Y1 * (-X1 + u * X2) + Y2 * (-X2))) := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hcr, hcir, hblk, hYY]
    rw [corner_upB]
    show Dm σ l + Dm σ l * fromCols Y1 Y2 * fromRows (-X1 + u * X2) (-X2) = _
    rw [Matrix.mul_assoc, fromCols_mul_fromRows'']
    simp only [Matrix.mul_add, Matrix.mul_one]
  have hD : IsUnit (toBlocks₂₂ (rrO K m ((c * (x * levEltO σ m l d * z) * c⁻¹ :
      GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))) := by
    rw [hcorner]; exact (Dm_unit l).mul hunit
  obtain ⟨x', hx', z', hz', l', d', hd', heq, hdet'⟩ := ldu_odd hσ _ hg' hD
  refine ⟨c, hc, x', hx', z', hz', l', d', hd', hdet', heq, ?_⟩
  obtain ⟨A', B', Y1'', Y2'', hblk', -⟩ := ldu_blocks hx' hz' l' d'
  have := congrArg (fun M : GL (Fin (m + 1 + m)) K => toBlocks₂₂ (rrO K m (M : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))) heq
  rw [hblk', toBlocks_fromBlocks₂₂, hcorner] at this
  exact this.symm

end CFSG.LeanEval.Ore.SUn.Cell
