module

public import LeanEval.Ore.Lie.PSU.Small.Cell21
public import LeanEval.Ore.Lie.PSU.Small.Cell20
public import LeanEval.Ore.Lie.PSU.Small.Assembly

/-!
# From GL-level Levi data to `LeviFactor` (even `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem levElt_mul (l1 l2 : GL (Fin m) K) :
    levElt σ m (l1 * l2) = levElt σ m l1 * levElt σ m l2 := by
  apply Units.ext
  apply (rr K m).injective
  rw [Units.val_mul, map_mul, rr_levElt, rr_levElt, rr_levElt]
  have j := Jm_mul_Jm (K := K) m
  simp only [levBlk, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Units.val_mul]
  congr 1
  rw [_root_.mul_inv_rev, Units.val_mul, adjM_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]

theorem levElt_one : levElt σ m (1 : GL (Fin m) K) = 1 := by
  apply Units.ext
  apply (rr K m).injective
  rw [rr_levElt, Units.val_one, map_one]
  have j := Jm_mul_Jm (K := K) m
  simp only [levBlk, inv_one, Units.val_one, adjM_one, Matrix.mul_one, j]
  exact fromBlocks_one

theorem levElt_inv (l : GL (Fin m) K) : levElt σ m l⁻¹ = (levElt σ m l)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← levElt_mul, inv_mul_cancel, levElt_one]


theorem leviFactor_of_data (hσ : ∀ x, σ (σ x) = x) (a l Q : GL (Fin m) K)
    (ha : (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det)
    (hQ : (Q : Matrix (Fin m) (Fin m) K).det = σ (Q : Matrix (Fin m) (Fin m) K).det)
    (hconj : Q * a⁻¹ * Q⁻¹ = a⁻¹ * l)
    (hU : ∀ X : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * X * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X →
      X = 0)
    (hV : ∀ Y : Matrix (Fin m) (Fin m) K,
      (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
        (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) := by
  have hinv : (levElt σ m a)⁻¹ = levElt σ m a⁻¹ := (levElt_inv a).symm
  have hinv2 : (levElt σ m a⁻¹)⁻¹ = levElt σ m a := by rw [← levElt_inv, inv_inv]
  have hb : (levElt σ m a)⁻¹ * levElt σ m l = levElt σ m (a⁻¹ * l) := by
    rw [hinv, levElt_mul]
  have hbinv : (levElt σ m (a⁻¹ * l))⁻¹ = levElt σ m (a⁻¹ * l)⁻¹ := (levElt_inv _).symm
  have hbinv2 : (levElt σ m (a⁻¹ * l)⁻¹)⁻¹ = levElt σ m (a⁻¹ * l) := by
    rw [← levElt_inv, inv_inv]
  refine ⟨levElt σ m a, (levElt_mem_SUn_iff hσ a).2 ha, levElt σ m Q,
    (levElt_mem_SUn_iff hσ Q).2 hQ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hinv, ← hinv2]
    exact (levElt_conj_U hσ a⁻¹ x hx).1
  · intro z hz hzc
    obtain ⟨X, hXs, hX⟩ := hz
    have h1 := (levElt_conj_U hσ a z ⟨X, hXs, hX⟩).2 X hX
    have hzz : levElt σ m a * z * (levElt σ m a)⁻¹ = z := by
      rw [← hzc, mul_assoc, mul_inv_cancel, mul_one]
    rw [hzz, hX] at h1
    have h2 := (Matrix.fromBlocks_inj.1 h1).2.1
    have hX0 := hU X (by rw [← h2])
    apply Units.ext
    apply (rr K m).injective
    rw [hX, hX0, Units.val_one, map_one, fromBlocks_one]
  · rw [hb, ← levElt_inv Q, hinv, ← levElt_mul, ← levElt_mul, hconj]
  · intro x hx
    rw [hb, hbinv, ← hbinv2]
    exact (levElt_conj_V hσ (a⁻¹ * l)⁻¹ x hx).1
  · intro z hz hzc
    obtain ⟨Y, hYs, hY⟩ := hz
    rw [hb] at hzc
    have h1 := (levElt_conj_V hσ (a⁻¹ * l) z ⟨Y, hYs, hY⟩).2 Y hY
    have hzz : levElt σ m (a⁻¹ * l) * z * (levElt σ m (a⁻¹ * l))⁻¹ = z := by
      rw [← hzc, mul_assoc, mul_inv_cancel, mul_one]
    rw [hzz, hY] at h1
    have h2 := (Matrix.fromBlocks_inj.1 h1).2.2.1
    have hY0 := hV Y (by rw [← h2])
    apply Units.ext
    apply (rr K m).injective
    rw [hY, hY0, Units.val_one, map_one, fromBlocks_one]

end CFSG.LeanEval.Ore.SUn.Cell
