module

public import LeanEval.Ore.Lie.PSU.Small.Odd1

/-!
# Odd `n`: `LeviFactor` for `levEltO l 1` from Levi data with an arbitrary conjugator
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem sc_one_val : sc (((1 : Kˣ) : K)) = 1 := by simp [sc_one]

theorem leviFactorO_of_k (hσ : ∀ x, σ (σ x) = x) (a l : GL (Fin m) K) (k : GL (Fin (m + 1 + m)) K)
    (ha : (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det)
    (hk : k ∈ SUn σ (m + 1 + m))
    (hconj : k * (levEltO σ m a 1)⁻¹ * k⁻¹ = (levEltO σ m a 1)⁻¹ * levEltO σ m l 1)
    (hU1 : ∀ u : Matrix (Fin m) (Fin 1) K, (a : Matrix (Fin m) (Fin m) K) * u = u → u = 0)
    (hU2 : ∀ X : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * X * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X →
      X = 0)
    (hU3 : ∀ x : Matrix (Fin 1) (Fin m) K,
      x * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = x → x = 0)
    (hV1 : ∀ v : Matrix (Fin 1) (Fin m) K,
      v * (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = v → v = 0)
    (hV2 : ∀ Y : Matrix (Fin m) (Fin m) K,
      (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
        (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0)
    (hV3 : ∀ Y : Matrix (Fin m) (Fin 1) K,
      (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y = Y →
      Y = 0) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) := by
  have hd1 : ((1 : Kˣ) : K) * σ ((1 : Kˣ) : K) = 1 := by simp
  have hinv : (levEltO σ m a 1)⁻¹ = levEltO σ m a⁻¹ 1 := levEltO_inv_one a
  have hinv2 : (levEltO σ m a⁻¹ 1)⁻¹ = levEltO σ m a 1 := by rw [← levEltO_inv_one, inv_inv]
  have hb : (levEltO σ m a 1)⁻¹ * levEltO σ m l 1 = levEltO σ m (a⁻¹ * l) 1 := by
    have := levEltO_mul (σ := σ) a⁻¹ l 1 1
    rw [mul_one] at this
    rw [hinv, this]
  have hbinv : (levEltO σ m (a⁻¹ * l) 1)⁻¹ = levEltO σ m (a⁻¹ * l)⁻¹ 1 := levEltO_inv_one _
  have hbinv2 : (levEltO σ m (a⁻¹ * l)⁻¹ 1)⁻¹ = levEltO σ m (a⁻¹ * l) 1 := by
    rw [← levEltO_inv_one, inv_inv]
  refine ⟨levEltO σ m a 1, (levEltO_mem_SUn_iff hσ a 1 hd1).2 (by simpa using ha), k, hk, ?_, ?_,
    hconj, ?_, ?_⟩
  · intro x hx
    rw [hinv, ← hinv2]
    exact (levEltO_conj_U hσ a⁻¹ 1 hd1 x hx).1
  · intro z hz hzc
    obtain ⟨hzUn, u, X, hX⟩ := hz
    have h1 := (levEltO_conj_U hσ a 1 hd1 z ⟨hzUn, u, X, hX⟩).2 u X hX
    have hzz : levEltO σ m a 1 * z * (levEltO σ m a 1)⁻¹ = z := by
      rw [← hzc, mul_assoc, mul_inv_cancel, mul_one]
    rw [hzz, hX] at h1
    obtain ⟨h2, h3, -, -⟩ := Matrix.fromBlocks_inj.1 h1
    have hu1 : u = (a : Matrix (Fin m) (Fin m) K) * u := by
      have := (Matrix.fromBlocks_inj.1 h2).2.1
      simpa [sc_one] using this
    have hu0 : u = 0 := hU1 u hu1.symm
    obtain ⟨X1, x2, rfl⟩ : ∃ X1 x2, X = fromRows X1 x2 := ⟨_, _, (fromRows_toRows X).symm⟩
    rw [lamBlk, fB_fromRows, fromRows_mul'] at h3
    obtain ⟨h5, h6⟩ := Matrix.fromRows_inj h3
    have hX1 : X1 = 0 := hU2 X1 h5.symm
    have hx2 : x2 = 0 := hU3 x2 (by simpa [sc_one] using h6.symm)
    apply Units.ext
    apply (rrO K m).injective
    rw [hX, hX1, hx2, hu0, Units.val_one, map_one]
    have h0 : fromRows (0 : Matrix (Fin m) (Fin m) K) (0 : Matrix (Fin 1) (Fin m) K) = 0 := by
      ext (i | i) j <;> simp
    rw [h0, ← fromBlocks_one, ← fromBlocks_one]
  · intro x hx
    rw [hb, hbinv, ← hbinv2]
    exact (levEltO_conj_V hσ (a⁻¹ * l)⁻¹ 1 hd1 x hx).1
  · intro z hz hzc
    obtain ⟨hzUn, v, Y1, Y2, hX⟩ := hz
    rw [hb] at hzc
    have h1 := (levEltO_conj_V hσ (a⁻¹ * l) 1 hd1 z ⟨hzUn, v, Y1, Y2, hX⟩).2 v Y1 Y2 hX
    have hzz : levEltO σ m (a⁻¹ * l) 1 * z * (levEltO σ m (a⁻¹ * l) 1)⁻¹ = z := by
      rw [← hzc, mul_assoc, mul_inv_cancel, mul_one]
    rw [hzz, hX] at h1
    obtain ⟨h2, -, h3, -⟩ := Matrix.fromBlocks_inj.1 (show
      fromBlocks (fromBlocks 1 0 v 1) 0 (fromCols Y1 Y2) 1 = _ from h1)
    have hv := (Matrix.fromBlocks_inj.1 h2).2.2.1
    obtain ⟨hY1, hY2⟩ := Matrix.fromCols_inj h3
    have hv0 : v = 0 := hV1 v (by simpa [sc_one] using hv.symm)
    have hY10 : Y1 = 0 := hV2 Y1 hY1.symm
    have hY20 : Y2 = 0 := hV3 Y2 (by simpa [sc_one] using hY2.symm)
    apply Units.ext
    apply (rrO K m).injective
    rw [hX, hv0, hY10, hY20, Units.val_one, map_one, lowB_one]

end CFSG.LeanEval.Ore.SUn.Cell
