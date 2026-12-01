module

public import LeanEval.Ore.Lie.PSU.Small.Cell20

/-!
# Block LDU in `SU_{m+m}(σ)` as group elements (S-P1 consumer, even `n`)

`g ∈ SUn` with invertible `W′`-block equals `x · levElt l · z`, `x ∈ radU`, `z ∈ radV`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- group element with prescribed block matrix and inverse -/
@[expose] def glOfBlk (m : ℕ) (M Mi : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) (h1 : M * Mi = 1)
    (h2 : Mi * M = 1) : GL (Fin (m + m)) K :=
  ⟨(rr K m).symm M, (rr K m).symm Mi, by rw [← map_mul, h1, map_one],
    by rw [← map_mul, h2, map_one]⟩

theorem rr_glOfBlk (M Mi : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) (h1 : M * Mi = 1)
    (h2 : Mi * M = 1) :
    rr K m ((glOfBlk m M Mi h1 h2 : GL (Fin (m + m)) K) :
      Matrix (Fin (m + m)) (Fin (m + m)) K) = M := by
  simp [glOfBlk]

theorem ldu_even (hσ : ∀ x, σ (σ x) = x) (g : GL (Fin (m + m)) K) (hg : g ∈ SUn σ (m + m))
    (hD : IsUnit (toBlocks₂₂ (rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K)))) :
    ∃ x ∈ radU σ m, ∃ z ∈ radV σ m, ∃ l : GL (Fin m) K, g = x * levElt σ m l * z ∧
      (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det := by
  obtain ⟨A, B, C, D, hgb⟩ : ∃ A B C D,
      rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hg' := (mem_Un_iff g).1 hg.1
  rw [hgb] at hg' hD
  simp only [toBlocks_fromBlocks₂₂] at hD
  obtain ⟨X, Y, S, Di, h1, h2, F5, F1, F2, F4, F3, F6⟩ :=
    ldu_block (Jm K m) hσ (adjM_Jm m) (Jm_mul_Jm m) A B C D hD hg'
  have j := Jm_mul_Jm (K := K) m
  set l : GL (Fin m) K := F6.unit with hl
  have hlS : (l : Matrix (Fin m) (Fin m) K) = S := IsUnit.unit_spec F6
  have hSinv : S * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← hlS, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hDeq : D = Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m := by
    have e1 : (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Di = 1 := by
      rw [F5]
      calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * adjM σ S) *
            Jm K m := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j,
                Matrix.one_mul]
        _ = 1 := by rw [← adjM_mul, hSinv, adjM_one, Matrix.mul_one, j]
    calc D = ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Di) * D := by
          rw [e1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  let ux : GL (Fin (m + m)) K := glOfBlk m (fromBlocks 1 X 0 1) (fromBlocks 1 (-X) 0 1)
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
  let uz : GL (Fin (m + m)) K := glOfBlk m (fromBlocks 1 0 Y 1) (fromBlocks 1 0 (-Y) 1)
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
  have hux : ux ∈ radU σ m := ⟨X, F2, rr_glOfBlk _ _ _ _⟩
  have huz : uz ∈ radV σ m := ⟨Y, F4, rr_glOfBlk _ _ _ _⟩
  have hgeq : g = ux * levElt σ m l * uz := by
    apply Units.ext
    apply (rr K m).injective
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hgb, rr_levElt, levBlk,
      rr_glOfBlk, rr_glOfBlk, hlS, ← hDeq]
    exact F1
  refine ⟨ux, hux, uz, huz, l, hgeq, ?_⟩
  have hlev : levElt σ m l ∈ SUn σ (m + m) := by
    have : levElt σ m l = ux⁻¹ * g * uz⁻¹ := by rw [hgeq]; group
    rw [this]
    exact (SUn σ (m + m)).mul_mem ((SUn σ (m + m)).mul_mem ((SUn σ (m + m)).inv_mem
      (radU_le_SUn hσ hux)) hg) ((SUn σ (m + m)).inv_mem (radV_le_SUn hσ huz))
  exact (levElt_mem_SUn_iff hσ l).1 hlev

end CFSG.LeanEval.Ore.SUn.Cell
