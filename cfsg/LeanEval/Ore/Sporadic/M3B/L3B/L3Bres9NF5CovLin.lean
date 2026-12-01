module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.H9Cert

/-!
# `pair_cover_data`: linear-algebra reduction for the `D = y1`, `e = 1` coverage tables

`pairCover_of_data` reduces the statement for all cocycles `(b3, b2)` to a finite table over
`c ∈ 𝔽₃^k` (`k = dim` of `B / (B ∩ im (S-1))`, `S = A D`), given the two matrix identities
`D = E₃ C + F₃ (S-1) + N₃ Q₁ + (D-1) Q₃` and `1 = E₂ C + F₂ (S-1) + (1+D) Q₂ + (1-A) Q₃`
(`N₃ = 1 + A + A²`).  `mfix_ne_eight_of_factor` is a rank certificate for `mfix T ≠ 8`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

theorem mfix_add_rank' (A : GL (Fin 12) (ZMod 3)) :
    mfix A + Matrix.rank ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 12 := by
  rw [mfix_eq_finrank_ker, Matrix.rank]
  have := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))
  simp at this
  rw [Matrix.toLin'_apply'] at *
  omega

/-- `mfix 1 = 12`. -/
theorem mfix_one'' : mfix (1 : GL (Fin 12) (ZMod 3)) = 12 := by
  have := mfix_add_rank' (1 : GL (Fin 12) (ZMod 3))
  simpa using this

/-- rank certificate: `X (T - 1) Y = 1₅` forces `rank (T-1) ≥ 5`, hence `mfix T ≠ 8`. -/
theorem mfix_ne_eight_of_factor (T : GL (Fin 12) (ZMod 3))
    (X : Matrix (Fin 5) (Fin 12) (ZMod 3)) (Y : Matrix (Fin 12) (Fin 5) (ZMod 3))
    (h : X * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Y = 1) : mfix T ≠ 8 := by
  have h1 := mfix_add_rank' T
  have h2 : Matrix.rank (X * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Y) ≤
      Matrix.rank ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [h, Matrix.rank_one] at h2
  simp at h2
  omega

section core

variable {n : ℕ}

private theorem sum_aux (a1 b1 c1 a2 b2 c2 : Fin 12 → ZMod 3) (h : c1 + c2 = 0) :
    a1 + b1 + c1 + (a2 + b2 + c2) = a1 + a2 + (b1 + b2) := by
  have : c2 = -c1 := eq_neg_of_add_eq_zero_right h
  subst this; abel

/-- abstract form of the reduction. -/
theorem lin_core {k : ℕ} (Cm : Matrix (Fin k) (Fin 12) (ZMod 3))
    (E3 E2 : Matrix (Fin 12) (Fin k) (ZMod 3))
    (F3 F2 Q1 Q2 Q3 D' N3 P2 Hc3 Hc2 Ns : Matrix (Fin 12) (Fin 12) (ZMod 3))
    (id3 : D' = E3 * Cm + F3 * Ns + N3 * Q1 + Hc3 * Q3)
    (id2 : (1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = E2 * Cm + F2 * Ns + P2 * Q2 + Hc2 * Q3)
    (b3 b2 : Fin 12 → ZMod 3) (h3 : b3 ᵥ* N3 = 0) (h2 : b2 ᵥ* P2 = 0)
    (hc : b3 ᵥ* Hc3 + b2 ᵥ* Hc2 = 0) :
    b3 ᵥ* D' + b2 = ((b3 ᵥ* E3 + b2 ᵥ* E2) ᵥ* Cm) + (b3 ᵥ* F3 + b2 ᵥ* F2) ᵥ* Ns := by
  have e3 : b3 ᵥ* D' = (b3 ᵥ* E3) ᵥ* Cm + (b3 ᵥ* F3) ᵥ* Ns + (b3 ᵥ* N3) ᵥ* Q1 +
      (b3 ᵥ* Hc3) ᵥ* Q3 := by
    rw [id3]; simp only [Matrix.vecMul_add, Matrix.vecMul_vecMul]
  have e2 : b2 = (b2 ᵥ* E2) ᵥ* Cm + (b2 ᵥ* F2) ᵥ* Ns + (b2 ᵥ* P2) ᵥ* Q2 +
      (b2 ᵥ* Hc2) ᵥ* Q3 := by
    calc b2 = b2 ᵥ* 1 := (Matrix.vecMul_one b2).symm
      _ = _ := by rw [id2]; simp only [Matrix.vecMul_add, Matrix.vecMul_vecMul]
  have hq : (b3 ᵥ* Hc3) ᵥ* Q3 + (b2 ᵥ* Hc2) ᵥ* Q3 = 0 := by
    rw [← Matrix.add_vecMul, hc]; simp
  calc b3 ᵥ* D' + b2
      = ((b3 ᵥ* E3) ᵥ* Cm + (b3 ᵥ* F3) ᵥ* Ns + (b3 ᵥ* N3) ᵥ* Q1 + (b3 ᵥ* Hc3) ᵥ* Q3) +
        ((b2 ᵥ* E2) ᵥ* Cm + (b2 ᵥ* F2) ᵥ* Ns + (b2 ᵥ* P2) ᵥ* Q2 + (b2 ᵥ* Hc2) ᵥ* Q3) :=
        congrArg₂ (· + ·) e3 e2
    _ = ((b3 ᵥ* E3) ᵥ* Cm + (b3 ᵥ* F3) ᵥ* Ns + (b3 ᵥ* Hc3) ᵥ* Q3) +
        ((b2 ᵥ* E2) ᵥ* Cm + (b2 ᵥ* F2) ᵥ* Ns + (b2 ᵥ* Hc2) ᵥ* Q3) := by
        rw [h3, h2]; simp only [Matrix.zero_vecMul, add_zero]
    _ = _ := by
        rw [Matrix.add_vecMul, Matrix.add_vecMul]
        exact sum_aux _ _ _ _ _ _ hq

end core

/-- **Reduction of `∀ (b3, b2)` to a finite table** (`e = 1`, `D² = 1`). -/
theorem pairCover_of_data {A D : GL (Fin 12) (ZMod 3)} {k : ℕ}
    (Cm : Matrix (Fin k) (Fin 12) (ZMod 3)) (E3 E2 : Matrix (Fin 12) (Fin k) (ZMod 3))
    (F3 F2 Q1 Q2 Q3 : Matrix (Fin 12) (Fin 12) (ZMod 3))
    (id3 : (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) = E3 * Cm +
      F3 * (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) +
      (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2)
        * Q1 + ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Q3)
    (id2 : (1 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = E2 * Cm +
      F2 * (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) +
      (1 + (D : Matrix (Fin 12) (Fin 12) (ZMod 3))) * Q2 +
      (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) * Q3)
    (htab : ∀ c : Fin k → ZMod 3, ∃ T : GL (Fin 12) (ZMod 3), T ∈ rhoH0.range ∧ T * T = 1 ∧
      T ≠ 1 ∧ mfix T ≠ 8 ∧ T * (A * D) = (A * D) * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 ∧
        (c ᵥ* Cm) ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
          v ᵥ* (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))
    (b3 b2 : Fin 12 → ZMod 3)
    (h3 : b3 ᵥ* (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) = 0)
    (h2 : b2 ᵥ* (1 + (D : Matrix (Fin 12) (Fin 12) (ZMod 3))) = 0)
    (hc : b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + b2 =
      b3 + b2 ᵥ* (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) :
    ∃ T : GL (Fin 12) (ZMod 3), T ∈ rhoH0.range ∧ T * T = 1 ∧ T ≠ 1 ∧ mfix T ≠ 8 ∧
      T * (A * D) = (A * D) * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 ∧
        (b2 + b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3))) ᵥ*
          ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
        v ᵥ* (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) := by
  obtain ⟨Ns, hNs⟩ : ∃ Ns : Matrix (Fin 12) (Fin 12) (ZMod 3),
      Ns = ((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 := ⟨_, rfl⟩
  rw [← hNs] at id3 id2 htab ⊢
  have hc' : b3 ᵥ* ((D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) +
      b2 ᵥ* (1 - (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_one]
    have : b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) - b3 + (b2 - b2 ᵥ* (A : Matrix _ _ _)) =
        (b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + b2) - (b3 + b2 ᵥ* (A : Matrix _ _ _)) := by
      abel
    rw [this, hc, sub_self]
  have key := (add_comm _ _).trans (lin_core Cm E3 E2 F3 F2 Q1 Q2 Q3 _ _ _ _ _ Ns id3 id2 b3 b2 h3 h2 hc')
  obtain ⟨T, hT, hT2, hT1, hTm, hTS, v, hv1, hv2⟩ := htab (b3 ᵥ* E3 + b2 ᵥ* E2)
  have hTN : (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * Ns = Ns * (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
    rw [hNs]
    have : (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * ((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
        ((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
      rw [← Units.val_mul, ← Units.val_mul, hTS]
    simp only [mul_sub, sub_mul, mul_one, one_mul, this]
  have hT2m : (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) = 1 := by
    rw [← Units.val_mul, hT2, Units.val_one]
  refine ⟨T, hT, hT2, hT1, hTm, hTS, v + (b3 ᵥ* F3 + b2 ᵥ* F2) ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1), ?_, ?_⟩
  · rw [Matrix.add_vecMul, hv1, Matrix.vecMul_vecMul]
    have : ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 := by
      have e : ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) =
          (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) * (T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 := by
        noncomm_ring
      rw [e, hT2m, sub_self]
    rw [this]; simp
  · rw [key, Matrix.add_vecMul, hv2]
    have : Ns * ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
        ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * Ns := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hTN]
    simp only [Matrix.add_vecMul, Matrix.vecMul_vecMul, mul_assoc, this]

end CFSG.LeanEval.Ore.M
