module

public import LeanEval.Ore.Lie.PSp.SiegelRepair

/-!
# `sp_siegel_bigcell` (input (a) of `ore_PSp_smallField`)

Extraction (`sp_siegel_extract`, sorry-free) + repair (`siegel_repair`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- **(a)** Siegel big cell with a good Levi part. -/
theorem sp_siegel_bigcell (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1) :
    SiegelCell n K g := by
  have hne : (((⟨g, hg⟩ : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ≠ -1 := by
    intro h
    apply hgZ
    refine ⟨-1, Units.ext ?_⟩
    have h' : (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = -1 := h
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one]
    rw [h']
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  obtain ⟨k, C, B, A, L, U, hC, hB, hLt, hLd, hUt, hUd, hA, hdet, hform⟩ :=
    sp_siegel_extract n K ⟨g, hg⟩ hne
  have hform' : (((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) =
      (spLow C * spLev A * spUp B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := hform
  have hD : SiegelData g C B A := ⟨hC, hB, hdet, ⟨L, U, hLt, hLd, hUt, hUd, hA⟩, k, hform'⟩
  by_cases hgood : SiegelServable n K (A : Matrix (Fin n) (Fin n) K)
  · refine ⟨k, k.2, 1, Or.inl rfl, C, B, A, hC, hB, hdet, hgood, ?_⟩
    rw [one_smul]
    exact hform'
  · exact siegel_repair hn g hg hgZ h2 h3 C B A hD hgood

end CFSG.LeanEval.Ore
