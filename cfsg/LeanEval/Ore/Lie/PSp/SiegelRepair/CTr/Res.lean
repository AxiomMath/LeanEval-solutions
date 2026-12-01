module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.OptK
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Rng
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Cnt

/-!
# `CTrans`, residual case: `ker C` meets no line off `K u`, and `C ≠ γ v vᵀ`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- Residual case of `repair_C_trans`: `C` is injective on a complement of `K u` and `C ≠ γ v vᵀ`.
Options X (isotropic `y`, `ctrans_optX`) apply except for small `n = 3` configurations. -/
theorem ctrans_res (hn : 4 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hex : (Nat.card K = 2 ∧ n ≤ 5) ∨ (Nat.card K = 3 ∧ n = 3))
    (u v : Fin n → K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1)
    (hker : ∀ w : Fin n → K, C *ᵥ w = 0 → ¬ Mn u w) (hrng : ∃ ζ : Fin n → K, Mn v (C *ᵥ ζ)) :
    SiegelCell n K g := by
  have hq : Nat.card K = 2 := by
    rcases hex with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hn3 : Nat.card K = 3 → n = 3 := fun h => by omega
  obtain ⟨y, hiso, huy, hvy⟩ := exists_iso_y_q2 hq hn hD.1 hu hv hker
  exact ctrans_optX hn3 g hg C B A hD u v hr y hiso huy hvy

end CFSG.LeanEval.Ore
