module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelDegen
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelTower
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelLevi

/-!
# SU₆(4) Siegel cell: the det-bit theorem (S5)

`good_conj`: every `A ≠ 1` in `SU₆(16)` (char 2, `σ x = x ^ 4`) has a unitary conjugate with an
invertible admissible Siegel block.  `siegel_detbit`: the decomposition `lowerG S₁ · levG M · upperG S₂`
with `det M = 1`, `M ∉ {ωI, ω²I}`, `M` not a transvection.  The pure `3 × 3` input is `GoodFlip σ`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [Finite K] [CharP K 2] (σ : K →+* K)

theorem good_conj (hσ : ∀ x, σ x = x ^ 4) (hσσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = 4 ^ 2) (hGF : GoodFlip σ) {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6)
    (hne : A ≠ 1) : GoodConj σ A := by
  have hq : 3 ≤ 4 := by norm_num
  have hN : ∀ s : K, σ s = s → ∃ a, a * σ a = s :=
    CFSG.LeanEval.Ore.SU3.norm_surj σ hσ hK hq
  obtain ⟨c₀, hc₀, hu⟩ := siegel_blkA_unit σ hσ hσσ hK hq hA
  refine GoodConj.of_conj hc₀ ?_
  set A₀ := c₀ * A * c₀⁻¹ with hA₀
  have hA₀S : A₀ ∈ SUn σ 6 := Un_normalizes_SUn σ 6 hc₀ hA
  have hA₀ne : A₀ ≠ 1 := by
    intro h; apply hne
    have : A = c₀⁻¹ * A₀ * c₀ := by rw [hA₀]; group
    rw [this, h]; group
  by_cases hC : blkC (A₀ : Matrix (Fin 6) (Fin 6) K) ≠ 0
  · exact upper_stage hσσ hN hGF hA₀S hu hC
  · push Not at hC
    by_cases hB : blkB (A₀ : Matrix (Fin 6) (Fin 6) K) ≠ 0
    · exact lower_stage hσσ hN hGF hA₀S hu hB
    · push Not at hB
      by_cases hok : OKcore (blkA (A₀ : Matrix (Fin 6) (Fin 6) K))
      · exact GoodConj.of_okcore hok
      · obtain ⟨T, hT, hC1, hA1⟩ := levi_stage hσσ hσ hA₀S hA₀ne hB hC
        have hmem : lowerG T * A₀ * (lowerG T)⁻¹ ∈ SUn σ 6 :=
          Un_normalizes_SUn σ 6 (lowerG_mem_Un σ hT) hA₀S
        refine GoodConj.of_conj (lowerG_mem_Un σ hT) (upper_stage hσσ hN hGF hmem ?_ hC1)
        rw [hA1]; exact hu

/-- **Siegel det bit.** -/
theorem siegel_detbit (hσ : ∀ x, σ x = x ^ 4) (hσσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = 4 ^ 2) (hGF : GoodFlip σ) {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6)
    (hne : A ≠ 1) :
    ∃ c ∈ Un σ 6, ∃ (S₁ S₂ : Matrix (Fin 3) (Fin 3) K) (_ : HermM σ S₁) (_ : HermM σ S₂)
      (M : GL (Fin 3) K), OKcore (M : Matrix (Fin 3) (Fin 3) K) ∧
      c * A * c⁻¹ = lowerG S₁ * levG σ M * upperG S₂ := by
  obtain ⟨c, hc, hu, hok⟩ := good_conj σ hσ hσσ hK hGF hA hne
  obtain ⟨S₁, S₂, h₁, h₂, hdec, -, -⟩ := cell_of_blockinv σ
    ((Un σ 6).mul_mem ((Un σ 6).mul_mem hc hA.1) ((Un σ 6).inv_mem hc)) hu
  refine ⟨c, hc, S₁, S₂, h₁, h₂, hu.unit, ?_, hdec⟩
  rw [hu.unit_spec]; exact hok

end CFSG.LeanEval.Ore.SUn
