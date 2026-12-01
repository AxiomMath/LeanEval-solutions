module

public import LeanEval.Ore.Lie.GLFactor.Statements
public import LeanEval.Ore.Lie.PSp.SiegelBigCell
public import LeanEval.Ore.Lie.GLFactor.SiegelTransv
public import LeanEval.Ore.Lie.GLFactor.SiegelNT

/-!
# `glf_siegel_servable`: the form of the GLF-Siegel statement needed by `ore_PSp_smallField`

`A ∈ SL_n(K)` (`n ≥ 3`) that is `SiegelServable` equals `D C⁻¹` with `D ~ C` and `D`, `Dᵀ` Siegel-regular
(`SiegelRegular Dᵀ` is the condition `Dᵀ B D = B ⇒ B = 0` needed for the lower unipotent radical; it holds
whenever `D` has no eigenvalue pair `λ_i λ_j = 1`, so it is not an extra numerical condition).
Replaces `glf_siegel`, whose hypotheses (`A` not a transvection) are too strong: `SiegelServable`
only excludes transvections at `(q,n) ∈ {(2,≤5),(3,3)}`, and `-transvection` for `q = 3`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

theorem glf_siegel_servable (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K]
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hA : SiegelServable n K (A : Matrix (Fin n) (Fin n) K)) :
    ∃ D C : GL (Fin n) K, IsConj D C ∧ GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K) ∧
      GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K)ᵀ ∧
      (A : Matrix (Fin n) (Fin n) K) = D * C⁻¹ := by
  obtain ⟨hns, h2, h3⟩ := hA
  by_cases htr : ∃ (u v : Fin n → K), vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1
  · refine glf_siegel_transv n hn K ?_ A hns htr
    have hc : 1 < Nat.card K := Finite.one_lt_card
    have hnot : ¬ ((Nat.card K = 2 ∧ n ≤ 5) ∨ (Nat.card K = 3 ∧ n = 3)) := fun h => h2 h htr
    by_cases h4 : 4 ≤ Nat.card K
    · exact Or.inl h4
    · right
      have : Nat.card K = 2 ∨ Nat.card K = 3 := by omega
      rcases this with h | h
      · right; exact ⟨h, by by_contra hh; exact hnot (Or.inl ⟨h, by omega⟩)⟩
      · left; exact ⟨h, by by_contra hh; exact hnot (Or.inr ⟨h, by omega⟩)⟩
  · exact glf_siegel_nt n hn K A hns htr h3

end CFSG.LeanEval.Ore
