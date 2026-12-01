module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.Odd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Stated

/-!
# `PSU_n(q)`, `n ≥ 6`: the corpus model (node `pw-lie-u`, helper `Models`)

Copy of `Width/SU/Stated.lean` (`equivStatedSU`, `uhEquivSU`, `uhoEquivSU`) with `PowWidthLE`.
`ι = Fin (n / 2)`.
-/

public section

namespace NikolovSegal.PowerWidth.UPow

open CFSG.Open CFSG.LieType.Universal.Unitary NikolovSegal.Quasisimple.Width.SU

theorem statedSU_pow {K : Type} [Field K] [Finite K] {p f n : ℕ} [Fact p.Prime]
    [CharP K p] (hK : Nat.card K = (p ^ f) ^ 2) (hn : 6 ≤ n) (q : ℕ)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin (n / 2)) K) q 32) :
    PowWidthLE (StatedSU n (p ^ f) K) q 1760 := by
  have hσ := CFSG.ClassicalGroups.Unitary.isUnitaryInvolution_unitaryInvolution (p := p) (f := f) hK
  obtain ⟨m, hm | hm⟩ : ∃ m, n = m + m ∨ n = m + 1 + m := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inl (by ring)⟩
    · exact ⟨k, Or.inr (by ring)⟩
  · subst hm
    have h2 : (m + m) / 2 = m := by omega
    rw [h2] at hSL
    have := UPow.UH_pow hσ (ι := Fin m) (by simp; omega) q hSL
    have h3 := PowWidthLE.of_mulEquiv (uhEquivSU _ m) this
    exact (PowWidthLE.of_mulEquiv (equivStatedSU hK (m + m)) h3).mono (by norm_num)
  · subst hm
    have h2 : (m + 1 + m) / 2 = m := by omega
    rw [h2] at hSL
    have := UPow.UHo_pow hσ (ι := Fin m) (by simp; omega) q hSL
    have h3 := PowWidthLE.of_mulEquiv (uhoEquivSU _ m) this
    exact PowWidthLE.of_mulEquiv (equivStatedSU hK (m + 1 + m)) h3

theorem statedProj_statedSU_pow {K : Type} [Field K] [Finite K] {p f n : ℕ} [Fact p.Prime]
    [CharP K p] (hK : Nat.card K = (p ^ f) ^ 2) (hn : 6 ≤ n) (q : ℕ)
    (hSL : PowWidthLE (Matrix.SpecialLinearGroup (Fin (n / 2)) K) q 32) :
    PowWidthLE (StatedProj (StatedSU n (p ^ f) K)) q 1760 :=
  PowWidthLE.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    (statedSU_pow hK hn q hSL)

end NikolovSegal.PowerWidth.UPow
