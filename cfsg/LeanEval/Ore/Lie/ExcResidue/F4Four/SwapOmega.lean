module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.Swap
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Omega

/-!
# F4(4): the canonical `ω = ṅ_{omegaWord}` swaps the radicals (piece (d), swap lemma)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue

/-- `omegaWord` negates the `α₃`-coordinate of every root -/
theorem omegaWord_nd : ∀ β, IsRoot Tag.F4 β →
    (wordImage Tag.F4 omegaWord β) nd4 = -(β nd4) := by
  intro β hβ
  have : ∀ γ ∈ rootFinset Tag.F4, (wordImage Tag.F4 omegaWord γ) nd4 = -(γ nd4) := by
    decide +kernel
  exact this β (mem_rootFinset.2 hβ)

variable {K : Type} [Field K] [CharP K 2]

/-- **Radical swap.** `ω U ω⁻¹ = U⁻` (⊆) for `ω = ṅ_{omegaWord}`. -/
theorem swap_omega_radical :
    ∀ y ∈ parabolicRadical Tag.F4 K J4,
      nWord Tag.F4 K omegaWord * y * (nWord Tag.F4 K omegaWord)⁻¹ ∈ oppRadical Tag.F4 K J4 :=
  swap_F4_radical omegaWord omegaWord_nd

/-- `ω U⁻ ω⁻¹ ⊆ U`. -/
theorem swap_omega_opp :
    ∀ y ∈ oppRadical Tag.F4 K J4,
      nWord Tag.F4 K omegaWord * y * (nWord Tag.F4 K omegaWord)⁻¹ ∈ parabolicRadical Tag.F4 K J4 :=
  swap_F4_opp omegaWord omegaWord_nd

end CFSG.LeanEval.Ore.ExcResidue.F4Four
