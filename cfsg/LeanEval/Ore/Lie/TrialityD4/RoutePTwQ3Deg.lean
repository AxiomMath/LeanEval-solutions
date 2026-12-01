module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Bit
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3FuseMain

/-!
# ³D₄(3): the degenerate-core data (W2 `bfb21a55`, with `omega_exists` by 545075cb)

`deg_witness`: cover data `CoverDatum hσ (-1)` and `CoverDatum hσ (u(1))` by `ω`-fusion
(`ω = (n_a n_b)³`, `n = ω` resp. `ρ₁(P) ω`; `c₀, d₀` outer elements `cM`, fpf by `q3_fpf` via
`Q3FpfM` for the four explicit `F₃`-matrices), see `RoutePTwQ3FuseMain.lean` (`W1`, `W2`) and
`numerics/exc-residue/rg3/WITNESS.md` (branch agents/bfb21a55…).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

theorem deg_witness : DegHyp := by
  intro K _ _ σ hσ hq3 hFr hcard
  exact ⟨W1 hσ hq3 hFr hcard, W2 hσ hq3 hFr hcard⟩

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
