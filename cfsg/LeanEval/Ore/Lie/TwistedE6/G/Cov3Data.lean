module

public import LeanEval.Ore.Lie.TwistedE6.G.Node1CovR
public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Cov9Top
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2

/-!
# ²E₆(3): `Cov3 θ` from the kernel-checked witness tables

For each source `cA`, `cB` and each normal-form shape of a non-scalar `A ∈ SL₃(F₉)` a witness code `P` is
tabulated (`numerics/2e6/three_cov/gen.py`); `chunk3`/`chunk2` check `T = (P c P⁻¹)(Q e Q⁻¹)` with the
conjugator `Q` computed in the kernel.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

theorem cov3_of {k : Type} [Field k] [Finite k] {θ : k →+* k} (hk : Nat.card k = 9)
    (hFr : ∀ c, θ c = c ^ 3) : Cov3 θ := by
  obtain ⟨α, hα, h1, h2⟩ := sl3_cov_k θ hk hFr KeA KeB codA3 codA2 codB3 codB2
    chunkA3_all chunkA2_all chunkB3_all chunkB2_all
  exact ⟨α, hα, h1, h2⟩

end CFSG.LeanEval.Ore.TwistedE6Core
