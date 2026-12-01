module

public import LeanEval.Ore.Lie.TwistedE6.G.Node1CovR
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeGauss
public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Fpf
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfAB

/-!
# ²E₆(3): sorried inputs of `twistedE6_three` (to be replaced by their provers)

* `three_cov1` (4413d43a): `ThreeCov1`, the cores `ℓ ∈ ρ(SL₂(F₃))`, from `threeCov1_of` and the stub `cov1_fpf` (`Cov1Fpf.lean`, 224d8883);
* `three_fpf_A`, `three_fpf_B` (T2-F, `-2e6-three-fpf`): fixed-point-freeness of the two sources on `NegRadN (nf 1) 1`;
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- **`ThreeCov1` (stub, 4413d43a):** the pure-`A₁` cores, by G-fusion. -/
theorem three_cov1 (hk : Nat.card k = 3 ^ 2) (hFr : ∀ c, θ c = c ^ 3) : ThreeCov1 hθ := by
  have hfix : Nat.card (fixedFieldE6 θ) = 3 := card_eqLocusField_eq (by norm_num) hk hFr
  exact threeCov1_of hθ (by simpa using hk) hfix _ _ (cov1_fpf hθ hk hFr hfix)

/-- **fpf of source A (T2-F).** -/
theorem three_fpf_A (hk : Nat.card k = 3 ^ 2) (hFr : ∀ c, θ c = c ^ 3) (α : k) (hα : α ^ 2 = α + 1) :
    ∀ z ∈ NegRadN k θ (nf 1) 1,
      Node1Pi hθ (srcC1A, srcC3A α) * z = z * Node1Pi hθ (srcC1A, srcC3A α) → z = 1 :=
  three_fpf_A_proof hθ hk hFr α hα

/-- **fpf of source B (T2-F).** -/
theorem three_fpf_B (hk : Nat.card k = 3 ^ 2) (hFr : ∀ c, θ c = c ^ 3) (α : k) (hα : α ^ 2 = α + 1) :
    ∀ z ∈ NegRadN k θ (nf 1) 1,
      Node1Pi hθ (srcC1B, srcC3B α) * z = z * Node1Pi hθ (srcC1B, srcC3B α) → z = 1 :=
  three_fpf_B_proof hθ hk hFr α hα

end CFSG.LeanEval.Ore.TwistedE6Core
