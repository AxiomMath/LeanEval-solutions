module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.AbstractBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The linear-algebraic interface `FrobeniusData` (moved out of `Assembly.lean` so that the
sheaf-theory files `CharSum/Sheaf/*` can produce it)
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CharSum.Assembly

open Module

variable {p : ℕ} [Fact p.Prime]

/-- **Frobenius data** for the pair `(χ, ψ)`: what the ℓ-adic cohomology `H^i_c(X'_{𝔽̄_p}, L')`
provides, stripped of all sheaf theory.  `E` plays the role of `ℚ_ℓ`, `ι : E → ℂ` a field embedding,
`V i = H^i_c`,
`F i` the geometric Frobenius over `𝔽_p` (invertible), supported in degrees `s`. -/
structure FrobeniusData (p : ℕ) [Fact p.Prime] (χ ψ : MulChar (ZMod p) ℂ) where
  /-- the coefficient field (`ℚ_ℓ`) -/
  E : Type
  [instField : Field E]
  /-- a field embedding into `ℂ` -/
  ι : E →+* ℂ
  /-- the cohomology groups `H^i_c` -/
  V : ℤ → Type
  [instAdd : ∀ i, AddCommGroup (V i)]
  [instMod : ∀ i, Module E (V i)]
  [instFin : ∀ i, FiniteDimensional E (V i)]
  /-- the degrees that occur (e.g. `[0, 4]`) -/
  s : Finset ℤ
  /-- the geometric Frobenius over `𝔽_p` -/
  F : ∀ i, V i ≃ₗ[E] V i
  /-- **trace formula** over every `𝔽_{p^n}` (with `Frob_{𝔽_{p^n}} = Frob^n`) -/
  trace_formula : ∀ n : ℕ, 1 ≤ n →
    ι (∑ i ∈ s, (-1 : E) ^ i * LinearMap.trace E (V i) (((F i : V i →ₗ[E] V i)) ^ n)) = liftedSum χ
        ψ n
  /-- **Weil II**: Frobenius eigenvalues on `H^i_c` have absolute value `≤ p^{i/2}` -/
  weights : ∀ i ∈ s, ∀ z : ℂ, (((F i : V i →ₗ[E] V i)).charpoly.map ι).IsRoot z → ‖z‖ ≤ (p : ℝ) ^
      ((i : ℝ) / 2)
  /-- **vanishing** (PV): `H^i_c = 0` for `i ≠ 2` -/
  vanishing : ∀ i ∈ s, i ≠ 2 → finrank E (V i) = 0

attribute [instance] FrobeniusData.instField FrobeniusData.instAdd FrobeniusData.instMod
  FrobeniusData.instFin

end DirichletWeylBound.CharSum.Assembly
