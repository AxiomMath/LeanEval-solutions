module

public import LeanEval.AbsoluteProfiniteRigidity.Correspondence
public import LeanEval.AbsoluteProfiniteRigidity.D2.Main
public import LeanEval.AbsoluteProfiniteRigidity.D1.Main

/-!
# The core of Bridson–McReynolds–Reid–Spitler (nodes D1, D2)

Both nodes are CFSG-free: they take a *topological* isomorphism of profinite completions.

Main results: `exists_notVirtuallySolvable_hom` (D1, BMRS §§4–6) and
`surjective_of_notVirtuallySolvable` (D2, BMRS §7). These are thin wrappers around the
developments in `Submission/D1` and `Submission/D2`.
Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. of Math. 192 (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

open Group

/-- D1 (§§4–6, Theorem 4.8, Theorem 6.1, Example 4.12): a Zariski-dense representation
`Δ → PSL(2, ℤ[ω])`. -/
theorem exists_notVirtuallySolvable_hom (Δ : Type) [Group Δ] [FG Δ] [ResiduallyFinite Δ]
    (e : profiniteCompletion Δ ≃ₜ* profiniteCompletion Γ) :
    ∃ ρ : Δ →* Γ, NotVirtuallySolvable ρ.range :=
  D1.exists_notVirtuallySolvable_hom Δ e

/-- D2 (§7): such a representation is onto. -/
theorem surjective_of_notVirtuallySolvable (Δ : Type) [Group Δ] [FG Δ] [ResiduallyFinite Δ]
    (e : profiniteCompletion Δ ≃ₜ* profiniteCompletion Γ) (ρ : Δ →* Γ)
    (hρ : NotVirtuallySolvable ρ.range) : Function.Surjective ρ :=
  D2.surjective_of_notVirtuallySolvable' Δ e ρ hρ

end AbsoluteProfiniteRigidity.Submission
