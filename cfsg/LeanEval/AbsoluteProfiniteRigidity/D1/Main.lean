module

public import LeanEval.AbsoluteProfiniteRigidity.D1.GlobalCharacter
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.Realization
public import LeanEval.AbsoluteProfiniteRigidity.D1.Squares

/-!
# D1: assembly

Blueprint node D1. Main result: `exists_notVirtuallySolvable_hom`, giving `ρ : Δ → Γ` with not virtually solvable range from `Δ̂ ≃ₜ* Γ̂`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Sections 4–6 (proof of Theorem 7.1).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Group

/-- D1 assembly: a topological isomorphism of profinite completions `Δ̂ ≃ₜ* Γ̂` yields a homomorphism `ρ : Δ → Γ` whose range is not virtually solvable. -/
theorem exists_notVirtuallySolvable_hom (Δ : Type) [Group Δ] [FG Δ] [ResiduallyFinite Δ]
    (e : profiniteCompletion Δ ≃ₜ* profiniteCompletion Γ) :
    ∃ ρ : Δ →* Γ, NotVirtuallySolvable ρ.range := by
  obtain ⟨c, hc⟩ := exists_global_character e
  exact exists_hom_of_global_character (closure_squares_eq_top e) c fun v σ => by
    obtain ⟨τ, hτ⟩ := hc v σ
    exact ⟨Psi (Av v) e τ, nvs_Psi (Av v) e τ, hτ⟩

end AbsoluteProfiniteRigidity.Submission.D1
