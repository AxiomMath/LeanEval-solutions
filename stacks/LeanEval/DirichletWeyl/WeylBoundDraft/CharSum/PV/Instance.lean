module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.Main
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.Concrete
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Cohomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# PV: the Leray/excision input for the Kummer sheaf (BLUEPRINT-CS-L1.md §5)

`exists_pvInput` packages everything sheaf-theoretic that `kummer_vanishing` needs: a `PVInput` over `ℚ_ℓ`
whose `A i` is `H^i_c(X'_k̄, ℱ_ρ)` and which satisfies the five `PVVanishing` fields.  It is sorried here and
split into the leaves–(Leray), (instantiation), (`B_zero`), (`B_neg`, `B_high`,
`Z_pos`), (`C_two`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Sheaf

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- **PV input** for the Kummer sheaf `ℱ_ρ` of the Petrow–Young tuple: full-`T'` Leray for
`π : X' → T'`, excision for `U_g ⊆ T'`, and the five vanishing leaves (see module docstring). -/
theorem exists_pvInput (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (ι : ℚ_[ℓ] →+* ℂ)
    (ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y) :
    ∃ P : DirichletWeylBound.CharSum.PV.PVInput.{0, 1, 1, 1, 1} ℚ_[ℓ],
      (∀ i, Nonempty (cohH ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] P.A i)) ∧
        DirichletWeylBound.CharSum.PV.PVVanishing P :=
  exists_pvInput_concrete (p := p) (ℓ := ℓ) (ρ := ρ) (hρ := hρ) hp χ ψ hχ hψ ι hdiv hpow hFrob hℓ

end DirichletWeylBound.CharSum.Sheaf
