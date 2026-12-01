module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Cohomology
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.Instance

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-SHEAF (S5): vanishing of `H^i_c(X'_k̄, ℱ_ρ)` for `i ≠ 2` for the Petrow–Young tuple

The decomposition of this single sorried node is the L1 spike (task, `BLUEPRINT-CS-L1.md`):
the lisse rank-2 sheaf `G = R¹π_!` on the `r`-line, `H^0_c = H^4_c = 0` (non-trivial characters,
`X'` affine of dimension 2), `H^1_c = H^3_c = 0` by duality / Leray with the `ψ`-twist.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Sheaf

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- **(S5) Vanishing** (Petrow–Young, via the fibration `(r, w) ↦ r` and the rank-2 sheaf `R¹π_!`;
BLUEPRINT-CS-L1.md): for `χ, ψ ≠ 1`, `p ≠ 2`, and any continuous rank-one `ρ` of `π₁(X')` whose
Frobenius values at all closed points are those of the Kummer tuple `pyTuple χ ψ`
(`ψ(r) χ(1-r) χ(w) χ̄(w-1) χ̄(rw-1)`), `H^i_c(X'_k̄, ℱ_ρ) = 0` for `i ≠ 2`.  (Such a `ρ` is unique
by
Chebotarev, so the statement does not depend on the choice.) -/
theorem kummer_vanishing (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (ι : ℚ_[ℓ] →+* ℂ)
    (ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ) (hdiv : p - 1 ∣ ℓ - 1)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (hFrob : ∀ y : closedPoints (arrangementScheme (ZMod p)),
      ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
        frobValue (Assembly.pyTuple χ ψ) y)
    (i : ℤ) (hi : i ≠ 2) : Subsingleton (cohH ℓ ρ hρ i) := by
  obtain ⟨P, hP, hV⟩ := exists_pvInput hp χ ψ hχ hψ ℓ hℓ ι ρ hρ hdiv hpow hFrob
  obtain ⟨e⟩ := hP i
  have := DirichletWeylBound.CharSum.PV.pv_vanishing hV i hi
  exact e.toEquiv.subsingleton

end DirichletWeylBound.CharSum.Sheaf
