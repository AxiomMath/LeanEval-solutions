module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Unit weight along all `ℚ_ℓ`-conjugates

Stacks' `weightBound` / `WeilIICurveBound` for the `ℚ_ℓ`-sheaf `Res_b 𝓛_θ` need unit weight of
`θ(F)` along *every* embedding `ι'' : E → ℂ` extending `ι'|ℚ_ℓ` (the roots of the `ℚ_ℓ`-charpoly of
`Res_b θ(F)`).  `IsUnitAtConj` is that predicate.  It is discharged in the consumer by
`weight_of_pure` applied to each such `ι''`: its proof is exactly the charpoly argument (the
`ι''`-images of the two characters are roots of the `ℚ_ℓ`-rational charpoly of `σ(F^k)`, hence
`k`-th powers of roots of `charpoly σ(F)`, which all have the pure absolute value).
-/

@[expose] public noncomputable section

namespace DirichletWeylBound.CharSum.NoStableLine

/-- `a ∈ E` has absolute value one along every embedding `E → ℂ` extending `ι'|ℚ_ℓ`. -/
def IsUnitAtConj (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E] (ι' : E →+* ℂ)
    (a : E) : Prop :=
  ∀ ι'' : E →+* ℂ, (∀ q : ℚ_[ℓ], ι'' (algebraMap ℚ_[ℓ] E q) = ι' (algebraMap ℚ_[ℓ] E q)) →
    ‖ι'' a‖ = 1

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E] {ι' : E →+* ℂ} {a : E}

theorem IsUnitAtConj.norm_eq (h : IsUnitAtConj ℓ ι' a) : ‖ι' a‖ = 1 := h ι' fun _ => rfl

/-- A character `θ` of a subgroup `H` is *swap-inverted* if conjugation by any element outside `H`
inverts it: `θ(g h g⁻¹) = θ(h)⁻¹` for `g ∉ H` (for `H` of index two: `θ^φ = θ⁻¹`, where
`Ind_H^G θ = θ ⊕ θ^φ`). Vacuous when `H = ⊤`. -/
def SwapInv {G : Type*} [Group G] {E : Type*} [Field E] (H : Subgroup G) (θ : H →* Eˣ) : Prop :=
  ∀ (g h : G) (_ : g ∉ H) (hh : h ∈ H) (hh' : g * h * g⁻¹ ∈ H),
    θ ⟨g * h * g⁻¹, hh'⟩ = (θ ⟨h, hh⟩)⁻¹

end DirichletWeylBound.CharSum.NoStableLine
