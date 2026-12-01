module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Main

set_option maxSynthPendingDepth 3

/-!
# Definitions for Néron specialisation over an open subset of `ℙᵐ` (Ji, arXiv 2107.12962, Lemma 3.8)

`KLOS.Neron.neron_specialization` is the torsion-kernel form of Néron's theorem for a family of
curves over an open `U ⊊ ℙ¹_k`, `k` finitely generated over `ℚ`.  Ji's proof of the injectivity of
`Cl(X) → Cl(Y)` needs it over `U ⊊ ℙᵐ`, `m = n - 1 ≥ 1`.

Statement (`KLOS.Ji.neron_specialization_Pn`): *for every nonempty open `W ⊆ U` there is a rational
point `u ∈ W(k)` with `ker (Pic T → Pic T_u)` torsion.*  (Since the good points are then Zariski
dense, the hyperplanes of `ℙᵐ` through good points are Zariski dense in the dual space; this is what
the Lefschetz argument needs, via `Cl(X) ↪ Cl(Y)` for every `Y` containing a good fibre.)

Proof plan (induction on `m`; no relative Jacobians and no Chow trace):
* `m = 1`: `neron_specialization` (the good set is infinite, and a nonempty open of `ℙ¹` is cofinite).
* `m ≥ 2`: put `k₁ = k(x₁,…,x_{m-1})` (finitely generated over `ℚ`).  The generic fibre
  `T₁ → U₁ ⊆ 𝔸¹_{k₁} ⊆ ℙ¹_{k₁}` of `T → U` over `𝔸^{m-1}` satisfies the hypotheses of
  `neron_specialization` over `k₁`.  `Pic T → Pic T₁` has torsion kernel (vertical divisors over
  codimension-one points of `U` are `π^*` of divisors, torsion in `Pic U`, as fibres over them are
  irreducible).  Neron over `k₁` gives infinitely many `a ∈ U₁(k₁)`, i.e. rational hypersurfaces
  `Σ_a ⊆ U` birational to `𝔸^{m-1}`, with `Pic T₁ → Pic T_{Σ_a,η}` of torsion kernel; restrict to the
  open of `Σ_a ≅ open ⊆ ℙ^{m-1}` inside `W` and induct (`Pic T_Σ → Pic T_{Σ,η}` again torsion kernel).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron

universe u

namespace KLOS.Ji

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective `m`-space `ℙᵐ_k = Proj k[X₀,…,X_m]` (for `m = 1` this is `P1 k`). -/
abbrev Pn (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)

/-- The structure morphism `ℙᵐ_k ⟶ Spec k`. -/
def Pn.toSpec (k : Type u) [Field k] (m : ℕ) : Pn k m ⟶ Spec (.of k) :=
  KLOS.LeanEvalDefs.projToSpec
    (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {m : ℕ}

/-- Hypotheses of Néron's theorem over `U ⊊ ℙᵐ`. -/
structure SettingPn (k : Type u) [Field k] (m : ℕ) (U T : Scheme.{u}) (j : U ⟶ Pn k m)
    (π : T ⟶ U) : Prop where
  isOpenImmersion : IsOpenImmersion j
  nonempty : Nonempty U
  notSurjective : ¬ Function.Surjective j
  smooth : SmoothOfRelativeDimension 1 π
  projective : IsProjectiveMorphism π
  connected : GeomConnectedFibres π

end KLOS.Ji

end
