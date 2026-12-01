module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# The tangent linear system `{s ∈ Γ(X, L) : s_x ∈ 𝔪ₓ² Lₓ}` (Ji Lemma 2.13)

For a point `x` of a `k`-scheme `X` and an invertible `𝒪_X`-module `L`, `tanSub f L x` is the
`k`-subspace of sections whose germ at `x` lies in `𝔪ₓ² · Lₓ`, i.e. whose zero scheme is singular
at `x` (or contains `x` doubly).  It is the linear system `{u ∈ 𝔪ₓ²}` of Ji's proof of Lemma 2.13.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.Bertini

universe u

namespace KLOS.Ji

open Stacks.ModuleStalk

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (L : X.Modules)

/-- The submodule `𝔪ₓ² · Lₓ` of the stalk of `L` at `x`. -/
def maxSqSmul (x : X) :
    Submodule (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x) :=
  IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 • ⊤

/-- The linear system `{s : s_x ∈ 𝔪ₓ² Lₓ}` of sections of `L` whose germ at `x` lies in
`𝔪ₓ² · Lₓ`. -/
def tanSub (x : X) : KLOS.Bertini.LinSys f L where
  carrier := {s | (L.presheaf.Γgerm x).hom (s : Γ(L, ⊤)) ∈ maxSqSmul L x}
  add_mem' {a b} ha hb := by
    have : (L.presheaf.Γgerm x).hom ((a + b : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
        (L.presheaf.Γgerm x).hom (a : Γ(L, ⊤)) + (L.presheaf.Γgerm x).hom (b : Γ(L, ⊤)) :=
      map_add _ _ _
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [this]
    exact Submodule.add_mem _ ha hb
  zero_mem' := by
    show (L.presheaf.Γgerm x).hom (0 : Γ(L, ⊤)) ∈ maxSqSmul L x
    rw [map_zero]; exact Submodule.zero_mem _
  smul_mem' c v hv := by
    have : (L.presheaf.Γgerm x).hom ((c • v : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
        (X.presheaf.Γgerm x).hom (Stacks.Bertini.baseRingHom k f c) •
          (L.presheaf.Γgerm x).hom (v : Γ(L, ⊤)) :=
      Stacks.ModuleStalk.Γgerm_smul L x _ _
    simp only [Set.mem_setOf_eq] at hv ⊢
    rw [this]
    exact Submodule.smul_mem _ _ hv

end KLOS.Ji

end
