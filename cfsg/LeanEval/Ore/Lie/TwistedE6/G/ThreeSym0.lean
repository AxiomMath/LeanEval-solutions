module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeGauss1
public import LeanEval.Ore.Lie.TwistedE6.G.RGLevi
public import CFSG.LieType.Steinberg.TwistedE6.Weyl

/-!
# ²E₆: conjugation of root groups by words in the `nHat`

For a list `l` of relative nodes, `Nw l = nHat_{l₀} ⋯ nHat_{lₘ}` conjugates `X_β` into `X_{actW l β}` and
`(Nw l)⁻¹` conjugates `X_β` into `X_{actW l.reverse β}`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.LieType.RootSystem

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

variable (θ) in
/-- product of `nHat`'s along a word -/
@[expose] def Nw (l : List (Fin (Tag.rank .F4))) : fixedGroup k θ := (l.map (nHat θ)).prod

/-- the action of a word on relative roots -/
@[expose] def actW (l : List (Fin (Tag.rank .F4))) (β : Fin (Tag.rank .F4) → ℤ) :
    Fin (Tag.rank .F4) → ℤ := l.foldr (fun i b => reflect .F4 i b) β

theorem isRoot_actW (l : List (Fin (Tag.rank .F4))) {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β) :
    IsRoot .F4 (actW l β) := by
  induction l with
  | nil => exact hβ
  | cons i l ih => exact IsRoot.reflect i ih

include hθ in
theorem nHat_inv_conj_mem (i : Fin (Tag.rank .F4)) {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) :
    (nHat θ i)⁻¹ * x * nHat θ i ∈ twistedRootGroup k θ (reflect .F4 i β) := by
  set n := nHat θ i
  set h := n ^ 2 with hh
  have hhT : h ∈ ⨆ j, hHat k θ j := Subgroup.mem_iSup_of_mem i (nHat_sq_mem θ i)
  have h1 : h⁻¹ * x * h ∈ twistedRootGroup k θ β := torus_conj_root_inv hθ hhT hβ hx
  have h2 := nHat_conj_mem (θ := θ) i hβ h1
  have e : n⁻¹ * x * n = n * (h⁻¹ * x * h) * n⁻¹ := by
    have : h = n * n := by rw [hh, pow_two]
    rw [this]; group
  rw [e]; exact h2

include hθ in
theorem Nw_conj_mem (l : List (Fin (Tag.rank .F4))) {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) :
    Nw θ l * x * (Nw θ l)⁻¹ ∈ twistedRootGroup k θ (actW l β) := by
  induction l with
  | nil => simpa [Nw, actW] using hx
  | cons i l ih =>
    have := nHat_conj_mem (θ := θ) i (isRoot_actW l hβ) ih
    simpa [Nw, actW, mul_assoc] using this

include hθ in
theorem Nw_inv_conj_mem (l : List (Fin (Tag.rank .F4))) {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) :
    (Nw θ l)⁻¹ * x * Nw θ l ∈ twistedRootGroup k θ (actW l.reverse β) := by
  induction l generalizing β x with
  | nil => simpa [Nw, actW] using hx
  | cons i l ih =>
    have h1 := nHat_inv_conj_mem hθ i hβ hx
    have h2 := ih (IsRoot.reflect i hβ) h1
    have e : actW (i :: l).reverse β = actW l.reverse (reflect .F4 i β) := by
      simp [actW, List.foldr_append]
    rw [e]
    simpa [Nw, mul_assoc] using h2

end CFSG.LeanEval.Ore.TwistedE6Core
