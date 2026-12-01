module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.Union
public import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.TwistedRestrict
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic

set_option maxSynthPendingDepth 3

/-!
# Restriction maps `u_* u^* T ⟶ k_* k^* T` for closed immersions (gluing helper)

For a module `T` on `X` and a closed immersion `u : A ⟶ X` put `Qm T u := u_* u^* T`.  Restriction
along `g : B ⟶ A` with `g ≫ u = k` is `Stacks.AffineClosedUnion.twistedRestrict`; since the unit
`T ⟶ Qm T u` is an epimorphism, the restrictions compose and an isomorphism `g` gives an
isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Link.Lift.GU

variable {X : Scheme.{u}} (T : X.Modules)

/-- `u_* u^* T`. -/
abbrev Qm {A : Scheme.{u}} (u : A ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward u).obj ((Scheme.Modules.pullback u).obj T)

/-- The unit `T ⟶ u_* u^* T`. -/
abbrev eta {A : Scheme.{u}} (u : A ⟶ X) : T ⟶ Qm T u :=
  (Scheme.Modules.pullbackPushforwardAdjunction u).unit.app T

/-- Restriction `u_* u^* T ⟶ k_* k^* T` along `g : B ⟶ A`, `g ≫ u = k`. -/
abbrev tR {A B : Scheme.{u}} (g : B ⟶ A) (u : A ⟶ X) {k : B ⟶ X} (hk : g ≫ u = k)
    [IsClosedImmersion u] [IsClosedImmersion k] : Qm T u ⟶ Qm T k :=
  Stacks.AffineClosedUnion.twistedRestrict g u hk T

variable {T}

instance epi_eta {A : Scheme.{u}} (u : A ⟶ X) [IsClosedImmersion u] : Epi (eta T u) :=
  Stacks.ClosedImmersion.epi_unit_app u T

theorem eta_tR {A B : Scheme.{u}} (g : B ⟶ A) (u : A ⟶ X) {k : B ⟶ X} (hk : g ≫ u = k)
    [IsClosedImmersion u] [IsClosedImmersion k] : eta T u ≫ tR T g u hk = eta T k :=
  Stacks.AffineClosedUnion.unit_comp_twistedRestrict g u T hk

theorem tR_comp {A B C : Scheme.{u}} (h : C ⟶ B) (g : B ⟶ A) (u : A ⟶ X) {k₁ : B ⟶ X}
    {k₂ : C ⟶ X} (hk₁ : g ≫ u = k₁) (hk₂ : h ≫ k₁ = k₂) (hk₃ : (h ≫ g) ≫ u = k₂)
    [IsClosedImmersion u] [IsClosedImmersion k₁] [IsClosedImmersion k₂] :
    tR T g u hk₁ ≫ tR T h k₁ hk₂ = tR T (h ≫ g) u hk₃ := by
  rw [← cancel_epi (eta T u)]
  rw [← Category.assoc, eta_tR, eta_tR, eta_tR]

theorem tR_id {A : Scheme.{u}} (u : A ⟶ X) [IsClosedImmersion u] :
    tR T (𝟙 A) u (Category.id_comp u) = 𝟙 _ := by
  rw [← cancel_epi (eta T u)]
  rw [eta_tR, Category.comp_id]

theorem tR_eq_id {A : Scheme.{u}} (f : A ⟶ A) (hf : f = 𝟙 A) (u : A ⟶ X) (hk : f ≫ u = u)
    [IsClosedImmersion u] : tR T f u hk = 𝟙 _ := by
  subst hf
  exact tR_id u

instance isIso_tR {A B : Scheme.{u}} (e : B ≅ A) (u : A ⟶ X) {k : B ⟶ X} (hk : e.hom ≫ u = k)
    [IsClosedImmersion u] [IsClosedImmersion k] : IsIso (tR T e.hom u hk) := by
  have hk' : e.inv ≫ k = u := by rw [← hk, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hk'' : e.hom ≫ e.inv ≫ k = k := by rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
  refine ⟨tR T e.inv k hk', ?_, ?_⟩
  · rw [tR_comp e.inv e.hom u hk hk' (by rw [Category.assoc, hk, hk'])]
    exact tR_eq_id _ e.inv_hom_id _ _
  · rw [tR_comp e.hom e.inv k hk' hk (by rw [Category.assoc, hk', hk])]
    exact tR_eq_id _ e.hom_inv_id _ _

end KLOS.Link.Lift.GU

end
