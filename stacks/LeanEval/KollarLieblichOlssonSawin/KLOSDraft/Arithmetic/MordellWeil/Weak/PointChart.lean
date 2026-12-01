module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Points of a scheme over a field through an affine chart

For a scheme `X` locally of finite type over a field `K`, an affine open `U ⊆ X`, and a field `L`,
a morphism `g : Spec L ⟶ X` whose image point lies in `U` is `Spec φ ≫ fromSpec` for a ring map
`φ : Γ(X, U) ⟶ L`, and `φ` is compatible with the `K`-algebra structures if `g` is a `K`-morphism.
Used for the geometric nodes `D3`/`D4` of weak Mordell–Weil.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- The structure map `K → Γ(X, U)`. -/
def chartMap (U : X.Opens) : CommRingCat.of K ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ U (by simp)

theorem finiteType_chartMap [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    (chartMap f U).hom.FiniteType := by
  unfold chartMap
  rw [CommRingCat.hom_comp]
  exact (LocallyOfFiniteType.finiteType_appLE f (isAffineOpen_top _) hU (by simp)).comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso _).surjective)

theorem fromSpec_comp (U : X.Opens) (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map (chartMap f U) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (.of K))) hU
    (U := ⊤) (by simp)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  rw [← h, chartMap, Spec.map_comp]

theorem exists_chart_factor {L : Type u} [Field L] (g : Spec (.of L) ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (hg : g (IsLocalRing.closedPoint L) ∈ U) :
    ∃ φ : Γ(X, U) ⟶ .of L, Spec.map φ ≫ hU.fromSpec = g := by
  have hr : Set.range g ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨s, rfl⟩
    rwa [Subsingleton.elim s (IsLocalRing.closedPoint L)]
  obtain ⟨h, hh⟩ : ∃ h : Spec (.of L) ⟶ Spec Γ(X, U), h ≫ hU.fromSpec = g :=
    ⟨IsOpenImmersion.lift hU.fromSpec g hr, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective h
  exact ⟨φ, hh⟩

theorem chartMap_comp {L : Type u} [Field L] (σ : K →+* L) (g : Spec (.of L) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom σ)) {U : X.Opens} (hU : IsAffineOpen U)
    (φ : Γ(X, U) ⟶ .of L) (hφ : Spec.map φ ≫ hU.fromSpec = g) :
    chartMap f U ≫ φ = CommRingCat.ofHom σ := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← fromSpec_comp f U hU, ← Category.assoc, hφ, hg]

end KLOS.MordellWeil.Weak

end
