module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Defs
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# Definitions for the decomposition of `exists_relJacobian` (see `Pieces.lean`)

* `picDegZero s`: the classes of degree `0` in `Pic X` for `s : X ⟶ Spec L` (vacuous if `s` is not
  proper of dimension `≤ 1`; same convention as `fibreDegZero`).
* `FieldAJ c π`: Abel–Jacobi data of the Jacobian `Pic⁰_{T_K/K}` of the generic fibre
  over `K = Frac k[X]_f`.
* `RelAJ c π J`: the **relative Abel–Jacobi data** of an abelian scheme `J` over `Spec k[X]_f`:
  for every ring map `ψ : k[X]_f →+* L` into a field an Abel–Jacobi homomorphism
  `Pic⁰(T_ψ) → J(L)`, injective, bijective when `T_ψ` has an `L`-point, and induced by a single
  homomorphism `Φ : P0 → J(A)` of global sections.
* `RelAJData c π`: such a `J` bundled with its instances.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k] {U T : Scheme.{u}}

/-- The classes of degree `0` in `Pic X` for a scheme over a field `L` (`X` proper of dimension
`≤ 1` over `L`; vacuously everything otherwise). Same convention as `fibreDegZero`. -/
def picDegZero {L : Type u} [Field L] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of L)) :
    AddSubgroup X.picardGroup :=
  ⨅ (hp : IsProper s) (hd : topologicalKrullDim X ≤ 1),
    (@Stacks.Picard.ofSchemeDegree L _ X s hp hd).ker

/-- `ψ : A → L` makes the field `L` essentially of finite type over `A` (e.g. `L` finite over
`Frac A`, `L = Frac A`, or `L` a residue field of a closed point).  Such fields have size at most
that of `A` (infinite), so one big fppf site contains all of them.  The Abel–Jacobi data below is
only required for these `L`. -/
def EssFT {A L : Type u} [CommRing A] [CommRing L] (ψ : A →+* L) : Prop :=
  @Algebra.EssFiniteType A L _ _ ψ.toAlgebra

theorem essFT_of_surjective {A L : Type u} [CommRing A] [CommRing L] (ψ : A →+* L)
    (h : Function.Surjective ψ) : EssFT ψ := by
  letI := ψ.toAlgebra
  haveI : Algebra.FiniteType A L := (RingHom.FiniteType.of_surjective ψ h :)
  exact Algebra.EssFiniteType.of_finiteType A L

theorem essFT_of_finite {A L : Type u} [CommRing A] [CommRing L] (ψ : A →+* L)
    (h : @Module.Finite A L _ _ ψ.toAlgebra.toModule) : EssFT ψ := by
  letI := ψ.toAlgebra
  haveI : Algebra.FiniteType A L := Module.Finite.finiteType (R := A) (A := L)
  exact Algebra.EssFiniteType.of_finiteType A L

theorem essFT_comp {A K L : Type u} [CommRing A] [CommRing K] [CommRing L] (ψ : A →+* K)
    (φ : K →+* L) (h1 : EssFT ψ) (h2 : EssFT φ) : EssFT (φ.comp ψ) := by
  letI := ψ.toAlgebra
  letI := φ.toAlgebra
  letI := (φ.comp ψ).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.EssFiniteType A K := h1
  haveI : Algebra.EssFiniteType K L := h2
  exact Algebra.EssFiniteType.comp A K L

theorem essFT_algebraMap_fractionRing (A : Type u) [CommRing A] [IsDomain A] :
    EssFT (algebraMap A (FractionRing A)) := by
  have : (algebraMap A (FractionRing A)).toAlgebra = (inferInstance : Algebra A (FractionRing A)) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  unfold EssFT
  rw [this]
  exact Algebra.EssFiniteType.of_isLocalization (FractionRing A) (nonZeroDivisors A)

variable {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}

theorem isDomain_away (hf : f ≠ 0) : IsDomain (Localization.Away f) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers f)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

/-- **Abel–Jacobi data of the Jacobian of the generic fibre**: an abelian variety `J_K` over
`K` (a field with a map `κ` from `k[X]_f`; in applications `K = Frac k[X]_f`) (the Jacobian `Pic⁰_{T_K/K}`, which exists even if `T_K` has no `K`-point) with,
for every field extension `φ : K →+* L` essentially of finite type over `K`, an injective homomorphism `Pic⁰(T_L) → J_K(L)` which is
bijective if `T_L` has an `L`-point. -/
structure FieldAJ (c : Chart p f) (π : T ⟶ U) (K : Type u) [Field K]
    (κ : Localization.Away f →+* K) where
  J : Over (Spec (CommRingCat.of K))
  [grp : GrpObj J]
  [comm : IsCommMonObj J]
  [abelian : IsAbelianVariety K J]
  aj : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ →
    Multiplicative (picDegZero (baseFibreπ c π (φ.comp κ))) →* PtsAt J φ
  aj_injective : ∀ {L : Type u} [Field L] (φ : K →+* L) (hφ : EssFT φ), Function.Injective (aj φ hφ)
  aj_surjective : ∀ {L : Type u} [Field L] (φ : K →+* L) (hφ : EssFT φ),
    (∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π (φ.comp κ),
      σ ≫ baseFibreπ c π (φ.comp κ) = 𝟙 _) → Function.Surjective (aj φ hφ)

attribute [instance] FieldAJ.grp FieldAJ.comm FieldAJ.abelian

/-- **Relative Abel–Jacobi data** for an abelian scheme `J` over `Spec k[X]_f`.

* `aj ψ`: for every ring map `ψ : A →+* L` into a field (`L` arbitrary: the generic point, a closed
  point, or a finite extension of the function field), an Abel–Jacobi homomorphism
  `Pic⁰(T_ψ) → J(L)`; this is `Pic⁰(T_ψ) ↪ Pic⁰_{T/A}(L) = J(L)`.
* `aj_injective`: it is injective (`Pic(X) → Pic_{X/L}(L)` is injective for `X` proper,
  geometrically integral, since `H⁰(X, 𝒪) = L`).
* `aj_surjective`: it is bijective if `T_ψ` has an `L`-point (the Brauer obstruction vanishes).
* `Φ`, `Φ_spec`: a single homomorphism `Φ : P0 → J(A)` inducing all the `aj ψ` on restrictions of
  classes of `P0` of degree `0` on `T_ψ`. -/
structure RelAJ (c : Chart p f) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] where
  aj : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L), EssFT ψ →
    Multiplicative (picDegZero (baseFibreπ c π ψ)) →* PtsAt J ψ
  aj_injective : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ),
    Function.Injective (aj ψ hψ)
  aj_surjective : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ),
    (∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π ψ, σ ≫ baseFibreπ c π ψ = 𝟙 _) →
      Function.Surjective (aj ψ hψ)
  Φ : Multiplicative (degZero c π) →* Sections J
  Φ_spec : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ)
    (x : degZero c π)
    (hx : pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup) ∈ picDegZero (baseFibreπ c π ψ)),
    PtsAt.ofSection J ψ (Φ (Multiplicative.ofAdd x)) =
      aj ψ hψ (Multiplicative.ofAdd ⟨_, hx⟩)

/-- An abelian scheme over `Spec k[X]_f` together with its relative Abel–Jacobi data. -/
structure RelAJData (c : Chart p f) (π : T ⟶ U) where
  J : Over (Spec (CommRingCat.of (Localization.Away f)))
  [grp : GrpObj J]
  [comm : IsCommMonObj J]
  [abelian : IsAbelianScheme J]
  rel : @RelAJ k _ U T p f c π J grp

attribute [instance] RelAJData.grp RelAJData.comm RelAJData.abelian

end KLOS.Neron.Spec

end
