module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs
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

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k] {U T : Scheme.{u}}

-- `picDegZero`, `EssFT`, `essFT_*` do not involve the base ring: the originals (namespace
-- `KLOS.Neron.Spec`, `PiecesDefs.lean`) are reused, so that they agree with the unported `CurveAJ`.

variable {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- **Abel–Jacobi data of the Jacobian of the generic fibre**: an abelian variety `J_K` over
`K` (a field with a map `κ` from `k[X]_f`; in applications `K = Frac k[X]_f`) (the Jacobian `Pic⁰_{T_K/K}`, which exists even if `T_K` has no `K`-point) with,
for every field extension `φ : K →+* L` essentially of finite type over `K`, an injective homomorphism `Pic⁰(T_L) → J_K(L)` which is
bijective if `T_L` has an `L`-point. -/
structure FieldAJ (c : Chart p Ab) (π : T ⟶ U) (K : Type u) [Field K]
    (κ : Ab →+* K) where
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
structure RelAJ (c : Chart p Ab) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Ab)))) [GrpObj J] where
  aj : ∀ {L : Type u} [Field L] (ψ : Ab →+* L), EssFT ψ →
    Multiplicative (picDegZero (baseFibreπ c π ψ)) →* PtsAt J ψ
  aj_injective : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ),
    Function.Injective (aj ψ hψ)
  aj_surjective : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ),
    (∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π ψ, σ ≫ baseFibreπ c π ψ = 𝟙 _) →
      Function.Surjective (aj ψ hψ)
  Φ : Multiplicative (degZero c π) →* Sections J
  Φ_spec : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ)
    (x : degZero c π)
    (hx : pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup) ∈ picDegZero (baseFibreπ c π ψ)),
    PtsAt.ofSection J ψ (Φ (Multiplicative.ofAdd x)) =
      aj ψ hψ (Multiplicative.ofAdd ⟨_, hx⟩)

/-- An abelian scheme over `Spec k[X]_f` together with its relative Abel–Jacobi data. -/
structure RelAJData (c : Chart p Ab) (π : T ⟶ U) where
  J : Over (Spec (CommRingCat.of (Ab)))
  [grp : GrpObj J]
  [comm : IsCommMonObj J]
  [abelian : IsAbelianScheme J]
  rel : @RelAJ k _ U T p Ab _ _ _ c π J grp

attribute [instance] RelAJData.grp RelAJData.comm RelAJData.abelian

end KLOS.Neron.Spec.G

end
