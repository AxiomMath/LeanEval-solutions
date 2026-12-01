module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Generic fibre of a group scheme over a model (definitions moved out of `Weak/Spread.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)

universe u

namespace KLOS.MordellWeil.Weak

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']

/-- The structure map `R → T` of a `K'`-algebra `T`, for a subring `R ⊆ K'`. -/
def modelHom (R : Subalgebra ℤ K') (T : Type u) [CommRing T] [Algebra K' T] : R →+* T :=
  (algebraMap K' T).comp (algebraMap R K')

/-- The structure map `K → T` of a `K'`-algebra `T`. -/
def genBaseHom (K K' : Type u) [Field K] [Field K'] [Algebra K K'] (T : Type u) [CommRing T]
    [Algebra K' T] : K →+* T :=
  (algebraMap K' T).comp (algebraMap K K')

/-- The generic fibre of `𝒜/Spec R` is `A_{K'}`: group isomorphisms `𝒜(T) ≅ A(T)`, natural in the
`K'`-algebra `T`. -/
structure GenericFibre (R : Subalgebra ℤ K') (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜]
    (A : Over (Spec (.of K))) [GrpObj A] where
  e : ∀ (T : Type u) [CommRing T] [Algebra K' T], PtsAt 𝒜 (modelHom R T) ≃* PtsAt A (genBaseHom K K' T)
  natural : ∀ (T T' : Type u) [CommRing T] [Algebra K' T] [CommRing T'] [Algebra K' T']
    (ρ : T →ₐ[K'] T') (w : PtsAt 𝒜 (modelHom R T)),
    e T' (PtsAt.map 𝒜 ρ.toRingHom (by
        unfold modelHom; rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap) w) =
      PtsAt.map A ρ.toRingHom (by
        unfold genBaseHom; rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap) (e T w)

/-- General form of `modelHom`: the structure map `R₁ → T` for any `R₁`-algebra structure on `K'`. -/
def modelHomG (K' : Type u) [Field K'] (R₁ : Type u) [CommRing R₁] [Algebra R₁ K'] (T : Type u) [CommRing T]
    [Algebra K' T] : R₁ →+* T :=
  (algebraMap K' T).comp (algebraMap R₁ K')

/-- General form of `GenericFibre`, for an arbitrary ring `R₁` with an `R₁`-algebra structure on
`K'` (e.g. a localization `R[1/s]` of a domain `R` with fraction field `K'`). -/
structure GenericFibreG (K' : Type u) [Field K'] [Algebra K K'] (R₁ : Type u) [CommRing R₁] [Algebra R₁ K'] (𝒜 : Over (Spec (.of R₁)))
    [GrpObj 𝒜] (A : Over (Spec (.of K))) [GrpObj A] where
  e : ∀ (T : Type u) [CommRing T] [Algebra K' T],
    PtsAt 𝒜 (modelHomG K' R₁ T) ≃* PtsAt A (genBaseHom K K' T)
  natural : ∀ (T T' : Type u) [CommRing T] [Algebra K' T] [CommRing T'] [Algebra K' T']
    (ρ : T →ₐ[K'] T') (w : PtsAt 𝒜 (modelHomG K' R₁ T)),
    e T' (PtsAt.map 𝒜 ρ.toRingHom (by
        unfold modelHomG; rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap) w) =
      PtsAt.map A ρ.toRingHom (by
        unfold genBaseHom; rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap) (e T w)

/-- A `GenericFibreG` over a model `R ⊆ K'` is a `GenericFibre`. -/
def GenericFibreG.toSub {R : Subalgebra ℤ K'} {𝒜 : Over (Spec (.of R))} [GrpObj 𝒜]
    {A : Over (Spec (.of K))} [GrpObj A] (g : GenericFibreG K' R 𝒜 A) : GenericFibre R 𝒜 A :=
  ⟨g.e, g.natural⟩

end KLOS.MordellWeil.Weak

end
