module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.FieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cJacDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicardFibre
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.SeparableDegreeFibres
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

set_option maxSynthPendingDepth 3

/-!
# `generic_dim_eq_genus` (leaf (c) of `RelPicL3cJac`): helpers

Route.  Let `P` be Poincaré data with cover `B`, section `σ`.
1. `exists_generic_point`: `B` is faithfully flat over `A'_a`, so some prime `𝔭` of `B` lies over
   `(0)`; `L = Frac(B/𝔭)`, `β : B → L`, `ψ₀ = β ∘ (A' → B)` is injective, `L` is `EssFT` over `A'`.
2. `T_{φ∘ψ₀}` has an `F`-point `σ ∘ β'` for every field map `β' : B → F` (`exists_point_baseFibre`).
   By `exists_curveAJ_of_point_dim` (`RelPicL3cJacDim`: site containing `Spec L̄`,
   `J(L̄) ≃ Pic⁰(T_L̄) ≃ A(L̄)` for Stacks's Jacobian `A` of `T_L̄`, torsion count) the pointed curve
   `T_{ψ₀}` has a Jacobian `G.J` over `L` with `dim G.J = genus T_{ψ₀}` and `Pic⁰ ≃ G.J(F)` for
   all `EssFT` `F/L`.
3. For `EssFT` `φ : L → F`, `φ ∘ β` is a generic point, so `PoincareData.generic` gives `GoodAt`:
   `𝒥(φ∘ψ₀) ≃ Pic⁰(T_{φ∘ψ₀}) ≃ G.J(F)` (`generic_pts_equiv`).
4. `abelianVarietyDimension_eq_of_finite_ptsEquiv` (`RelPicL3cPts`): count `ℓ`-torsion in a finite
   subextension `E ⊂ L̄` containing all `ℓ`-torsion of both abelian varieties (points over `L̄` are
   defined over finite subextensions, `exists_intermediate_pts`): `dim 𝒥_{ψ₀} = dim G.J`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite Stacks.SheafOfModules Polynomial
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.R2

section Generic

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f' : k[X]}
  {c' : Chart p f'} {π : T ⟶ U}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]

/-- **The generic point of the cover**: a field `L` (the fraction field of `B/𝔭`, `𝔭` a prime
over `(0)`, which exists as `B` is faithfully flat over `A'_a`) with a map `β : B → L` such that
`β ∘ (A' → B)` is injective and `L` is essentially of finite type over `A'`. -/
theorem exists_generic_point [IsDomain (Localization.Away f')] (P : PoincareData c' π 𝒥) :
    ∃ (L : Type u) (_ : Field L) (β : P.cov.B →+* L),
      Function.Injective (β.comp (algebraMap (Localization.Away f') P.cov.B)) ∧
      EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) := by
  have hadom : IsDomain (Localization.Away P.cov.a) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers P.cov.a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors P.cov.ha)
  obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := Localization.Away P.cov.a) (B := P.cov.B) (⟨⊥, inferInstance⟩ : PrimeSpectrum _)
  have hQ' : ∀ y : Localization.Away P.cov.a, algebraMap _ P.cov.B y ∈ Q.asIdeal → y = 0 := by
    intro y hy
    have h2 : y ∈ (PrimeSpectrum.comap (algebraMap (Localization.Away P.cov.a) P.cov.B) Q).asIdeal := hy
    rw [hQ] at h2
    simpa using h2
  haveI : Q.asIdeal.IsPrime := Q.isPrime
  have hQA : ∀ x : Localization.Away f', algebraMap _ P.cov.B x ∈ Q.asIdeal → x = 0 := by
    intro x hx
    rw [IsScalarTower.algebraMap_apply (Localization.Away f') (Localization.Away P.cov.a)
      P.cov.B] at hx
    have h0 := hQ' _ hx
    exact (IsLocalization.injective (Localization.Away P.cov.a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors P.cov.ha)) (h0.trans (map_zero _).symm)
  let β : P.cov.B →+* FractionRing (P.cov.B ⧸ Q.asIdeal) :=
    (algebraMap (P.cov.B ⧸ Q.asIdeal) (FractionRing (P.cov.B ⧸ Q.asIdeal))).comp
      (Ideal.Quotient.mk Q.asIdeal)
  refine ⟨FractionRing (P.cov.B ⧸ Q.asIdeal), inferInstance, β, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hQA
    have h1 : algebraMap (P.cov.B ⧸ Q.asIdeal) (FractionRing (P.cov.B ⧸ Q.asIdeal))
        (Ideal.Quotient.mk Q.asIdeal (algebraMap _ P.cov.B x)) = 0 := hx
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  · refine essFT_comp _ _ ?_ (essFT_comp _ _ (essFT_of_surjective _ Ideal.Quotient.mk_surjective)
      (essFT_algebraMap_fractionRing _))
    unfold EssFT
    have h : (algebraMap (Localization.Away f') P.cov.B).toAlgebra = P.cov.alg :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    rw [h]
    haveI : Algebra.FiniteType (Localization.Away f') (Localization.Away P.cov.a) :=
      inferInstance
    haveI : Algebra.FiniteType (Localization.Away P.cov.a) P.cov.B :=
      Module.Finite.finiteType (R := Localization.Away P.cov.a) (A := P.cov.B)
    haveI : Algebra.FiniteType (Localization.Away f') P.cov.B :=
      Algebra.FiniteType.trans (S := Localization.Away P.cov.a) inferInstance inferInstance
    exact Algebra.EssFiniteType.of_finiteType _ _

/-- The fibre `T_{β∘ψ}` at a field point `β : B → F` of the cover has an `F`-point `σ ∘ β`. -/
theorem exists_point_baseFibre (P : PoincareData c' π 𝒥) {F : Type u} [Field F]
    (β : P.cov.B →+* F) :
    ∃ σ : Spec (CommRingCat.of F) ⟶
        baseFibre c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)),
      σ ≫ baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) = 𝟙 _ := by
  refine ⟨pullback.lift (Spec.map (CommRingCat.ofHom β) ≫ P.cov.σ) (𝟙 _) ?_,
    pullback.lift_snd _ _ _⟩
  rw [Category.assoc, P.cov.hσ, Category.id_comp, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- A Poincaré bundle at `β` gives a group isomorphism `𝒥(β∘ψ) ≃ Pic⁰(T_{β∘ψ})`. -/
def clsEquiv {R : Type u} [CommRing R] [Algebra (Localization.Away f') R] {L : Type u} [Field L]
    (PB : (prodScheme c' π 𝒥 R).picardGroup)
    (β : R →+* L) (hg : GoodAt c' π 𝒥 PB β) :
    PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') R)) ≃*
      Multiplicative (picDegZero (baseFibreπ c' π
        (β.comp (algebraMap (Localization.Away f') R)))) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun b => Multiplicative.ofAdd ⟨cls c' π 𝒥 PB β b, hg.1 b⟩)
      (fun b b' => by
        apply Multiplicative.toAdd.injective
        exact Subtype.ext (hg.2.1 b b')))
    ⟨fun b b' h => hg.2.2.1 (congrArg (fun z => (Multiplicative.toAdd z).1) h),
      fun y => by
        obtain ⟨b, hb⟩ := hg.2.2.2 _ (Multiplicative.toAdd y).2
        exact ⟨b, Multiplicative.toAdd.injective (Subtype.ext hb)⟩⟩

end Generic

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]

/-- **The generic comparison, point-level form**: for Poincaré data `P` there is a generic field
point `ψ₀ = β ∘ (A' → B)` (injective) and an Abel–Jacobi datum `G` for the pointed curve `T_{ψ₀}`
with `dim G.J = genus T_{ψ₀}` such that `𝒥(φ ∘ ψ₀) ≃ G.J(φ)` as groups for every `EssFT`
extension `φ` of `L`. -/
theorem generic_pts_equiv (h : KLOS.Neron.Setting k U T j π) (P : PoincareData c' π 𝒥) :
    ∃ (L : Type u) (_ : Field L) (ψ₀ : Localization.Away f' →+* L),
      Function.Injective ψ₀ ∧
      ∃ G : CurveAJ (baseFibreπ c' π ψ₀),
        Stacks.Groupoids.abelianVarietyDimension G.J = genus (baseFibreπ c' π ψ₀) ∧
        ∀ (F : Type u) [Field F] (φ : L →+* F), EssFT φ → Nonempty (PtsAt 𝒥 (φ.comp ψ₀) ≃* PtsAt G.J φ) := by
  haveI : Nontrivial (Localization.Away f') := nontrivial_of_ne _ _ P.cov.ha
  have hf' : f' ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.Away.algebraMap_isUnit 0
    rw [map_zero, isUnit_zero_iff] at hu
    haveI := subsingleton_of_zero_eq_one hu
    exact P.cov.ha (Subsingleton.elim _ _)
  haveI := isDomain_away hf'
  obtain ⟨L, _, β, hinj, hess⟩ := exists_generic_point P
  set ψ₀ := β.comp (algebraMap (Localization.Away f') P.cov.B) with hψ₀
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps_bridge h (Spec.map (CommRingCat.ofHom ψ₀) ≫ c'.ι)
  obtain ⟨σ₀, hσ₀⟩ := exists_point_baseFibre P β
  obtain ⟨G, hGd⟩ := exists_curveAJ_of_point_dim (baseFibreπ c' π ψ₀) h1 h2 h3 σ₀ hσ₀
  refine ⟨L, inferInstance, ψ₀, hinj, G, hGd, ?_⟩
  intro F _ φ hφ
  have hess' : EssFT (φ.comp ψ₀) := essFT_comp _ _ hess hφ
  have hinj' : Function.Injective (φ.comp ψ₀) := φ.injective.comp hinj
  have good : GoodAt c' π 𝒥 P.PB (φ.comp β) := P.generic (φ.comp β) hinj' hess'
  let c : PtsAt 𝒥 (φ.comp ψ₀) ≃*
      Multiplicative (picDegZero (baseFibreπ c' π (φ.comp ψ₀))) :=
    clsEquiv P.PB (φ.comp β) good
  let e : extCurve (baseFibreπ c' π ψ₀) φ ≅ baseFibre c' π (φ.comp ψ₀) :=
    fibreExtIso c' π ψ₀ φ
  have he : e.hom ≫ baseFibreπ c' π (φ.comp ψ₀) = extCurveπ (baseFibreπ c' π ψ₀) φ :=
    fibreExtIso_hom_comp c' π ψ₀ φ
  let E := picDegZeroEquiv e (baseFibreπ c' π (φ.comp ψ₀)) _ he
  have haj : Function.Bijective ((G.aj φ hφ).comp E.toMonoidHom) := by
    refine ⟨(G.aj_injective φ hφ).comp E.injective, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ : Spec (CommRingCat.of F) ⟶ baseFibre c' π (φ.comp ψ₀),
        σ ≫ baseFibreπ c' π (φ.comp ψ₀) = 𝟙 _ := exists_point_baseFibre P (φ.comp β)
    refine (G.aj_surjective φ hφ ⟨σ' ≫ e.inv, ?_⟩).comp E.surjective
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
    exact hσ'
  exact ⟨c.trans (MulEquiv.ofBijective _ haj)⟩

end Main

end KLOS.Neron.Spec.R2

end
