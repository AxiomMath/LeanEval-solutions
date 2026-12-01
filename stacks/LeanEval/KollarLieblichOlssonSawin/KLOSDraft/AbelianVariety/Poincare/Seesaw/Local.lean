module

public import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Seesaw.FibreDim

set_option maxSynthPendingDepth 3

/-!
# Seesaw, local step: fibrewise triviality over a reduced base gives local triviality

Let `X` be proper geometrically integral over `k` with a rational point and `R` a reduced
Noetherian `k`-algebra.  An invertible module `L` on `X_R = X ×_k Spec R` which is trivial on the
fibre over *every* prime of `R` is trivial over a basic open neighbourhood of every prime.
(Mumford §5 Cor. 2/5: `h⁰` of the fibres is constant `= 1` on a reduced base.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Cube

open Openness Stacks.Cech

/-- A fibre trivial over every residue field is trivial over every field-valued point. -/
theorem nonempty_iso_unit_fibre_field {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {R : Type u} [CommRing R] [Algebra k R]
    (L : (pullback f (φR (k := k) R)).Modules)
    (hfib : ∀ 𝔮 : PrimeSpectrum R, Nonempty ((Scheme.Modules.pullback (pullback.fst
        (pullback.snd f (φR (k := k) R)) (residueSpec 𝔮))).obj L ≅ SheafOfModules.unit _))
    {F : Type u} [Field F] (ρ : R →+* F) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (φR (k := k) R))
      (Spec.map (CommRingCat.ofHom ρ)))).obj L ≅ SheafOfModules.unit _) := by
  haveI : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  let 𝔮 : PrimeSpectrum R := ⟨RingHom.ker ρ, inferInstance⟩
  let lam : (RingHom.ker ρ).ResidueField →+* F :=
    Ideal.ResidueField.lift (RingHom.ker ρ) ρ le_rfl (fun z hz => by
      have : ρ z ≠ 0 := fun h0 => hz h0
      exact isUnit_iff_ne_zero.2 this)
  have hlam : lam.comp (algebraMap R (RingHom.ker ρ).ResidueField) = ρ := by
    ext a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R (R ⧸ RingHom.ker ρ)
      (RingHom.ker ρ).ResidueField]
    exact (IsLocalization.lift_eq _ _).trans (Ideal.Quotient.lift_mk _ _ _)
  have hSpec : Spec.map (CommRingCat.ofHom ρ) =
      Spec.map (CommRingCat.ofHom lam) ≫ residueSpec 𝔮 := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact (congrArg (fun r : R →+* F => r a) hlam).symm
  let j : pullback (pullback.snd f (φR (k := k) R)) (Spec.map (CommRingCat.ofHom ρ)) ⟶
      pullback (pullback.snd f (φR (k := k) R)) (residueSpec 𝔮) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom lam))
      (by rw [pullback.condition, Category.assoc, ← hSpec])
  exact nonempty_iso_unit_of_fac j (pullback.fst _ (residueSpec 𝔮)) _ (pullback.lift_fst _ _ _) L (hfib 𝔮)


theorem exists_basicOpen_isTrivial_of_isTrivial_fibres
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] [GeometricallyIntegral f] (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] [Algebra k R]
    (L : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k R)))).Modules)
    (hL : Stacks.SheafOfModules.IsInvertible
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k R)))).presheaf
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k R)))).ringCatIsSheaf L)
    (hfib : ∀ 𝔮 : PrimeSpectrum R, Nonempty ((Scheme.Modules.pullback (pullback.fst
        (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k R))))
        (Spec.map (CommRingCat.ofHom (algebraMap R 𝔮.asIdeal.ResidueField))))).obj L ≅
          SheafOfModules.unit _))
    (𝔭 : PrimeSpectrum R) :
    ∃ r : R, r ∉ 𝔭.asIdeal ∧ Nonempty ((Scheme.Modules.pullback
      ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k R)))) ⁻¹ᵁ
        PrimeSpectrum.basicOpen (R := CommRingCat.of R) r).ι).obj L ≅
          SheafOfModules.unit _) := by
  classical
  let h' := pullback.snd f (φR (k := k) R)
  have hL' : AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback f (φR (k := k) R)).presheaf
      (pullback f (φR (k := k) R)).ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL
  obtain ⟨hcoh, hflat⟩ := coherent_flat_of_isInvertible h' L hL'
  have : L.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent L).1
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨I, _, UX, hUXa, hUX⟩ := exists_finite_affine_cover X
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let V : I → (pullback f (φR (k := k) R)).Opens := fun a => pullback.fst f (φR R) ⁻¹ᵁ UX a
  have hV : (⊤ : (pullback f (φR (k := k) R)).Opens) = ⨆ a, V a :=
    Stacks.AlgebraicGeometry.ProperFlatGlobalSections.top_eq_iSup_preimage
      (pullback.fst f (φR (k := k) R)) UX hUX
  have : IsAffineHom (pullback.fst f (φR (k := k) R)) :=
    @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _ @IsAffineHom
      isAffineHom_isStableUnderBaseChange _ _ _ _ _ _ _ _
      (IsPullback.of_hasPullback f (φR (k := k) R)).flip inferInstance
  have hVa : ∀ a, IsAffineOpen (V a) := fun a => (hUXa a).preimage _
  have hflatC : ∀ n, Module.Flat R ((alternatingCechModuleComplex h' V L).X n) :=
    alternatingCechModuleComplex_flat h' V L hVa hflat
  have hperf := isPerfect_extend_alternatingCechModuleComplex h' V L hV hVa
    (fun _ s => inter_isAffineOpen h' V hVa s) hflat
  have hb : ∀ n, Fintype.card I ≤ n → IsZero ((alternatingCechModuleComplex h' V L).X n) :=
    fun n hn => @ModuleCat.isZero_of_subsingleton _ _ _
      (subsingleton_alternatingSubmodule h' V L hn)
  have hdim : ∀ (F : Type u) [Field F] (ρ : R →+* F), RingHom.ker ρ ≤ 𝔭.asIdeal →
      Module.finrank F (LinearMap.ker ((ModuleCat.extendScalars.{u, u, u} ρ).map
        ((alternatingCechModuleComplex h' V L).d 0 1)).hom) = 1 := by
    intro F _ ρ _
    exact KLOS.Seesaw.finrank_ker_bcMap_eq_one ρ h' (pullback.snd h' (Spec.map (CommRingCat.ofHom ρ)))
      (pullback.fst h' (Spec.map (CommRingCat.ofHom ρ))) (IsPullback.of_hasPullback _ _) L V hVa hV
      (nonempty_iso_unit_fibre_field f L hfib ρ).some
  have hτ := hfib 𝔭
  obtain ⟨x0, hx0, hdict⟩ := exists_fibre_cocycle (algebraMap R 𝔭.asIdeal.ResidueField) h'
    (pullback.snd h' (residueSpec 𝔭)) (pullback.fst h' (residueSpec 𝔭))
    (IsPullback.of_hasPullback _ _) L V hVa hV hτ.some
  obtain ⟨c, hc, s, hs, hcx⟩ := KLOS.Seesaw.exists_cocycle_lift_of_reduced_nat 𝔭.asIdeal
    (alternatingCechModuleComplex h' V L) (Fintype.card I) hb hperf hdim x0 hx0
  obtain ⟨σ, hσ⟩ := hdict c hc s (fun h0 => hs (Ideal.algebraMap_residueField_eq_zero.1 h0)) hcx
  exact exists_basicOpen_nonempty_iso_unit h' L hL 𝔭 σ hτ.some hσ

end AlgebraicGeometry.Cube

end
