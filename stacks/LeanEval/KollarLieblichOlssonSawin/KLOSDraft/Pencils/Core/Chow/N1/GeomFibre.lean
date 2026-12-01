module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Fibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.GeomFibreAux
public import Mathlib.RingTheory.TensorProduct.Basic

set_option maxSynthPendingDepth 3

/-!
# N1.1/N1.5, geometric core: the fibre of `X_Ω → X` over a point `y` is `Spec (κ(y) ⊗[k] Ω)`

For a preimmersion `g : Spec E ⟶ X` over `Spec k` (e.g. `X.fromSpecResidueField y`, `E = κ(y)`),
the canonical `ι_Ω : Spec (E ⊗[k] Ω) ⟶ X_Ω` is the base change of `g` along `fst : X_Ω → X`;
hence a preimmersion with range `fst ⁻¹' range g`, natural in `Ω`, an iso on residue fields.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- `κ(y)` as a `k`-algebra (via `Spec κ(y) → X → Spec k`). -/
@[instance_reducible] def kapAlg (y : X) : Algebra k (X.residueField y) :=
  (Spec.preimage (X.fromSpecResidueField y ≫ f)).hom.toAlgebra

theorem fromSpecResidueField_comp (y : X) :
    X.fromSpecResidueField y ≫ f =
      letI := kapAlg f y; Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField y))) :=
  (Spec.map_preimage _).symm

/-- Ring-level form of `essFiniteType_residueField`, for a point of an affine open. -/
theorem essFiniteType_residueField_aux [LocallyOfFiniteType f] {A : CommRingCat.{u}}
    (j : Spec A ⟶ X) [IsOpenImmersion j] (x : Spec A) (y : X) (hy : j x = y) :
    letI := kapAlg f y; Algebra.EssFiniteType k (X.residueField y) := by
  subst hy
  letI := kapAlg f (j x)
  haveI := x.isPrime
  let φ : CommRingCat.of k ⟶ A := Spec.preimage (j ≫ f)
  have hφ : j ≫ f = Spec.map φ := (Spec.map_preimage _).symm
  have hft : φ.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  letI : Algebra k A := φ.hom.toAlgebra
  haveI : Algebra.FiniteType k A := hft
  letI : Algebra k x.asIdeal.ResidueField := ((algebraMap A x.asIdeal.ResidueField).comp φ.hom).toAlgebra
  haveI : IsScalarTower k A x.asIdeal.ResidueField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.EssFiniteType k x.asIdeal.ResidueField := by
    haveI : Algebra.FiniteType k (A ⧸ x.asIdeal) :=
      Algebra.FiniteType.of_surjective 
        (IsScalarTower.toAlgHom k A (A ⧸ x.asIdeal)) Ideal.Quotient.mk_surjective
    haveI : Algebra.EssFiniteType k (A ⧸ x.asIdeal) := Algebra.EssFiniteType.of_finiteType k _
    haveI : Algebra.EssFiniteType (A ⧸ x.asIdeal) x.asIdeal.ResidueField :=
      Algebra.EssFiniteType.of_isLocalization (R := A ⧸ x.asIdeal) (S := x.asIdeal.ResidueField)
        (nonZeroDivisors (A ⧸ x.asIdeal))
    haveI : IsScalarTower k (A ⧸ x.asIdeal) x.asIdeal.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.EssFiniteType.comp k (A ⧸ x.asIdeal) _
  let ρ := j.residueFieldMap x
  let τ := (Scheme.Spec.residueFieldIso A x)
  have hb : Function.Bijective ρ.hom := by
    refine ⟨ρ.hom.injective, ?_⟩
    intro b
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective b
    obtain ⟨a, rfl⟩ := j.stalkMap_surjective x b
    exact ⟨IsLocalRing.residue _ a, IsLocalRing.ResidueField.map_residue _ _⟩
  have key : CommRingCat.ofHom (algebraMap k (X.residueField (j x))) ≫ ρ ≫ τ.hom =
      φ ≫ CommRingCat.ofHom (algebraMap A x.asIdeal.ResidueField) := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Category.assoc]
    have h1 := fromSpecResidueField_comp f (j x)
    have h2 := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc j x f
    have h3 := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField A x
    erw [← h1, h2, ← h3, hφ]
    simp only [Category.assoc, ← Spec.map_comp_assoc]
    simp
  let e : X.residueField (j x) ≃ₐ[k] x.asIdeal.ResidueField :=
    { (RingEquiv.ofBijective ρ.hom hb).trans τ.commRingCatIsoToRingEquiv with
      commutes' := fun r => by
        have := congrArg (fun g => g.hom r) key
        exact this }
  exact (Algebra.EssFiniteType.iff_of_algEquiv e).mpr inferInstance

/-- `κ(y)` is an essentially finitely generated `k`-algebra if `f` is locally of finite type. -/
theorem essFiniteType_residueField [LocallyOfFiniteType f] (y : X) :
    letI := kapAlg f y; Algebra.EssFiniteType k (X.residueField y) := by
  obtain ⟨i, x, rfl⟩ := X.affineCover.exists_eq y
  exact essFiniteType_residueField_aux f ((X.affineCover.X i).isoSpec.inv ≫ X.affineCover.f i)
    ((X.affineCover.X i).isoSpec.hom x) _ (by simp)

section Fibre

variable {E : Type u} [Field E] [Algebra k E] (g : Spec (.of E) ⟶ X)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- The canonical map `Spec (E ⊗[k] Ω) ⟶ X_Ω`. -/
def fibIota (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E))) :
    Spec (.of (E ⊗[k] Ω)) ⟶ XA f Ω :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[k] Ω))) ≫ g)
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := E) (B := Ω)).toRingHom))
    (by
      rw [Category.assoc, hg, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      simp [specOver, Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul'])

@[reassoc (attr := simp)]
theorem fibIota_fst (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E))) : fibIota f g Ω hg ≫ pullback.fst f (specOver k Ω) =
    Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[k] Ω))) ≫ g :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fibIota_snd (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E))) : fibIota f g Ω hg ≫ pullback.snd f (specOver k Ω) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := E) (B := Ω)).toRingHom) :=
  pullback.lift_snd _ _ _

/-- `ι_Ω` is the base change of `g` along `fst : X_Ω ⟶ X`. -/
theorem isPullback_fibIota (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E))) :
    IsPullback (fibIota f g Ω hg) (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[k] Ω))))
      (pullback.fst f (specOver k Ω)) g := by
  have h1 : IsPullback (pullback.snd f (specOver k Ω)) (pullback.fst f (specOver k Ω))
      (specOver k Ω) f := (IsPullback.of_hasPullback f (specOver k Ω)).flip
  have h0 := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k E Ω)
  have hout : IsPullback (fibIota f g Ω hg ≫ pullback.snd f (specOver k Ω))
      (Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[k] Ω)))) (specOver k Ω) (g ≫ f) := by
    rw [fibIota_snd, hg]; exact h0.flip
  exact IsPullback.of_right hout (fibIota_fst f g Ω hg) h1

theorem isPreimmersion_fibIota (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E))) [IsPreimmersion g] : IsPreimmersion (fibIota f g Ω hg) :=
  MorphismProperty.of_isPullback (P := @IsPreimmersion) (isPullback_fibIota f g Ω hg).flip
    inferInstance

theorem range_fibIota (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E))) :
    Set.range (fibIota f g Ω hg) = pullback.fst f (specOver k Ω) ⁻¹' Set.range g := by
  have h := isPullback_fibIota f g Ω hg
  have hfst := h.isoPullback_hom_fst
  haveI : Surjective h.isoPullback.hom := inferInstance
  conv_lhs => rw [← hfst]
  have hc : ⇑(h.isoPullback.hom ≫ pullback.fst (pullback.fst f (specOver k Ω)) g) =
      ⇑(pullback.fst (pullback.fst f (specOver k Ω)) g) ∘ ⇑h.isoPullback.hom := rfl
  rw [hc, Set.range_comp, (inferInstance : Surjective h.isoPullback.hom).surj.range_eq,
    Set.image_univ, Scheme.Pullback.range_fst]

/-- Naturality in `Ω`. -/
theorem fibIota_natural (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E))) {Ω' : Type u} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') :
    fibIota f g Ω' hg ≫ xmap f φ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k E) φ).toRingHom) ≫
        fibIota f g Ω hg := by
  apply pullback.hom_ext
  · simp only [Category.assoc, xmap_fst, fibIota_fst, fibIota_fst_assoc, ← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun x => by simp)
  · simp only [Category.assoc, xmap_snd, fibIota_snd, fibIota_snd_assoc, ← Spec.map_comp]
    congr 1

/-- Residue fields: if `E → κ(q)` is surjective (i.e. `E → (E ⊗ Ω)/q` is), then
`κ(fst ι q) → κ(ι q)` is an isomorphism. -/
theorem isIso_residueFieldMap_fibIota (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E))) [IsPreimmersion g] (q : Spec (.of (E ⊗[k] Ω)))
    (hq : ∀ r : E ⊗[k] Ω, ∃ e : E, r - algebraMap E (E ⊗[k] Ω) e ∈ q.asIdeal) :
    IsIso (Scheme.Hom.residueFieldMap (pullback.fst f (specOver k Ω)) (fibIota f g Ω hg q)) := by
  haveI := isPreimmersion_fibIota f g Ω hg
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(Scheme.Hom.residueFieldMap _ _).hom.injective, ?_⟩
  set ι := fibIota f g Ω hg
  set π := pullback.fst f (specOver k Ω)
  set j := Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[k] Ω)))
  have hc := bijective_residueFieldMap_of_isPreimmersion ι q
  have hg' := bijective_residueFieldMap_of_isPreimmersion g (j q)
  have hs := surjective_residueFieldMap_specMap (algebraMap E (E ⊗[k] Ω)) q hq
  have e : ι ≫ π = j ≫ g := fibIota_fst f g Ω hg
  have h1 : (ι ≫ π).residueFieldMap q = π.residueFieldMap (ι q) ≫ ι.residueFieldMap q :=
    Scheme.residueFieldMap_comp _ _ _
  have h2 := Scheme.Hom.residueFieldMap_congr e q
  rw [Scheme.residueFieldMap_comp j g q] at h2
  have hsurj : Function.Surjective ((ι ≫ π).residueFieldMap q) := by
    rw [h2]
    refine hs.comp (hg'.2.comp ?_)
    intro z
    exact ⟨(Scheme.residueFieldCongr _).inv z, Iso.inv_hom_id_apply _ z⟩
  rw [h1] at hsurj
  intro y
  obtain ⟨x, hx⟩ := hsurj (ι.residueFieldMap q y)
  exact ⟨x, hc.1 hx⟩

end Fibre

end KLOS.Chow.N1

end
