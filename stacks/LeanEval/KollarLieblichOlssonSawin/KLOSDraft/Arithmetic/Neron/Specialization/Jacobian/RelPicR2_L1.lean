module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.SplittingField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L1Alg

set_option maxSynthPendingDepth 3

/-!
# L1 of route R2: a finite étale cover with a section (geometric part)

`exists_cover_raw` is the statement of `RelPicR2.exists_coverData` unfolded to the fields of
`CoverData` (that structure lives in `RelPicR2.lean`, which imports this file).

Proof: the generic fibre has a closed point with residue field `L/K` finite (JD-a, reproved here
because `Pieces.lean` imports `RelPicR2`).  `Y = T_{A'} → Spec A'` is locally of finite type and the
point gives `τ : Spec L → Y`; an affine open `V = Spec R ∋ τ` gives `ρ : R → L`; by
`R2L1.exists_cover` the finitely many generators of `R` lie in `B ⊂ L`, `B = A'_a[t]/(m)` finite
étale, so `ρ` factors through `B`, and `Spec B → Spec R → Y → T` is the section.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec.R2L1

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

theorem exists_splitting_field' (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) :
    haveI := isDomain_away hf
    ∃ (L : Type u) (_ : Field L) (φ : FractionRing (Localization.Away f) →+* L),
      letI : Algebra (FractionRing (Localization.Away f)) L := φ.toAlgebra
      Module.Finite (FractionRing (Localization.Away f)) L ∧
      ∃ σ : Spec (CommRingCat.of L) ⟶ T, σ ≫ π =
        Spec.map (CommRingCat.ofHom (φ.comp (algebraMap (Localization.Away f)
          (FractionRing (Localization.Away f))))) ≫ c.ι := by
  haveI := isDomain_away hf
  let g : Spec (CommRingCat.of (FractionRing (Localization.Away f))) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))) ≫ c.ι
  haveI : Nonempty (pullback π g : Scheme.{u}) :=
    (h.connected (FractionRing (Localization.Away f)) g).toNonempty
  haveI : LocallyOfFiniteType (pullback.snd π g) := by
    haveI := h.smooth
    haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
    haveI : LocallyOfFiniteType π := inferInstance
    infer_instance
  obtain ⟨x, φ, hφ, hx⟩ := SplittingField.exists_finite_point (pullback.snd π g)
  refine ⟨(pullback π g).residueField x, inferInstance, φ, hφ, ?_⟩
  refine ⟨(pullback π g).fromSpecResidueField x ≫ pullback.fst π g, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
  show _ ≫ (Spec.map _ ≫ c.ι) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

theorem exists_cover_raw [CharZero k] (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) :
    ∃ (a : Localization.Away f) (_ : a ≠ 0) (B : Type u) (_ : CommRing B)
      (_ : Algebra (Localization.Away f) B) (_ : Algebra (Localization.Away a) B)
      (_ : IsScalarTower (Localization.Away f) (Localization.Away a) B),
      IsDomain B ∧ Module.Finite (Localization.Away a) B ∧ Algebra.Etale (Localization.Away a) B ∧
      Module.FaithfullyFlat (Localization.Away a) B ∧
      ∃ σ : Spec (CommRingCat.of B) ⟶ T, σ ≫ π =
        Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) B)) ≫ c.ι := by
  classical
  haveI := isDomain_away hf
  obtain ⟨L, hL, φ, hfin, σL, hσL⟩ := exists_splitting_field' h hf c
  letI : Algebra (FractionRing (Localization.Away f)) L := φ.toAlgebra
  letI : Algebra (Localization.Away f) L := (φ.comp (algebraMap (Localization.Away f)
    (FractionRing (Localization.Away f)))).toAlgebra
  haveI : IsScalarTower (Localization.Away f) (FractionRing (Localization.Away f)) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional (FractionRing (Localization.Away f)) L := hfin
  haveI : CharZero (FractionRing (Localization.Away f)) :=
    charZero_of_injective_ringHom (f := (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))).comp (algebraMap k (Localization.Away f)))
      (RingHom.injective _)
  have hq : LocallyOfFiniteType (pullback.snd π c.ι) := by
    haveI := h.smooth
    haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
    haveI : LocallyOfFiniteType π := inferInstance
    infer_instance
  let q : pullback π c.ι ⟶ Spec (CommRingCat.of (Localization.Away f)) := pullback.snd π c.ι
  let τ : Spec (CommRingCat.of L) ⟶ pullback π c.ι :=
    pullback.lift σL (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) L))) hσL
  have hτq : τ ≫ q = Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) L)) :=
    pullback.lift_snd _ _ _
  -- an affine open `V` of `Y = T_{A'}` containing the image of `τ`
  let y₀ : Spec (CommRingCat.of L) := (default : PrimeSpectrum L)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := (pullback π c.ι).isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (τ y₀)) isOpen_univ
  have hrange : Set.range τ ⊆ Set.range (Scheme.Opens.ι V) := by
    rintro _ ⟨z, rfl⟩
    have : z = y₀ := Subsingleton.elim _ _
    subst this
    rw [Scheme.Opens.range_ι]; exact hyV
  let lft : Spec (CommRingCat.of L) ⟶ (Scheme.Opens.toScheme V) := IsOpenImmersion.lift (Scheme.Opens.ι V) τ hrange
  have hlft : lft ≫ (Scheme.Opens.ι V) = τ := IsOpenImmersion.lift_fac (Scheme.Opens.ι V) τ hrange
  let g : Spec (CommRingCat.of L) ⟶ Spec Γ(pullback π c.ι, V) := lft ≫ hV.isoSpec.hom
  let ρ : Γ(pullback π c.ι, V) ⟶ CommRingCat.of L := Spec.preimage g
  have hρ : Spec.map ρ = g := Spec.map_preimage g
  have hτ : τ = Spec.map ρ ≫ hV.fromSpec := by
    rw [hρ, ← hlft]
    simp only [g, Category.assoc, IsAffineOpen.isoSpec_hom, ← IsAffineOpen.isoSpec_inv_ι hV]
    simp
  let α : CommRingCat.of (Localization.Away f) ⟶ Γ(pullback π c.ι, V) :=
    Spec.preimage (hV.fromSpec ≫ q)
  have hα : Spec.map α = hV.fromSpec ≫ q := Spec.map_preimage _
  have hαρ : α ≫ ρ = CommRingCat.ofHom (algebraMap (Localization.Away f) L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hτq, hτ, Category.assoc, ← hα]
  haveI := hq
  have hft : α.hom.FiniteType := by
    haveI : IsOpenImmersion hV.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hV
    have : LocallyOfFiniteType (Spec.map α) := by rw [hα]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  letI : Algebra (Localization.Away f) Γ(pullback π c.ι, V) := α.hom.toAlgebra
  haveI : Algebra.FiniteType (Localization.Away f) Γ(pullback π c.ι, V) := hft
  let ρA : Γ(pullback π c.ι, V) →ₐ[Localization.Away f] L :=
    { ρ.hom with
      commutes' := fun x => by
        have := congrArg (fun m => m.hom x) hαρ
        exact this }
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (Localization.Away f)
    Γ(pullback π c.ι, V)).FG)
  obtain ⟨a, ha, B, hBc, hBa, ψ, hfinB, hetB, hffB, hψinj, hψA, hψr⟩ :=
    exists_cover (A := Localization.Away f) (L := L) (FractionRing (Localization.Away f)) (t.image ρA)
  letI : Algebra (Localization.Away f) B :=
    ((algebraMap (Localization.Away a) B).comp (algebraMap (Localization.Away f)
      (Localization.Away a))).toAlgebra
  haveI : IsScalarTower (Localization.Away f) (Localization.Away a) B :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hmem : ∀ r : Γ(pullback π c.ι, V), ρ.hom r ∈ ψ.range := by
    intro r
    have hr : r ∈ Algebra.adjoin (Localization.Away f) (t : Set Γ(pullback π c.ι, V)) := by
      rw [ht]; trivial
    have : ρA r ∈ Algebra.adjoin (Localization.Away f) ((t.image ρA : Finset L) : Set L) := by
      rw [Finset.coe_image, Algebra.adjoin_image]
      exact Subalgebra.mem_map.2 ⟨r, hr, rfl⟩
    exact hψr _ this
  let e : B ≃+* ψ.range := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun x y hxy => hψinj (congrArg Subtype.val hxy), ψ.rangeRestrict_surjective⟩
  let θ : Γ(pullback π c.ι, V) →+* B :=
    e.symm.toRingHom.comp (ρ.hom.codRestrict ψ.range hmem)
  have hψθ : ∀ r, ψ (θ r) = ρ.hom r := by
    intro r
    show (e (e.symm (ρ.hom.codRestrict ψ.range hmem r))).val = ρ.hom r
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hθα : θ.comp α.hom = algebraMap (Localization.Away f) B := by
    ext x
    apply hψinj
    rw [RingHom.comp_apply, hψθ]
    have h1 := congrArg (fun m => m.hom x) hαρ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
    exact (hψA x).symm
  refine ⟨a, ha, B, hBc, inferInstance, hBa, inferInstance, hψinj.isDomain ψ, hfinB, hetB, hffB,
    Spec.map (CommRingCat.ofHom θ) ≫ hV.fromSpec ≫ pullback.fst π c.ι, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc hV.fromSpec,
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Category.assoc]
  change Spec.map _ ≫ (hV.fromSpec ≫ q) = _
  rw [← hα, ← Spec.map_comp, ← hθα]
  rfl

end KLOS.Neron.Spec.R2L1

end
