module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericAV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilDescent
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.UniversallyOpen

set_option maxSynthPendingDepth 3

/-!
# Translation argument for the Néron extension over a Dedekind base (W2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open KLOS.MordellWeil.Weak.Spreading
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

universe u

namespace KLOS.Neron.Spec

variable {A' : Type u} [CommRing A'] [IsDedekindDomain A']

/-- `Spec V` as a scheme over `Spec A'`. -/
def specOver {V : Type u} [CommRing V] (ψ : A' →+* V) : Over (Spec (CommRingCat.of A')) :=
  Over.mk (Spec.map (CommRingCat.ofHom ψ))

theorem flat_specOver {V : Type u} [CommRing V] [IsDomain V] (ψ : A' →+* V)
    (hψ : Function.Injective ψ) : Flat (specOver ψ).hom := by
  letI := ψ.toAlgebra
  haveI : NoZeroSMulDivisors A' V := ⟨fun {a v} h => by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with h | h
    · left; exact hψ (by rw [map_zero]; exact h)
    · right; exact h⟩
  haveI : Module.Flat A' V := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).2 (by
    show RingHom.Flat ψ
    exact (RingHom.flat_algebraMap_iff (R := A') (S := V)).2 inferInstance)


section Abelian

section Generic

variable {𝒥 : Over (Spec (CommRingCat.of A'))} [GrpObj 𝒥] [IsAbelianScheme 𝒥]

theorem isDominant_specAlg : IsDominant (specAlg A' (FractionRing A')) := by
  haveI : IsDomain A' := inferInstance
  rw [isDominant_iff, denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  have h1 : closure {genericPoint (Spec (CommRingCat.of A'))} = Set.univ :=
    (genericPoint_spec (Spec (CommRingCat.of A'))).def
  rw [← h1]
  exact closure_mono (Set.singleton_subset_iff.2 ⟨_, specAlg_closedPoint⟩)

/-- The generic fibre of an abelian scheme over `A'` is schematically dense. -/
theorem isDominant_fst_generic :
    IsDominant (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) := by
  haveI := isDominant_specAlg (A' := A')
  haveI : IsSchemeTheoreticallyDominant (specAlg A' (FractionRing A')) :=
    .of_isDominant _
  haveI : IsSchemeTheoreticallyDominant (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) :=
    inferInstance
  infer_instance

theorem isReduced_left : IsReduced 𝒥.left := by
  haveI := isDominant_specAlg (A' := A')
  haveI : IsSchemeTheoreticallyDominant (specAlg A' (FractionRing A')) :=
    .of_isDominant _
  haveI : IsSchemeTheoreticallyDominant (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) :=
    inferInstance
  haveI : QuasiCompact (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) := inferInstance
  haveI : IsReduced (pullback 𝒥.hom (specAlg A' (FractionRing A'))) := by
    haveI := isAbelianVariety_generic' 𝒥
    haveI : IsIntegral (restrictGrpObj (FractionRing A') 𝒥).left := inferInstance
    exact (inferInstance : IsReduced (restrictGrpObj (FractionRing A') 𝒥).left)
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))

theorem irreducibleSpace_of_isDominant {X Y : Scheme.{u}} [IrreducibleSpace X] (f : X ⟶ Y)
    [IsDominant f] : IrreducibleSpace Y := by
  rw [irreducibleSpace_def]
  have h := (IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn
  have h2 := h.closure
  rwa [Set.image_univ, f.denseRange.closure_range] at h2

theorem isIntegral_left : IsIntegral 𝒥.left := by
  haveI := isReduced_left (𝒥 := 𝒥)
  haveI := isDominant_fst_generic (𝒥 := 𝒥)
  haveI := isAbelianVariety_generic' 𝒥
  haveI : IsIntegral (pullback 𝒥.hom (specAlg A' (FractionRing A'))) :=
    (inferInstance : IsIntegral (restrictGrpObj (FractionRing A') 𝒥).left)
  haveI : IrreducibleSpace 𝒥.left :=
    irreducibleSpace_of_isDominant (pullback.fst 𝒥.hom (specAlg A' (FractionRing A')))
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).2 ⟨inferInstance, inferInstance⟩

end Generic

variable (𝒥 : Over (Spec (CommRingCat.of A'))) [GrpObj 𝒥] [IsAbelianScheme 𝒥]

theorem abelianScheme_smooth' {W : Scheme.{u}} (G : Over W) [GrpObj G] [IsAbelianScheme G] :
    Smooth G.hom := by
  haveI : Flat G.hom := inferInstance
  haveI : LocallyOfFinitePresentation G.hom := inferInstance
  refine Smooth.of_smooth_fiberToSpecResidueField G.hom fun x => ?_
  have hv := IsAbelianScheme.fibre_isAbelianVariety (G := G) x
  exact @Stacks.Groupoids.smooth_hom (W.residueField x) _
    ((Over.pullback (W.fromSpecResidueField x)).mapGrp.obj (.mk G)).X
    ((Over.pullback (W.fromSpecResidueField x)).mapGrp.obj (.mk G)).grp hv

theorem geometricallyIrreducible_hom : GeometricallyIrreducible 𝒥.hom := by
  rw [GeometricallyIrreducible.iff_geometricallyIrreducible_fiber]
  intro s
  have hv := IsAbelianScheme.fibre_isAbelianVariety (G := 𝒥) s
  haveI := hv.toGeometricallyIntegral
  have : GeometricallyIrreducible
      ((Over.pullback ((Spec (CommRingCat.of A')).fromSpecResidueField s)).mapGrp.obj (.mk 𝒥)).X.hom :=
    inferInstance
  exact this

theorem isIntegral_tensor_specOver {V : Type u} [CommRing V] [IsDomain V] (ψ : A' →+* V) :
    IsIntegral (𝒥 ⊗ specOver ψ).left := by
  haveI := geometricallyIrreducible_hom 𝒥
  haveI : Flat 𝒥.hom := inferInstance
  haveI : LocallyOfFinitePresentation 𝒥.hom := inferInstance
  haveI : UniversallyOpen 𝒥.hom := universallyOpen_of_flat_of_locallyOfFinitePresentation _
  haveI : Smooth 𝒥.hom := abelianScheme_smooth' 𝒥
  haveI : IrreducibleSpace (specOver ψ).left :=
    (inferInstance : IrreducibleSpace (Spec (CommRingCat.of V)))
  haveI : IsReduced (specOver ψ).left := (inferInstance : IsReduced (Spec (CommRingCat.of V)))
  haveI : IrreducibleSpace ↥(pullback 𝒥.hom (specOver ψ).hom) := inferInstance
  haveI : Smooth (pullback.snd 𝒥.hom (specOver ψ).hom) := inferInstance
  haveI : IsReduced (pullback 𝒥.hom (specOver ψ).hom) :=
    isReduced_of_smooth_of_isReduced (pullback.snd 𝒥.hom (specOver ψ).hom)
  show IsIntegral (pullback 𝒥.hom (specOver ψ).hom)
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).2 ⟨inferInstance, inferInstance⟩

end Abelian

/-- **The canonical morphism `Spec 𝒪_{X,x} ⟶ X` is flat** (copied from `StacksFrontier`,
`flat_fromSpecStalk`). -/
theorem flat_fromSpecStalk' (X : Scheme.{u}) (x : X) :
    Flat (X.fromSpecStalk x) := by
  let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hx : x ∈ U := X.affineCover.covers x
  show Flat (hU.fromSpecStalk hx)
  dsimp [IsAffineOpen.fromSpecStalk]
  have hflat : (X.presheaf.germ U x hx).hom.Flat := by
    let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := Flat.SpecMap_iff.mpr hflat
  infer_instance

section Point

variable (𝒥 : Over (Spec (CommRingCat.of A'))) [GrpObj 𝒥] [IsAbelianScheme 𝒥]

/-- Every point `z` of the abelian scheme `𝒥` is the image of the closed point of a morphism
`Spec V → 𝒥` over `A'` from a valuation ring `V` containing `A'`. -/
theorem exists_valuationPoint (z : 𝒥.left) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (ψ : A' →+* V),
      Function.Injective ψ ∧ ∃ (u : (specOver ψ).left ⟶ 𝒥.left), u ≫ 𝒥.hom = (specOver ψ).hom ∧
        ∃ t : (specOver ψ).left, u t = z := by
  haveI := isIntegral_left (𝒥 := 𝒥)
  let R := 𝒥.left.presheaf.stalk z
  let K := FractionRing R
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap R K)
  let φ : R →+* A := (algebraMap R K).codRestrict A.toSubring hA
  have hφ : Function.Injective φ := fun a b h =>
    IsFractionRing.injective R K (congrArg Subtype.val h)
  let ρ' : CommRingCat.of A' ⟶ R := Spec.preimage (𝒥.left.fromSpecStalk z ≫ 𝒥.hom)
  have hρ' : Spec.map ρ' = 𝒥.left.fromSpecStalk z ≫ 𝒥.hom := Spec.map_preimage _
  have hflat : Flat (Spec.map ρ') := by
    rw [hρ']
    haveI := flat_fromSpecStalk' 𝒥.left z
    haveI : Flat 𝒥.hom := inferInstance
    infer_instance
  have hρflat : ρ'.hom.Flat := Flat.SpecMap_iff.mp hflat
  have hρinj : Function.Injective ρ'.hom := by
    algebraize [ρ'.hom]
    haveI : Module.Flat A' R := hρflat
    haveI := Module.Flat.isTorsionFree (R := A') (M := R)
    intro a b hab
    by_contra hne
    have h1 : (a - b) • (1 : R) = 0 := by
      rw [Algebra.smul_def, map_sub]
      have : algebraMap A' R a = algebraMap A' R b := hab
      rw [this, sub_self, zero_mul]
    rcases smul_eq_zero.1 h1 with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact one_ne_zero h
  refine ⟨A, inferInstance, inferInstance, inferInstance, φ.comp ρ'.hom, hφ.comp hρinj, ?_⟩
  refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ 𝒥.left.fromSpecStalk z, ?_, ?_⟩
  · show Spec.map (CommRingCat.ofHom φ) ≫ 𝒥.left.fromSpecStalk z ≫ 𝒥.hom = _
    rw [← hρ', ← Spec.map_comp]
    rfl
  · refine ⟨IsLocalRing.closedPoint A, ?_⟩
    haveI : IsLocalHom (CommRingCat.ofHom φ).hom := hloc
    show (𝒥.left.fromSpecStalk z) ((Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint A)) = z
    rw [AlgebraicGeometry.Spec_closedPoint]
    exact Scheme.fromSpecStalk_closedPoint

end Point

theorem comap_eq_of_injective {R K₁ K₂ : Type u} [CommRing R] [Field K₁] [Field K₂]
    (f₁ : R →+* K₁) (f₂ : R →+* K₂) (h₁ : Function.Injective f₁) (h₂ : Function.Injective f₂)
    (x : PrimeSpectrum K₁) (y : PrimeSpectrum K₂) :
    PrimeSpectrum.comap f₁ x = PrimeSpectrum.comap f₂ y := by
  have hx : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  have hy : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  refine PrimeSpectrum.ext ?_
  ext a
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hx, hy, Ideal.mem_bot]
  rw [← map_zero f₁, ← map_zero f₂, h₁.eq_iff, h₂.eq_iff]

section Valuative

variable (𝒥 : Over (Spec (CommRingCat.of A'))) [GrpObj 𝒥]

/-- The generic point of `Spec V` maps into the generic fibre of `𝒥`. -/
theorem valuation_generic_mem {V : Type u} [CommRing V] [IsDomain V] (ψ : A' →+* V)
    (hψ : Function.Injective ψ) (u : (specOver ψ).left ⟶ 𝒥.left)
    (hu : u ≫ 𝒥.hom = (specOver ψ).hom) (U : 𝒥.left.Opens)
    (hgen : Set.range (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) ⊆ U)
    (x : PrimeSpectrum (FractionRing V)) :
    u ((Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V)))) x) ∈ U := by
  apply hgen
  rw [Scheme.Pullback.range_fst]
  refine ⟨IsLocalRing.closedPoint (FractionRing A'), ?_⟩
  have h1 : 𝒥.hom (u (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V))) x)) =
      (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V))) ≫ (specOver ψ).hom) x := by
    rw [← hu]; rfl
  rw [h1]
  show PrimeSpectrum.comap (algebraMap A' (FractionRing A')) _ =
    PrimeSpectrum.comap ψ (PrimeSpectrum.comap (algebraMap V (FractionRing V)) x)
  rw [← PrimeSpectrum.comap_comp_apply]
  exact (comap_eq_of_injective ((algebraMap V (FractionRing V)).comp ψ)
    (algebraMap A' (FractionRing A')) ((IsFractionRing.injective V (FractionRing V)).comp hψ)
    (IsFractionRing.injective A' (FractionRing A')) x _).symm

/-- **Valuative extension.**  A morphism `m : U → P` over `A'` from an open `U ⊆ 𝒥` containing the
generic fibre, composed with a valuation-ring point `u : Spec V → 𝒥`, extends uniquely to a map
`Spec V → P` (valuative criterion for the proper `P`). -/
theorem exists_extend_along_valuation (P : Over (Spec (CommRingCat.of A'))) [GrpObj P]
    [IsAbelianScheme P] {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] (ψ : A' →+* V)
    (hψ : Function.Injective ψ) (u : (specOver ψ).left ⟶ 𝒥.left)
    (hu : u ≫ 𝒥.hom = (specOver ψ).hom) (U : 𝒥.left.Opens)
    (hgen : Set.range (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) ⊆ U)
    (m : (U : Scheme) ⟶ P.left) (hm : m ≫ P.hom = U.ι ≫ 𝒥.hom) :
    ∃ g : (specOver ψ).left ⟶ P.left, g ≫ P.hom = (specOver ψ).hom ∧
      (u ⁻¹ᵁ U).ι ≫ g = u.resLE U (u ⁻¹ᵁ U) le_rfl ≫ m := by
  let j : Spec (CommRingCat.of (FractionRing V)) ⟶ (specOver ψ).left :=
    Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V)))
  have hjU : ∀ x, u (j x) ∈ U := fun x => valuation_generic_mem 𝒥 ψ hψ u hu U hgen x
  let jU : Spec (CommRingCat.of (FractionRing V)) ⟶ (U : Scheme) :=
    IsOpenImmersion.lift U.ι (j ≫ u) (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact hjU x)
  have hjU' : jU ≫ U.ι = j ≫ u := IsOpenImmersion.lift_fac _ _ _
  have hsq : (jU ≫ m) ≫ P.hom = j ≫ Spec.map (CommRingCat.ofHom ψ) := by
    rw [Category.assoc, hm, ← Category.assoc, hjU', Category.assoc, hu]; rfl
  have hex : ValuativeCriterion.Existence P.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) P.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let sq : ValuativeCommSq P.hom :=
    { R := V
      K := FractionRing V
      i₁ := jU ≫ m
      i₂ := Spec.map (CommRingCat.ofHom ψ)
      commSq := ⟨hsq⟩ }
  obtain ⟨l, hl1, hl2⟩ := (hex sq).exists_lift
  let l' : (specOver ψ).left ⟶ P.left := l
  have hl1' : j ≫ l' = jU ≫ m := hl1
  have hl2' : l' ≫ P.hom = (specOver ψ).hom := hl2
  refine ⟨l', hl2', ?_⟩
  haveI : IsReduced (specOver ψ).left := (inferInstance : IsReduced (Spec (CommRingCat.of V)))
  let j0 : Spec (CommRingCat.of (FractionRing V)) ⟶ ((u ⁻¹ᵁ U : (specOver ψ).left.Opens) : Scheme) :=
    IsOpenImmersion.lift (u ⁻¹ᵁ U).ι j (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact hjU x)
  have hj0 : j0 ≫ (u ⁻¹ᵁ U).ι = j := IsOpenImmersion.lift_fac _ _ _
  haveI : IsDominant j := by
    rw [isDominant_iff]
    refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 ?_
    intro a ha
    have : a = 0 := (IsFractionRing.injective V (FractionRing V)) (by simpa using ha)
    simp [this]
  haveI : IsDominant (j0 ≫ (u ⁻¹ᵁ U).ι) := by rw [hj0]; infer_instance
  haveI : IsDominant j0 := IsDominant.of_comp_of_isOpenImmersion j0 (u ⁻¹ᵁ U).ι
  refine ext_of_isDominant_of_isSeparated P.hom ?_ j0 ?_
  · rw [Category.assoc, Category.assoc, hl2', hm, ← Category.assoc (Scheme.Hom.resLE u U _ le_rfl),
      Scheme.Hom.resLE_comp_ι, Category.assoc, hu]
  · have : j0 ≫ u.resLE U (u ⁻¹ᵁ U) le_rfl = jU := by
      rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hj0, hjU']
    rw [← Category.assoc, ← Category.assoc, hj0, hl1', this]

end Valuative

section Assembly

open CartesianMonoidalCategory

/-- `(x · y⁻¹) · y = x` for morphisms into a group object. -/
theorem lift_lift_inv_mul_cancel {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {Q G : C} [GrpObj G] (x y : Q ⟶ G) :
    lift (lift x (y ≫ ι[G]) ≫ μ[G]) y ≫ μ[G] = x := by
  have := inv_mul_cancel_right x y
  simpa [Hom.mul_def, Hom.inv_def] using this

/-- A flat morphism of integral schemes hitting some point... if its image contains a point `y`,
it sends the generic point to the generic point. -/
theorem genericPoint_image_of_flat {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (p : X ⟶ Y)
    [Flat p] {y : Y} (hy : y ∈ Set.range p) : p (genericPoint X) = genericPoint Y := by
  obtain ⟨x, rfl⟩ := hy
  have hgen : Specializes (genericPoint Y) (p x) := genericPoint_specializes _
  obtain ⟨x', -, hx'⟩ := (Flat.generalizingMap p) hgen
  have h1 : Specializes (genericPoint X) x' := genericPoint_specializes x'
  have h2 : Specializes (p (genericPoint X)) (p x') := h1.map p.continuous
  rw [hx'] at h2
  exact ((genericPoint_specializes (p (genericPoint X))).antisymm h2).eq.symm

end Assembly

section Main

open CartesianMonoidalCategory

variable {𝒥 P : Over (Spec (CommRingCat.of A'))} [GrpObj 𝒥] [GrpObj P]

/-- An open `U ⊆ 𝒥` as an object over `A'`. -/
def uOver (U : 𝒥.left.Opens) : Over (Spec (CommRingCat.of A')) := Over.mk (U.ι ≫ 𝒥.hom)

/-- The inclusion `U ⟶ 𝒥` over `A'`. -/
def uInc (U : 𝒥.left.Opens) : uOver U ⟶ 𝒥 := Over.homMk U.ι

/-- A morphism `U → P` over `A'`, as a morphism in `Over (Spec A')`. -/
def mOver (U : 𝒥.left.Opens) (m : (U : Scheme) ⟶ P.left) (hm : m ≫ P.hom = U.ι ≫ 𝒥.hom) :
    uOver U ⟶ P := Over.homMk m hm

variable [IsAbelianScheme 𝒥] [IsAbelianScheme P]

/-- **(W2) core.**  Local version of the translation argument. -/
theorem exists_local_extension_of_diag (U : 𝒥.left.Opens)
    (hgen : Set.range (pullback.fst 𝒥.hom (specAlg A' (FractionRing A'))) ⊆ U)
    (m : (U : Scheme) ⟶ P.left) (hm : m ≫ P.hom = U.ι ≫ 𝒥.hom)
    (z : 𝒥.left) (N : (𝒥 ⊗ 𝒥).left.Opens)
    (hz : (lift (𝟙 𝒥) (𝟙 𝒥)).left z ∈ N) (Ψ : (N : Scheme) ⟶ P.left)
    (hΨ : Ψ ≫ P.hom = N.ι ≫ (𝒥 ⊗ 𝒥).hom)
    (hdiff : ∀ (Q : Over (Spec (CommRingCat.of A'))) (a b : Q ⟶ uOver U)
      (c : Q.left ⟶ (N : Scheme)),
      c ≫ N.ι = (lift (a ≫ uInc U) (b ≫ uInc U)).left →
      c ≫ Ψ = (lift (a ≫ mOver U m hm) (b ≫ mOver U m hm ≫ ι[P]) ≫ μ[P]).left) :
    ∃ (N₀ : 𝒥.left.Opens) (_ : z ∈ N₀) (Ψ₀ : (N₀ : Scheme) ⟶ P.left),
      Ψ₀ ≫ P.hom = N₀.ι ≫ 𝒥.hom ∧
      𝒥.left.homOfLE (inf_le_left : N₀ ⊓ U ≤ N₀) ≫ Ψ₀ =
        𝒥.left.homOfLE (inf_le_right : N₀ ⊓ U ≤ U) ≫ m := by
  obtain ⟨V, _, _, _, ψ, hψ, u, hu, t₀, ht₀⟩ := exists_valuationPoint 𝒥 z
  haveI := flat_specOver ψ hψ
  obtain ⟨gt, hgt, hgtU⟩ := exists_extend_along_valuation 𝒥 P ψ hψ u hu U hgen m hm
  let Tb := specOver ψ
  let uO : Tb ⟶ 𝒥 := Over.homMk u hu
  let gtO : Tb ⟶ P := Over.homMk gt hgt
  let W := 𝒥 ⊗ Tb
  let q : W ⟶ 𝒥 ⊗ 𝒥 := lift (fst 𝒥 Tb) (snd 𝒥 Tb ≫ uO)
  let X' : W.left.Opens := q.left ⁻¹ᵁ N
  haveI hWint : IsIntegral W.left := isIntegral_tensor_specOver 𝒥 ψ
  let gam : Tb ⟶ W := lift uO (𝟙 Tb)
  have hqgam : gam ≫ q = uO ≫ lift (𝟙 𝒥) (𝟙 𝒥) := by
    simp [q, gam]
  let w₀ : W.left := gam.left t₀
  have hw₀ : w₀ ∈ X' := by
    show q.left w₀ ∈ N
    have : q.left w₀ = (lift (𝟙 𝒥) (𝟙 𝒥)).left z := by
      have := congrArg (fun f => f.left t₀) hqgam
      simp only [Over.comp_left, Scheme.Hom.comp_apply] at this
      rw [← ht₀]; exact this
    rw [this]; exact hz
  have hpw₀ : (fst 𝒥 Tb).left w₀ = z := by
    have := congrArg (fun f => f.left t₀) (lift_fst uO (𝟙 Tb))
    simp only [Over.comp_left, Scheme.Hom.comp_apply] at this
    rw [← ht₀]; exact this
  have hsw₀ : (snd 𝒥 Tb).left w₀ = t₀ := by
    have := congrArg (fun f => f.left t₀) (lift_snd uO (𝟙 Tb))
    simp only [Over.comp_left, Scheme.Hom.comp_apply, Over.id_left] at this
    exact this
  haveI : Nonempty X' := ⟨⟨w₀, hw₀⟩⟩
  haveI : IsIntegral (X' : Scheme) := inferInstance
  haveI : IsIntegral 𝒥.left := isIntegral_left (𝒥 := 𝒥)
  let p : (X' : Scheme) ⟶ 𝒥.left := X'.ι ≫ (fst 𝒥 Tb).left
  haveI : Flat p := by
    haveI : Flat (fst 𝒥 Tb).left := by
      change Flat (pullback.fst 𝒥.hom Tb.hom)
      infer_instance
    infer_instance
  let Xo : Over (Spec (CommRingCat.of A')) := Over.mk (X'.ι ≫ W.hom)
  let No : Over (Spec (CommRingCat.of A')) := Over.mk (N.ι ≫ (𝒥 ⊗ 𝒥).hom)
  let Ψo : No ⟶ P := Over.homMk Ψ hΨ
  let resq : Xo ⟶ No := Over.homMk (q.left.resLE N X' le_rfl) (by
    show _ ≫ N.ι ≫ (𝒥 ⊗ 𝒥).hom = X'.ι ≫ W.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w q])
  let sX : Xo ⟶ Tb := Over.homMk (X'.ι ≫ (snd 𝒥 Tb).left) (by
    show (X'.ι ≫ (snd 𝒥 Tb).left) ≫ Tb.hom = X'.ι ≫ W.hom
    rw [Category.assoc, Over.w (snd 𝒥 Tb)])
  let G : Xo ⟶ P := lift (resq ≫ Ψo) (sX ≫ gtO) ≫ μ[P]
  have hUne : (U : Set 𝒥.left).Nonempty :=
    ⟨_, valuation_generic_mem 𝒥 ψ hψ u hu U hgen (IsLocalRing.closedPoint (FractionRing V))⟩
  let s : (X' : Scheme) ⟶ Tb.left := X'.ι ≫ (snd 𝒥 Tb).left
  haveI : Flat s := by
    haveI : Flat (snd 𝒥 Tb).left := by
      change Flat (pullback.snd 𝒥.hom Tb.hom)
      infer_instance
    infer_instance
  haveI : IsIntegral Tb.left := (inferInstance : IsIntegral (Spec (CommRingCat.of V)))
  have hηp : p (genericPoint (X' : Scheme)) = genericPoint 𝒥.left :=
    genericPoint_image_of_flat p ⟨⟨w₀, hw₀⟩, hpw₀⟩
  have hηs : s (genericPoint (X' : Scheme)) = genericPoint Tb.left :=
    genericPoint_image_of_flat s ⟨⟨w₀, hw₀⟩, hsw₀⟩
  have hu_ne : ((u ⁻¹ᵁ U : Tb.left.Opens) : Set Tb.left).Nonempty :=
    ⟨_, valuation_generic_mem 𝒥 ψ hψ u hu U hgen (IsLocalRing.closedPoint (FractionRing V))⟩
  have hηU : genericPoint (X' : Scheme) ∈ p ⁻¹ᵁ U := by
    show p _ ∈ U
    rw [hηp]; exact KLOS.AV.weil_genericPoint_mem U hUne
  have hηu : genericPoint (X' : Scheme) ∈ s ⁻¹ᵁ (u ⁻¹ᵁ U) := by
    show u (s _) ∈ U
    show s _ ∈ u ⁻¹ᵁ U
    rw [hηs]; exact KLOS.AV.weil_genericPoint_mem (u ⁻¹ᵁ U) hu_ne
  have hg : (p ⁻¹ᵁ U).ι ≫ G.left = p.resLE U (p ⁻¹ᵁ U) le_rfl ≫ m := by
    let D : (X' : Scheme).Opens := (p ⁻¹ᵁ U) ⊓ (s ⁻¹ᵁ (u ⁻¹ᵁ U))
    have hηD : genericPoint (X' : Scheme) ∈ D := ⟨hηU, hηu⟩
    let j0 : (D : Scheme) ⟶ ((p ⁻¹ᵁ U : (X' : Scheme).Opens) : Scheme) :=
      (X' : Scheme).homOfLE (inf_le_left : D ≤ p ⁻¹ᵁ U)
    haveI : IsDominant D.ι := by
      rw [isDominant_iff, denseRange_iff_closure_range, Scheme.Opens.range_ι]
      apply Set.eq_univ_of_univ_subset
      have h1 : closure {genericPoint (X' : Scheme)} = Set.univ :=
        (genericPoint_spec (X' : Scheme)).def
      rw [← h1]
      exact closure_mono (Set.singleton_subset_iff.2 hηD)
    haveI : IsDominant (j0 ≫ (p ⁻¹ᵁ U).ι) := by
      have : j0 ≫ (p ⁻¹ᵁ U).ι = D.ι := Scheme.homOfLE_ι _ _
      rw [this]; infer_instance
    haveI : IsDominant j0 := IsDominant.of_comp_of_isOpenImmersion j0 (p ⁻¹ᵁ U).ι
    -- test objects over `D`
    let Q : Over (Spec (CommRingCat.of A')) := Over.mk (D.ι ≫ X'.ι ≫ W.hom)
    let κ : Q ⟶ Xo := Over.homMk D.ι
    let κ' : Q ⟶ W := Over.homMk (D.ι ≫ X'.ι)
    have hDp : Set.range (D.ι ≫ p) ⊆ (U : Set 𝒥.left) := by
      rintro _ ⟨x, rfl⟩
      exact x.2.1
    have hDs : Set.range (D.ι ≫ s ≫ u) ⊆ (U : Set 𝒥.left) := by
      rintro _ ⟨x, rfl⟩
      exact x.2.2
    let a_s : Q.left ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι (D.ι ≫ p) (by
      rw [Scheme.Opens.range_ι]; exact hDp)
    let b_s : Q.left ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι (D.ι ≫ s ≫ u) (by
      rw [Scheme.Opens.range_ι]; exact hDs)
    have ha_s : a_s ≫ U.ι = D.ι ≫ p := IsOpenImmersion.lift_fac _ _ _
    have hb_s : b_s ≫ U.ι = D.ι ≫ s ≫ u := IsOpenImmersion.lift_fac _ _ _
    let a' : Q ⟶ uOver U := Over.homMk a_s (by
      show a_s ≫ U.ι ≫ 𝒥.hom = D.ι ≫ X'.ι ≫ W.hom
      rw [← Category.assoc, ha_s]
      simp only [p, Category.assoc]
      rw [Over.w (fst 𝒥 Tb)])
    let b' : Q ⟶ uOver U := Over.homMk b_s (by
      show b_s ≫ U.ι ≫ 𝒥.hom = D.ι ≫ X'.ι ≫ W.hom
      rw [← Category.assoc, hb_s]
      simp only [s, Category.assoc]
      rw [hu]
      exact congrArg (fun f => D.ι ≫ X'.ι ≫ f) (Over.w (snd 𝒥 Tb)))
    let c : Q.left ⟶ (N : Scheme) := D.ι ≫ resq.left
    have hκ'q : κ' ≫ q = lift (a' ≫ uInc U) (b' ≫ uInc U) := by
      simp only [q, comp_lift]
      congr 1
      · apply Over.OverMorphism.ext
        show (D.ι ≫ X'.ι) ≫ (fst 𝒥 Tb).left = a_s ≫ U.ι
        rw [ha_s]; simp [p]
      · apply Over.OverMorphism.ext
        show (D.ι ≫ X'.ι) ≫ (snd 𝒥 Tb).left ≫ u = b_s ≫ U.ι
        rw [hb_s]; simp [s]
    have hc : c ≫ N.ι = (lift (a' ≫ uInc U) (b' ≫ uInc U)).left := by
      rw [← hκ'q]
      show (D.ι ≫ resq.left) ≫ N.ι = (D.ι ≫ X'.ι) ≫ q.left
      simp [resq]
    have hcΨ := hdiff Q a' b' c hc
    have h2 : κ ≫ resq ≫ Ψo = lift (a' ≫ mOver U m hm) (b' ≫ mOver U m hm ≫ ι[P]) ≫ μ[P] := by
      apply Over.OverMorphism.ext
      exact hcΨ
    have h3 : κ ≫ sX ≫ gtO = b' ≫ mOver U m hm := by
      apply Over.OverMorphism.ext
      let sD : Q.left ⟶ ((u ⁻¹ᵁ U : Tb.left.Opens) : Scheme) :=
        IsOpenImmersion.lift (u ⁻¹ᵁ U).ι (D.ι ≫ s) (by
          rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact x.2.2)
      have hsD : sD ≫ (u ⁻¹ᵁ U).ι = D.ι ≫ s := IsOpenImmersion.lift_fac _ _ _
      have hsD2 : sD ≫ u.resLE U (u ⁻¹ᵁ U) le_rfl = b_s := by
        rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hsD, hb_s]
        rfl
      show D.ι ≫ (X'.ι ≫ (snd 𝒥 Tb).left) ≫ gt = b_s ≫ m
      calc D.ι ≫ (X'.ι ≫ (snd 𝒥 Tb).left) ≫ gt = (D.ι ≫ s) ≫ gt := by simp [s]
        _ = (sD ≫ (u ⁻¹ᵁ U).ι) ≫ gt := by rw [hsD]
        _ = b_s ≫ m := by rw [Category.assoc, hgtU, ← Category.assoc, hsD2]
    have h4 : κ ≫ G = a' ≫ mOver U m hm := by
      show κ ≫ (lift (resq ≫ Ψo) (sX ≫ gtO) ≫ μ[P]) = _
      rw [← Category.assoc, comp_lift, h2, h3]
      exact lift_lift_inv_mul_cancel (a' ≫ mOver U m hm) (b' ≫ mOver U m hm)
    have h5 : D.ι ≫ G.left = a_s ≫ m := congrArg (fun f => f.left) h4
    refine ext_of_isDominant_of_isSeparated P.hom ?_ j0 ?_
    · rw [Category.assoc, Category.assoc, Over.w G, hm, ← Category.assoc (Scheme.Hom.resLE p U _ le_rfl),
        Scheme.Hom.resLE_comp_ι]
      show _ ≫ X'.ι ≫ W.hom = _
      simp only [p, Category.assoc]
      rw [Over.w (fst 𝒥 Tb)]
    · have hj : j0 ≫ (p ⁻¹ᵁ U).ι = D.ι := Scheme.homOfLE_ι _ _
      have e : j0 ≫ p.resLE U (p ⁻¹ᵁ U) le_rfl = a_s := by
        rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hj, ha_s]
      rw [← Category.assoc, hj, h5, ← Category.assoc, e]
  obtain ⟨N₀, hzN₀, Ψ₀, h1, h2⟩ := KLOS.AV.descent_local_extension_of_mem_range 𝒥.hom P.hom p U hUne m hm
    G.left hg z ⟨⟨w₀, hw₀⟩, by
      show (fst 𝒥 Tb).left ((X').ι ⟨w₀, hw₀⟩) = z
      exact hpw₀⟩
  exact ⟨N₀, hzN₀, Ψ₀, h1, h2⟩

end Main

end KLOS.Neron.Spec
end
