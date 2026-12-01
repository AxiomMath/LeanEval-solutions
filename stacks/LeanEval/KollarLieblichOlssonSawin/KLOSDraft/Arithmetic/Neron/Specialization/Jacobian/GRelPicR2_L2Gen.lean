module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L2Cls
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJGeneric

set_option maxSynthPendingDepth 3

/-!
# L2 (generic Poincaré bundle): the Abel–Jacobi map on `T_ψ` and the core statement
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G.R2.L2.Gen

section Aj

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
  [IsDomain (Ab)] (c : Chart p Ab) (c' : Chart p Ab') (π : T ⟶ U)
  (g : Ab →+* Ab')
  (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
  (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
    (FractionRing (Ab)))))
  {L : Type u} [Field L]

/-- `(T_K)_L ≅ T_ψ` for `ψ : A' → L`, `φ : K → L` with `φ ∘ κ = ψ ∘ g`. -/
def extIso (ψ : Ab' →+* L) (φ : FractionRing (Ab) →+* L)
    (hφ : φ.comp (algebraMap (Ab) (FractionRing (Ab))) =
      ψ.comp g) :
    extCurve (baseFibreπ c π (algebraMap (Ab)
      (FractionRing (Ab)))) φ ≅ pullback π (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι) :=
  (fibreExtIso c π (algebraMap (Ab) (FractionRing (Ab))) φ).trans
    (pullback.congrHom rfl (by
        rw [hc, ← Category.assoc, ← Spec.map_comp, hφ]; rfl))

theorem extIso_hom_comp (ψ : Ab' →+* L)
    (φ : FractionRing (Ab) →+* L)
    (hφ : φ.comp (algebraMap (Ab) (FractionRing (Ab))) =
      ψ.comp g) :
    (extIso c c' π g hc ψ φ hφ).hom ≫ pullback.snd π (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι) =
      pullback.snd (pullback.snd π (Spec.map (CommRingCat.ofHom
        (algebraMap (Ab) (FractionRing (Ab)))) ≫ c.ι))
        (Spec.map (CommRingCat.ofHom φ)) := by
  unfold extIso
  erw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
  exact fibreExtIso_hom_comp c π _ φ

/-- The Abel–Jacobi map of `G` on `Pic⁰(T_ψ)`. -/
def Aj (ψ : Ab' →+* L) (φ : FractionRing (Ab) →+* L)
    (hφ : φ.comp (algebraMap (Ab) (FractionRing (Ab))) =
      ψ.comp g) (hφE : EssFT φ) :
    Multiplicative (picDegZero (baseFibreπ c' π ψ)) →* PtsAt G.J φ :=
  (G.aj φ hφE).comp (picDegZeroEquiv (extIso c c' π g hc ψ φ hφ : _ ≅ baseFibre c' π ψ)
    (baseFibreπ c' π ψ) _
    (extIso_hom_comp c c' π g hc ψ φ hφ)).toMonoidHom

end Aj


section Ess

variable {k : Type u} [Field k] {U : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
  (c : Chart p Ab) (c' : Chart p Ab')
  (g : Ab →+* Ab')
  (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)

include hc in
theorem g_comp_algebraMap :
    g.comp (algebraMap k (Ab)) = algebraMap k (Ab') := by
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap k (Ab'))) =
      Spec.map (CommRingCat.ofHom (g.comp (algebraMap k (Ab)))) := by
    rw [← c'.comp, hc, Category.assoc, c.comp, ← Spec.map_comp]; rfl
  have h2 := Spec.map_inj.1 h1
  exact (congrArg CommRingCat.Hom.hom h2).symm


include hc in
theorem essFT_phi {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ)
    (φ : FractionRing (Ab) →+* L)
    (hφ : φ.comp (algebraMap (Ab) (FractionRing (Ab))) =
      ψ.comp g) : EssFT φ := by
  letI : Algebra (Ab') L := ψ.toAlgebra
  letI : Algebra (FractionRing (Ab)) L := φ.toAlgebra
  letI : Algebra k L := (ψ.comp (algebraMap k (Ab'))).toAlgebra
  haveI : Algebra.EssFiniteType (Ab') L := hψ
  haveI : Algebra.EssFiniteType k (Ab') :=
    inferInstance
  haveI : IsScalarTower k (Ab') L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k (Ab') L
  haveI : IsScalarTower k (FractionRing (Ab)) L :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      have h1 := RingHom.congr_fun hφ (algebraMap k (Ab) x)
      have h2 := RingHom.congr_fun (g_comp_algebraMap c c' g hc) x
      change ψ (algebraMap k (Ab') x) =
        φ (algebraMap k (FractionRing (Ab)) x)
      rw [← h2]
      exact (h1.trans rfl).symm)
  exact Algebra.EssFiniteType.of_comp k (FractionRing (Ab)) L

end Ess


section Good

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
  [IsDomain (Ab)] (c : Chart p Ab) (c' : Chart p Ab') (π : T ⟶ U)
  (g : Ab →+* Ab')
  (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
  (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
    (FractionRing (Ab)))))
  (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
  (E : GenericIso c π G g 𝒥)
  {R : Type u} [CommRing R] [Algebra (Ab') R]

/-- **The core statement**: `PB` classifies `E`: `aj_G (b^*PB) = E b` (and `b^*PB ∈ Pic⁰`). -/
def CoreSpec (PB : (prodScheme c' π 𝒥 R).picardGroup) : Prop :=
  ∀ {L : Type u} [Field L] (β : R →+* L) (ψ : Ab' →+* L)
    (hβ : β.comp (algebraMap (Ab') R) = ψ)
    (φ : FractionRing (Ab) →+* L)
    (hφ : φ.comp (algebraMap (Ab) (FractionRing (Ab))) =
      ψ.comp g) (hφE : EssFT φ) (b : PtsAt 𝒥 ψ),
    ∃ hmem : clsFor c' π 𝒥 PB β ψ hβ b ∈ picDegZero (baseFibreπ c' π ψ),
      Aj c c' π g hc G ψ φ hφ hφE (Multiplicative.ofAdd ⟨_, hmem⟩) = E.e ψ φ hφ b

/-- **AJ-compatibility of a Poincaré bundle** `PB` on `T_R ×_R 𝒥_R`: at every generic field point
`β : R → L` (`β ∘ ψ₀` injective), for every `ψ = β ∘ ψ₀`, every `φ : Frac Ab → L` over `ψ ∘ g`
(`EssFT φ`) and every `b ∈ 𝒥(ψ)`, the class `b^*PB` lies in `Pic⁰(T_ψ)` and
`aj_G(b^*PB) = E.e b` (so `aj_β ∘ cls_β = id` after transport along `E`). -/
def AJCompat (PB : (prodScheme c' π 𝒥 R).picardGroup) : Prop :=
  ∀ {L : Type u} [Field L] (β : R →+* L),
    Function.Injective (β.comp (algebraMap (Ab') R)) →
    ∀ (ψ : Ab' →+* L) (hβ : β.comp (algebraMap (Ab') R) = ψ)
    (φ : FractionRing (Ab) →+* L)
    (hφ : φ.comp (algebraMap (Ab) (FractionRing (Ab))) =
      ψ.comp g) (hφE : EssFT φ) (b : PtsAt 𝒥 ψ),
    ∃ hmem : clsFor c' π 𝒥 PB β ψ hβ b ∈ picDegZero (baseFibreπ c' π ψ),
      Aj c c' π g hc G ψ φ hφ hφE (Multiplicative.ofAdd ⟨_, hmem⟩) = E.e ψ φ hφ b

theorem AJCompat_of_core {PB : (prodScheme c' π 𝒥 R).picardGroup}
    (hcore : CoreSpec c c' π g hc G 𝒥 E PB) : AJCompat c c' π g hc G 𝒥 E PB :=
  fun β _ ψ hβ φ hφ hφE b => hcore β ψ hβ φ hφ hφE b

end Good


section GoodOfCore

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
  [IsDomain (Ab)] [IsDomain (Ab')]
  (c : Chart p Ab) (c' : Chart p Ab') (π : T ⟶ U)
  (g : Ab →+* Ab') (hg : Function.Injective g)
  (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
  (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
    (FractionRing (Ab)))))
  (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
  (E : GenericIso c π G g 𝒥)
  {R : Type u} [CommRing R] [Algebra (Ab') R]
  (ρ1 : FractionRing (Ab') →+* R)
  (hρ1 : ρ1.comp (algebraMap (Ab') (FractionRing (Ab'))) =
    algebraMap (Ab') R)
  (σ : Spec (CommRingCat.of R) ⟶ T)
  (hσ : σ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap (Ab') R)) ≫ c'.ι)
  (PB : (prodScheme c' π 𝒥 R).picardGroup) (hcore : CoreSpec c c' π g hc G 𝒥 E PB)

include hg hρ1 in
theorem exists_phi {L : Type u} [Field L] (β : R →+* L) :
    ∃ φ : FractionRing (Ab) →+* L,
      φ.comp (algebraMap (Ab) (FractionRing (Ab))) =
        (β.comp (algebraMap (Ab') R)).comp g := by
  have h1 : Function.Injective ((β.comp (algebraMap (Ab') R)).comp g) := by
    have : β.comp (algebraMap (Ab') R) =
        (β.comp ρ1).comp (algebraMap (Ab') (FractionRing (Ab'))) := by
      rw [RingHom.comp_assoc, hρ1]
    rw [this]
    exact (((β.comp ρ1).injective).comp (IsFractionRing.injective _ _)).comp hg
  exact ⟨IsFractionRing.lift h1, RingHom.ext fun x => IsFractionRing.lift_algebraMap h1 x⟩

include hσ in
theorem exists_section {L : Type u} [Field L] (β : R →+* L) :
    ∃ τ : Spec (CommRingCat.of L) ⟶ baseFibre c' π (β.comp (algebraMap (Ab') R)),
      τ ≫ baseFibreπ c' π (β.comp (algebraMap (Ab') R)) = 𝟙 _ := by
  refine ⟨pullback.lift (Spec.map (CommRingCat.ofHom β) ≫ σ) (𝟙 _) ?_, pullback.lift_snd _ _ _⟩
  rw [Category.assoc, hσ, Category.id_comp, ← Category.assoc, ← Spec.map_comp]
  rfl


include hg hρ1 hσ hcore in
theorem good_of_core {L : Type u} [Field L] (β : R →+* L)
    (hess : EssFT (β.comp (algebraMap (Ab') R))) :
    GoodAt c' π 𝒥 PB β := by
  set ψ := β.comp (algebraMap (Ab') R) with hψ
  obtain ⟨φ, hφ⟩ := exists_phi g hg ρ1 hρ1 β
  have hφE : EssFT φ := essFT_phi c c' g hc ψ hess φ hφ
  obtain ⟨τ, hτ⟩ := exists_section c' π σ hσ β
  have hAinj : Function.Injective (Aj c c' π g hc G ψ φ hφ hφE) :=
    (G.aj_injective φ hφE).comp (picDegZeroEquiv _ _ _ _).injective
  have hAsurj : Function.Surjective (Aj c c' π g hc G ψ φ hφ hφE) := by
    refine (G.aj_surjective φ hφE ⟨τ ≫ (extIso c c' π g hc ψ φ hφ).inv, ?_⟩).comp
      (picDegZeroEquiv _ _ _ _).surjective
    have h1 := (Iso.inv_comp_eq (extIso c c' π g hc ψ φ hφ)).2
      (extIso_hom_comp c c' π g hc ψ φ hφ).symm
    exact (Category.assoc _ _ _).trans ((congrArg (fun m => τ ≫ m) h1).trans hτ)
  have H := fun b => hcore β ψ rfl φ hφ hφE b
  have Hm : ∀ b, cls c' π 𝒥 PB β b ∈ picDegZero (baseFibreπ c' π ψ) := fun b => (H b).1
  have HE : ∀ b, Aj c c' π g hc G ψ φ hφ hφE (Multiplicative.ofAdd ⟨cls c' π 𝒥 PB β b, Hm b⟩) =
      E.e ψ φ hφ b := fun b => (H b).2
  refine ⟨Hm, ?_, ?_, ?_⟩
  · intro b b'
    have : (⟨cls c' π 𝒥 PB β (b * b'), Hm _⟩ : picDegZero (baseFibreπ c' π ψ)) =
        ⟨cls c' π 𝒥 PB β b, Hm b⟩ + ⟨cls c' π 𝒥 PB β b', Hm b'⟩ := by
      apply Multiplicative.ofAdd.injective
      apply hAinj
      rw [HE, ofAdd_add, map_mul, map_mul, HE, HE]
    exact congrArg Subtype.val this
  · intro b b' h
    apply (E.e ψ φ hφ).injective
    rw [← HE b, ← HE b']
    congr 2
    exact Subtype.ext h
  · intro x hx
    refine ⟨(E.e ψ φ hφ).symm (Aj c c' π g hc G ψ φ hφ hφE (Multiplicative.ofAdd ⟨x, hx⟩)), ?_⟩
    have h2 := hAinj (a₂ := Multiplicative.ofAdd ⟨x, hx⟩) ((HE _).trans (MulEquiv.apply_symm_apply _ _))
    exact congrArg Subtype.val (Multiplicative.ofAdd.injective h2)


include hg hρ1 hcore in
theorem inv_of_core {L : Type u} [Field L] (β β' : R →+* L) (ψ : Ab' →+* L)
    (hβ : β.comp (algebraMap (Ab') R) = ψ)
    (hβ' : β'.comp (algebraMap (Ab') R) = ψ) (hess : EssFT ψ)
    (b : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB β ψ hβ b = clsFor c' π 𝒥 PB β' ψ hβ' b := by
  obtain ⟨φ, hφ⟩ := exists_phi g hg ρ1 hρ1 β
  rw [hβ] at hφ
  have hφE : EssFT φ := essFT_phi c c' g hc ψ hess φ hφ
  obtain ⟨m1, e1⟩ := hcore β ψ hβ φ hφ hφE b
  obtain ⟨m2, e2⟩ := hcore β' ψ hβ' φ hφ hφE b
  have hAinj : Function.Injective (Aj c c' π g hc G ψ φ hφ hφE) :=
    (G.aj_injective φ hφE).comp (picDegZeroEquiv _ _ _ _).injective
  have := hAinj (e1.trans e2.symm)
  exact congrArg Subtype.val (Multiplicative.ofAdd.injective this)

end GoodOfCore


section Cover

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
  {c' : Chart p Ab'} {π : T ⟶ U}

/-- `B_K = B ⊗_{A'} Frac A'` (same as `L2.BK`). -/
abbrev BKc (cov : CoverData c' π) : Type u :=
  Localization (Algebra.algebraMapSubmonoid cov.B (nonZeroDivisors (Ab')))

variable [IsDomain (Ab')] (cov : CoverData c' π)

/-- The `Frac A'`-algebra structure of `B_K`. -/
theorem exists_rho1 : ∃ ρ1 : FractionRing (Ab') →+* BKc cov,
    ρ1.comp (algebraMap (Ab') (FractionRing (Ab'))) =
      algebraMap (Ab') (BKc cov) := by
  refine ⟨IsLocalization.lift (M := nonZeroDivisors (Ab'))
    (g := algebraMap (Ab') (BKc cov)) ?_, IsLocalization.lift_comp _⟩
  intro y
  have h : algebraMap (Ab') (BKc cov) y =
      algebraMap cov.B (BKc cov) (algebraMap (Ab') cov.B y) :=
    IsScalarTower.algebraMap_apply _ cov.B _ _
  rw [h]
  exact IsLocalization.map_units (BKc cov)
    (⟨algebraMap (Ab') cov.B y, Submonoid.mem_map_of_mem _ y.2⟩ :
      Algebra.algebraMapSubmonoid cov.B (nonZeroDivisors (Ab')))


/-- The section of `T → U` over `Spec B_K`. -/
def σK : Spec (CommRingCat.of (BKc cov)) ⟶ T :=
  Spec.map (CommRingCat.ofHom (algebraMap cov.B (BKc cov))) ≫ cov.σ

theorem σK_comp : σK cov ≫ π =
    Spec.map (CommRingCat.ofHom (algebraMap (Ab') (BKc cov))) ≫ c'.ι := by
  unfold σK
  rw [Category.assoc, cov.hσ, ← Category.assoc, ← Spec.map_comp]
  congr 2

end Cover



end KLOS.Neron.Spec.G.R2.L2.Gen

end
