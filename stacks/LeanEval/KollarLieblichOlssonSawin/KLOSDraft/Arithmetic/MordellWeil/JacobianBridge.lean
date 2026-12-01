module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.JacobianBridgeSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Albanese
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardFunctorRepresentable
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.RigidifiedPicardDegree
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.FibreDegreeAdditive

set_option maxSynthPendingDepth 3

/-!
# The bridge `jacobianGrp ⇄ functorZero`

For a pointed smooth projective geometrically irreducible curve `(C, f, σ)` over any field `L`,
`exists_iso_functorZero` gives an isomorphism of group-valued functors on `Over (Spec L)`
`yonedaGrp.obj (jacobianGrp B hX hk fb σ hσ).X ≅ Stacks.RigidifiedPicard.functorZero f hdim σ hσ`.

Construction (`Bridge.Φ`): `Φ_T(a) = a^* u` for the universal element `u` of `Pic⁰_{C/L,σ}` over
the Jacobian, `u` = the preimage under `toSite` (`PicardFunctorRepresentable`) of the class
classified by `𝟙_J`.  On test schemes in the big site `Φ_T` is the composite of
`jacobianHomAddEquiv` and the inverse of the bijection `toSite` (degrees match by
`fibreDegree_toSite_eq`); it is multiplicative there, hence on `J × J` and on every `T` (`Φ_mul`).
Test schemes outside the big site are handled by Zariski descent (`bijective_of_affine`, both sides
being sheaves); the only unproved input is bijectivity for *affine* test schemes outside the big
site (`Φ_bijective_affine_large`, a continuity statement).

`exists_albanese_jacobian_aux` combines this with `KLOS.AV.jacobian_albanese`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory Stacks.PicardFunctor Stacks.RigidifiedPicard Opposite
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Jacobian.Bridge

variable {L : Type u} [Field L] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of L))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve L (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety L (B.inclusion.map fb)]
  (σ : Spec (.of L) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)
  [LocallyOfFiniteType (B.inclusion.map fb)]
  [Flat (B.inclusion.map fb)] [LocallyOfFinitePresentation (B.inclusion.map fb)]
  [SmoothOfRelativeDimension 1 (B.inclusion.map fb)]
  [(picardFunctor B hX hk fb).IsRepresentable]
  (hdim : ∀ s, topologicalKrullDim ↥((B.inclusion.map fb).fiber s) ≤ 1)

section Affine

variable (S : Scheme.{u})

theorem mem_over_of_affine (T : Over S) (R : Sieve T)
    (h : ∀ (Z : Over S) (_ : IsAffine Z.left) (g : Z ⟶ T) (_ : IsOpenImmersion g.left), R g) :
    R ∈ (Scheme.zariskiTopology.over S) T := by
  rw [GrothendieckTopology.mem_over_iff]
  refine GrothendieckTopology.superset_covering _ ?_ T.left.affineCover.mem_grothendieckTopology
  rintro Y f ⟨Z, a, g, ⟨j⟩, rfl⟩
  rw [Sieve.overEquiv_iff]
  have hA : IsAffine (T.left.affineCover.X j) := inferInstance
  have hO : IsOpenImmersion (T.left.affineCover.f j) := inferInstance
  have := h (Over.mk (T.left.affineCover.f j ≫ T.hom)) hA
    (Over.homMk (T.left.affineCover.f j)) hO
  have h2 := R.downward_closed this
    (show Over.mk ((a ≫ T.left.affineCover.f j) ≫ T.hom) ⟶ Over.mk (T.left.affineCover.f j ≫ T.hom)
      from Over.homMk a (by simp))
  exact h2

theorem bijective_of_affine {F G : (Over S)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (Scheme.zariskiTopology.over S) F)
    (hG : Presheaf.IsSheaf (Scheme.zariskiTopology.over S) G) (φ : F ⟶ G)
    (h : ∀ Z : Over S, IsAffine Z.left → Function.Bijective (φ.app (op Z)))
    (T : Over S) : Function.Bijective (φ.app (op T)) := by
  have hinj : Presheaf.IsLocallyInjective (Scheme.zariskiTopology.over S) φ := by
    refine ⟨fun {T} x y hxy => ?_⟩
    refine mem_over_of_affine S T.unop _ fun Z hZ g hg => ?_
    rw [Presheaf.equalizerSieve_apply]
    apply (h Z hZ).1
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]
  have hsurj : Presheaf.IsLocallySurjective (Scheme.zariskiTopology.over S) φ := by
    refine ⟨fun {T} z => ?_⟩
    refine mem_over_of_affine S T _ fun Z hZ g hg => ?_
    obtain ⟨a, ha⟩ := (h Z hZ).2 (G.map g.op z)
    exact ⟨a, by simpa using ha⟩
  let φ' : (⟨F, hF⟩ : Sheaf (Scheme.zariskiTopology.over S) (Type u)) ⟶ ⟨G, hG⟩ := ⟨φ⟩
  have : IsIso φ' := (Sheaf.isLocallyBijective_iff_isIso φ').1 ⟨hinj, hsurj⟩
  have h2 : IsIso φ := (sheafToPresheaf _ _).map_isIso φ'
  have h3 : IsIso (φ.app (op T)) := inferInstance
  exact (isIso_iff_bijective _).1 h3

end Affine

theorem fibreDegree_toSite_eq (T : BigFppfOver B (Spec (.of L)) hk)
    (x : (functor (B.inclusion.map fb) σ hσ ⋙ forget GrpCat).obj (op (siteOver B hk T)))
    (t : (BigFppfOver.toScheme B (Spec (.of L)) hk).obj T) :
    curveFibreDegree B hX hk fb σ hσ T (toSite B hX hk fb σ hσ T x) t =
      degree (B.inclusion.map fb) hdim (siteOver B hk T)
        (Multiplicative.toAdd x : group (B.inclusion.map fb) σ hσ (siteOver B hk T)) t := by
  unfold toSite curveFibreDegree
  rw [fibreDegree_toPicardFunctorHom, degree_apply, relativeInvertibleDegreeHomAt_apply,
    invertibleCurveDegreeHom_apply]
  unfold Stacks.PicardCurve.fibreClassDegree
  rw [Stacks.PicardCurve.classDegree_eq]
  rfl

/-- `Pic⁰_{C/L,σ}` as a functor on all `L`-schemes. -/
abbrev G0 : (Over (Spec (.of L)))ᵒᵖ ⥤ GrpCat.{u} :=
  functorZero (B.inclusion.map fb) hdim σ hσ

/-- The inclusion `Pic⁰_{C/L,σ}(T) ⊆ Pic_{C/L,σ}(T)`. -/
def incl0 (T : Over (Spec (.of L)))
    (x : (G0 B hX hk fb σ hσ hdim).obj (op T)) :
    Multiplicative (group (B.inclusion.map fb) σ hσ T) :=
  Multiplicative.ofAdd
    ((Multiplicative.toAdd x : groupZero (B.inclusion.map fb) hdim σ hσ T) :
      group (B.inclusion.map fb) σ hσ T)

/-- A rigidified degree-zero class on a site object, as a degree-zero point of the Picard
functor. -/
def zeroToSite (T : BigFppfOver B (Spec (.of L)) hk)
    (x : (G0 B hX hk fb σ hσ hdim).obj (op (siteOver B hk T))) :
    degreeZeroAddSubgroup B hX hk fb σ hσ T :=
  ⟨toSite B hX hk fb σ hσ T (incl0 B hX hk fb σ hσ hdim _ x), fun t =>
    (fibreDegree_toSite_eq B hX hk fb σ hσ hdim T _ t).trans
      ((mem_groupZero_iff _ hdim σ hσ _ _).1 (Multiplicative.toAdd x).2 t)⟩

theorem toSite_mul (T : BigFppfOver B (Spec (.of L)) hk)
    (x y : Multiplicative (group (B.inclusion.map fb) σ hσ (siteOver B hk T))) :
    toSite B hX hk fb σ hσ T (x * y) =
      toSite B hX hk fb σ hσ T x + toSite B hX hk fb σ hσ T y := by
  unfold toSite
  change Stacks.PicardFunctor.toPicardFunctorHom B hX hk fb T (smallEquiv _
    ((Multiplicative.toAdd x + Multiplicative.toAdd y :
      group (B.inclusion.map fb) σ hσ (siteOver B hk T)) :
      Stacks.Picard.smallOfScheme (bc (B.inclusion.map fb) (siteOver B hk T)))) = _
  rw [AddSubgroup.coe_add, map_add, map_add]

theorem zeroToSite_mul (T : BigFppfOver B (Spec (.of L)) hk)
    (x y : (G0 B hX hk fb σ hσ hdim).obj (op (siteOver B hk T))) :
    zeroToSite B hX hk fb σ hσ hdim T (x * y) =
      zeroToSite B hX hk fb σ hσ hdim T x + zeroToSite B hX hk fb σ hσ hdim T y :=
  Subtype.ext (toSite_mul B hX hk fb σ hσ T (incl0 B hX hk fb σ hσ hdim _ x)
    (incl0 B hX hk fb σ hσ hdim _ y))

variable (hO : ∀ U : Over (Spec (.of L)),
  IsIso (bcProj (B.inclusion.map fb) U).toLRSHom.toHom.c)

include hO in
theorem zeroToSite_bijective (T : BigFppfOver B (Spec (.of L)) hk) :
    Function.Bijective (zeroToSite B hX hk fb σ hσ hdim T) := by
  have hb := toSite_bijective B hX hk fb σ hσ (fun U => hO (siteOver B hk U)) T
  refine ⟨fun x y hxy => ?_, fun ξ => ?_⟩
  · have h1 := hb.1 (congrArg Subtype.val hxy)
    exact Multiplicative.toAdd.injective (Subtype.ext (Multiplicative.ofAdd.injective h1))
  · obtain ⟨z, hz⟩ := hb.2 ξ.1
    have hzmem : (Multiplicative.toAdd z : group (B.inclusion.map fb) σ hσ (siteOver B hk T)) ∈
        groupZero (B.inclusion.map fb) hdim σ hσ (siteOver B hk T) := by
      rw [mem_groupZero_iff]
      intro t
      rw [← fibreDegree_toSite_eq B hX hk fb σ hσ hdim T z t, hz]
      exact ξ.2 t
    refine ⟨Multiplicative.ofAdd ⟨_, hzmem⟩, Subtype.ext hz⟩

theorem zeroToSite_map {T U : BigFppfOver B (Spec (.of L)) hk} (g : T ⟶ U)
    (x : (G0 B hX hk fb σ hσ hdim).obj (op (siteOver B hk U))) :
    zeroToSite B hX hk fb σ hσ hdim T ((G0 B hX hk fb σ hσ hdim).map (siteHom B hk g).op x) =
      degreeZeroMap B hX hk fb σ hσ g (zeroToSite B hX hk fb σ hσ hdim U x) :=
  Subtype.ext (toSite_naturality B hX hk fb σ hσ g (incl0 B hX hk fb σ hσ hdim _ x))

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts

/-- The degree-zero component of the Picard scheme, as an object of the site. -/
abbrev T0 : BigFppfOver B (Spec (.of L)) hk := picardSchemeDegreeComponent B hX hk fb σ hσ 0

include hO in
/-- The universal element of `Pic⁰_{C/L,σ}` over the Jacobian. -/
def univ : (G0 B hX hk fb σ hσ hdim).obj (op (jacobianGrp B hX hk fb σ hσ).X) :=
  (Equiv.ofBijective _ (zeroToSite_bijective B hX hk fb σ hσ hdim hO (T0 B hX hk fb σ hσ))).symm
    (jacobianHomAddEquiv B hX hk fb σ hσ (T0 B hX hk fb σ hσ) (Additive.ofMul (𝟙 _)))

/-- The comparison map `Hom(T, J) → Pic⁰_{C/L,σ}(T)`. -/
def Φ (T : Over (Spec (.of L))) (a : T ⟶ (jacobianGrp B hX hk fb σ hσ).X) :
    (G0 B hX hk fb σ hσ hdim).obj (op T) :=
  (G0 B hX hk fb σ hσ hdim).map a.op (univ B hX hk fb σ hσ hdim hO)

include hO in
theorem zeroToSite_Φ (T : BigFppfOver B (Spec (.of L)) hk)
    (a : (Over.post (X := B.obj hk) B.inclusion).obj T ⟶ (jacobianGrp B hX hk fb σ hσ).X) :
    zeroToSite B hX hk fb σ hσ hdim T (Φ B hX hk fb σ hσ hdim hO _ a) =
      jacobianHomAddEquiv B hX hk fb σ hσ T (Additive.ofMul a) := by
  haveI := preservesFiniteProducts_overPost_bigFppfInclusion B (Spec (.of L)) hk
  let hF := fullyFaithful_overPost_bigFppfInclusion B (Spec (.of L)) hk
  obtain ⟨g, rfl⟩ := hF.map_surjective a
  have h1 := zeroToSite_map B hX hk fb σ hσ hdim g (univ B hX hk fb σ hσ hdim hO)
  have h2 := jacobianHomAddEquiv_comp B hX hk fb σ hσ g (𝟙 _)
  simp only [Category.comp_id] at h2
  refine h1.trans ?_
  refine Eq.trans (congrArg (degreeZeroMap B hX hk fb σ hσ g) ?_) h2.symm
  exact (Equiv.ofBijective _ (zeroToSite_bijective B hX hk fb σ hσ hdim hO
    (T0 B hX hk fb σ hσ))).apply_symm_apply _

include hO in
theorem Φ_bijective_site (T : BigFppfOver B (Spec (.of L)) hk) :
    Function.Bijective (Φ B hX hk fb σ hσ hdim hO ((Over.post (X := B.obj hk) B.inclusion).obj T)) := by
  have hz := zeroToSite_bijective B hX hk fb σ hσ hdim hO T
  have hj := (jacobianHomAddEquiv B hX hk fb σ hσ T).bijective
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · have h := congrArg (zeroToSite B hX hk fb σ hσ hdim T) hab
    have h' := (zeroToSite_Φ B hX hk fb σ hσ hdim hO T a).symm.trans
      (h.trans (zeroToSite_Φ B hX hk fb σ hσ hdim hO T b))
    exact Additive.ofMul.injective (hj.1 h')
  · obtain ⟨a, ha⟩ := hj.2 (zeroToSite B hX hk fb σ hσ hdim T z)
    refine ⟨Additive.toMul a, hz.1 ?_⟩
    exact (zeroToSite_Φ B hX hk fb σ hσ hdim hO T (Additive.toMul a)).trans ha

include hO in
theorem Φ_mul_site (T : BigFppfOver B (Spec (.of L)) hk)
    (a b : (Over.post (X := B.obj hk) B.inclusion).obj T ⟶ (jacobianGrp B hX hk fb σ hσ).X) :
    Φ B hX hk fb σ hσ hdim hO _ (a * b) =
      Φ B hX hk fb σ hσ hdim hO _ a * Φ B hX hk fb σ hσ hdim hO _ b := by
  have hz := zeroToSite_bijective B hX hk fb σ hσ hdim hO T
  apply hz.1
  refine (zeroToSite_Φ B hX hk fb σ hσ hdim hO T (a * b)).trans ?_
  refine Eq.trans ?_ (zeroToSite_mul B hX hk fb σ hσ hdim T _ _).symm
  refine Eq.trans (map_add (jacobianHomAddEquiv B hX hk fb σ hσ T) (Additive.ofMul a)
    (Additive.ofMul b)) ?_
  exact congrArg₂ (· + ·) (zeroToSite_Φ B hX hk fb σ hσ hdim hO T a).symm
    (zeroToSite_Φ B hX hk fb σ hσ hdim hO T b).symm

theorem exists_site (T : Over (Spec (.of L))) (hT : B.Contains T.left) :
    ∃ T' : BigFppfOver B (Spec (.of L)) hk, (Over.post (X := B.obj hk) B.inclusion).obj T' = T :=
  ⟨siteObject B (Spec (.of L)) hk hT T.hom, rfl⟩

include hO in
theorem Φ_comp {T T' : Over (Spec (.of L))} (g : T ⟶ T') (a : T' ⟶ (jacobianGrp B hX hk fb σ hσ).X) :
    Φ B hX hk fb σ hσ hdim hO T (g ≫ a) =
      (G0 B hX hk fb σ hσ hdim).map g.op (Φ B hX hk fb σ hσ hdim hO T' a) := by
  unfold Φ
  rw [op_comp, Functor.map_comp]
  rfl

include hO in
theorem Φ_mul_small (T : Over (Spec (.of L))) (hT : B.Contains T.left)
    (a b : T ⟶ (jacobianGrp B hX hk fb σ hσ).X) :
    Φ B hX hk fb σ hσ hdim hO T (a * b) =
      Φ B hX hk fb σ hσ hdim hO T a * Φ B hX hk fb σ hσ hdim hO T b := by
  obtain ⟨T', rfl⟩ := exists_site B hk T hT
  exact Φ_mul_site B hX hk fb σ hσ hdim hO T' a b

theorem contains_jacobian :
    B.Contains ((jacobianGrp B hX hk fb σ hσ).X.left) :=
  (T0 B hX hk fb σ hσ).left.2

theorem contains_jacobian_sq :
    B.Contains ((jacobianGrp B hX hk fb σ hσ).X ⊗ (jacobianGrp B hX hk fb σ hσ).X).left :=
  Scheme.size_pullback_lt _ _ (contains_jacobian B hX hk fb σ hσ) (contains_jacobian B hX hk fb σ hσ)

include hO in
theorem Φ_mul (T : Over (Spec (.of L))) (a b : T ⟶ (jacobianGrp B hX hk fb σ hσ).X) :
    Φ B hX hk fb σ hσ hdim hO T (a * b) =
      Φ B hX hk fb σ hσ hdim hO T a * Φ B hX hk fb σ hσ hdim hO T b := by
  have key := Φ_mul_small B hX hk fb σ hσ hdim hO
    ((jacobianGrp B hX hk fb σ hσ).X ⊗ (jacobianGrp B hX hk fb σ hσ).X)
    (contains_jacobian_sq B hX hk fb σ hσ) (fst _ _) (snd _ _)
  have hμ : fst (jacobianGrp B hX hk fb σ hσ).X (jacobianGrp B hX hk fb σ hσ).X *
      snd (jacobianGrp B hX hk fb σ hσ).X (jacobianGrp B hX hk fb σ hσ).X =
      μ[(jacobianGrp B hX hk fb σ hσ).X] := by
    change lift (fst _ _) (snd _ _) ≫ μ[(jacobianGrp B hX hk fb σ hσ).X] = _
    simp
  rw [hμ] at key
  have e1 : a * b = lift a b ≫ μ[(jacobianGrp B hX hk fb σ hσ).X] := rfl
  rw [e1, Φ_comp B hX hk fb σ hσ hdim hO, key, map_mul, ← Φ_comp B hX hk fb σ hσ hdim hO,
    ← Φ_comp B hX hk fb σ hσ hdim hO]
  simp

include hO in
theorem Φ_bijective_small (T : Over (Spec (.of L))) (hT : B.Contains T.left) :
    Function.Bijective (Φ B hX hk fb σ hσ hdim hO T) := by
  obtain ⟨T', rfl⟩ := exists_site B hk T hT
  exact Φ_bijective_site B hX hk fb σ hσ hdim hO T'

/-- For an *affine* test scheme `T = Spec R` over `L` too large to lie in the big site, the
comparison map `Hom_L(T, J) → Pic⁰_{C/L,σ}(T)` is still bijective.
Proof: `R` is the filtered colimit of its finitely generated `L`-subalgebras `R_i`, whose spectra
lie in the site (`Φ_bijective_small`); `J` is of finite presentation over `L` so
`Hom(Spec R, J) = colim Hom(Spec R_i, J)` (`Spread.hom_spread`); and `Pic⁰_{C/L,σ}` commutes with
filtered colimits of rings (`Spread.pic_spread_surj`, `Spread.pic_spread_inj`: EGA IV 8.5.2 /
Stacks 0B8W type limit argument for line bundles on the proper finitely presented `C`);
`Φ` is natural (`Φ_comp`).  The formal diagram chase is `Spread.bijective_of_spread`. -/
theorem Φ_bijective_affine_large (T : Over (Spec (.of L))) (hTa : IsAffine T.left)
    (_hT : ¬ B.Contains T.left) :
    Function.Bijective (Φ B hX hk fb σ hσ hdim hO T) := by
  haveI := hTa
  obtain ⟨R, _, _, ⟨e⟩⟩ := Spread.exists_iso_cone_pt T
  let lim := Stacks.FGSubalgebraLimit.specLimitCone L R
  let c := lim.cone.extend e.hom
  have hc : IsLimit c := IsLimit.extendIso _ lim.isLimit
  haveI : LocallyOfFiniteType (jacobianGrp B hX hk fb σ hσ).X.hom :=
    locallyOfFiniteType_picardDegreeComponent_pointed B hX hk fb σ hσ 0
  haveI : LocallyOfFinitePresentation (jacobianGrp B hX hk fb σ hσ).X.hom := inferInstance
  refine Spread.bijective_of_spread (Stacks.FGSubalgebraLimit.specDiagram L R) c
    (jacobianGrp B hX hk fb σ hσ).X (G0 B hX hk fb σ hσ hdim)
    (fun T a => Φ B hX hk fb σ hσ hdim hO T a)
    (fun g a => Φ_comp B hX hk fb σ hσ hdim hO g a) ?_ ?_ ?_ ?_
  · intro a
    obtain ⟨i, g, hg⟩ := Spread.hom_spread R (jacobianGrp B hX hk fb σ hσ).X (e.inv ≫ a)
    refine ⟨i, g, ?_⟩
    change e.hom ≫ lim.cone.π.app i ≫ g = a
    rw [hg, Iso.hom_inv_id_assoc]
  · intro x
    obtain ⟨A, y, hy⟩ := Spread.pic_spread_surj (B.inclusion.map fb) hdim σ hσ R
      ((G0 B hX hk fb σ hσ hdim).map e.inv.op x)
    refine ⟨A, y, ?_⟩
    change (G0 B hX hk fb σ hσ hdim).map (e.hom ≫ lim.cone.π.app A).op y = x
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hy, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp, e.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  · intro i y hy
    have hy' : (G0 B hX hk fb σ hσ hdim).map (lim.cone.π.app i).op y = 1 := by
      have h0 : (G0 B hX hk fb σ hσ hdim).map e.hom.op
          ((G0 B hX hk fb σ hσ hdim).map (lim.cone.π.app i).op y) = 1 := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; exact hy
      have h1 := congrArg ((G0 B hX hk fb σ hσ hdim).map e.inv.op) h0
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e.inv_hom_id, op_id,
        CategoryTheory.Functor.map_id, map_one] at h1
      simpa using h1
    exact Spread.pic_spread_inj (B.inclusion.map fb) hdim σ hσ R i y hy'
  · intro i
    refine Φ_bijective_small B hX hk fb σ hσ hdim hO _ ?_
    haveI : Algebra.FiniteType L i.unop.1 := (Subalgebra.fg_iff_finiteType _).1 i.unop.2
    exact Scheme.size_Spec_lt_of_finiteType B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit L
      i.unop.1 hk

/-- The comparison `Φ` as a morphism of presheaves of sets on `Over (Spec L)`. -/
def Φnat : yoneda.obj (jacobianGrp B hX hk fb σ hσ).X ⟶ G0 B hX hk fb σ hσ hdim ⋙ forget GrpCat where
  app T := TypeCat.ofHom fun a => Φ B hX hk fb σ hσ hdim hO T.unop a
  naturality {T T'} g := by
    ext a
    exact Φ_comp B hX hk fb σ hσ hdim hO g.unop a

include hO in
/-- Bijectivity of `Φ_T` for all test schemes `T` too large for the big site: both sides are
Zariski sheaves on `Over (Spec L)` (`isSheaf_functorZero`, resp. representability of `J`), so
bijectivity on affine test schemes (`Φ_bijective_small` or `Φ_bijective_affine_large`) suffices. -/
theorem Φ_bijective_large (T : Over (Spec (.of L))) (_hT : ¬ B.Contains T.left) :
    Function.Bijective (Φ B hX hk fb σ hσ hdim hO T) := by
  have hF : Presheaf.IsSheaf (Scheme.zariskiTopology.over (Spec (.of L)))
      (yoneda.obj (jacobianGrp B hX hk fb σ hσ).X) :=
    (isSheaf_iff_isSheaf_of_type _ _).2 (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hG := isSheaf_functorZero (B.inclusion.map fb) hdim σ hσ hO
  exact bijective_of_affine (Spec (.of L)) hF hG (Φnat B hX hk fb σ hσ hdim hO)
    (fun Z hZ => by
      by_cases hc : B.Contains Z.left
      · exact Φ_bijective_small B hX hk fb σ hσ hdim hO Z hc
      · exact Φ_bijective_affine_large B hX hk fb σ hσ hdim hO Z hZ hc) T

include hO in
theorem Φ_bijective (T : Over (Spec (.of L))) :
    Function.Bijective (Φ B hX hk fb σ hσ hdim hO T) := by
  by_cases hT : B.Contains T.left
  · exact Φ_bijective_small B hX hk fb σ hσ hdim hO T hT
  · exact Φ_bijective_large B hX hk fb σ hσ hdim hO T hT

include hO in
/-- **The bridge** (with the auxiliary hypotheses made explicit). -/
def bridgeIso : yonedaGrp.obj (jacobianGrp B hX hk fb σ hσ) ≅ G0 B hX hk fb σ hσ hdim :=
  NatIso.ofComponents
    (fun T => MulEquiv.toGrpIso (MulEquiv.ofBijective
      (MonoidHom.mk' (Φ B hX hk fb σ hσ hdim hO T.unop) (Φ_mul B hX hk fb σ hσ hdim hO T.unop))
      (Φ_bijective B hX hk fb σ hσ hdim hO T.unop)))
    (fun {T T'} g => by
      refine GrpCat.hom_ext (MonoidHom.ext fun a => ?_)
      exact (Φ_comp B hX hk fb σ hσ hdim hO g.unop a))

end KLOS.MordellWeil.Jacobian.Bridge

namespace KLOS.MordellWeil.Jacobian

variable {L : Type u} [Field L] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of L))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve L (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety L (B.inclusion.map fb)]
  (σ : Spec (.of L) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)

/-- **Bridge** `jacobianGrp ⇄ functorZero`: for a pointed smooth projective geometrically
irreducible curve over any field, the Jacobian `jacobianGrp` represents the rigidified degree-zero
Picard functor `Pic⁰_{C/L,σ}` on all `L`-schemes.  Modulo the single EXTERNAL continuity input
`Bridge.Φ_bijective_large` (test schemes too large for the big site). -/
theorem exists_iso_functorZero [(picardFunctor B hX hk fb).IsRepresentable] :
    Nonempty (yonedaGrp.obj (jacobianGrp B hX hk fb σ hσ) ≅
      functorZero (B.inclusion.map fb) (topologicalKrullDim_fiber_le_one_of_isCurve L _) σ hσ) := by
  haveI : IsIntegral X := isIntegral_of_smooth_geometricallyIrreducible (B.inclusion.map fb)
  haveI : SmoothOfRelativeDimension 1 (B.inclusion.map fb) :=
    AlgebraicGeometry.smoothOfRelativeDimension_one_of_isCurve L _
  exact ⟨Bridge.bridgeIso B hX hk fb σ hσ _
    (fun U => isIso_bcProj_c (B.inclusion.map fb) σ hσ U)⟩

/-- **Albanese property of the Jacobian**, from the bridge `exists_iso_functorZero` and
`KLOS.AV.jacobian_albanese`. -/
theorem exists_albanese_jacobian_aux (F : Type u) [Field F] [CharZero F]
    (C : Scheme.{u}) (f : C ⟶ Spec (.of F)) [IsCurve F f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety F f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of F) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ (J : Over (Spec (.of F))) (_ : GrpObj J) (_ : IsCommMonObj J) (_ : IsAbelianVariety F J),
      Nonempty (Additive (𝟙_ (Over (Spec (.of F))) ⟶ J) ≃+ picardDegreeZero F f hdim) ∧
      ∃ AJ : Over.mk f ⟶ J, Over.homMk σ (by simpa using hσ) ≫ AJ = η[J] ∧
        ∀ (A : Over (Spec (.of F))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety F A]
          (φ : Over.mk f ⟶ A), Over.homMk σ (by simpa using hσ) ≫ φ = η[A] →
          ∃ h : J ⟶ A, IsMonHom h ∧ AJ ≫ h = φ := by
  obtain ⟨B, hX, hk, fb, rfl⟩ := exists_bigFppfSite_data f
  have := isRepresentable_picardFunctor B hX hk fb
  obtain ⟨h1, h2, h3⟩ := picardDegreeZero_proper_smooth_integral B hX hk fb σ hσ
  have hAV := isAbelianVariety_picardDegreeZero B hX hk fb σ hσ h1 h2 h3
  have hJ : IsAbelianVariety F (jacobianGrp B hX hk fb σ hσ).X :=
    { toIsProperVariety := inferInstanceAs (IsProperVariety F
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom)
      toGeometricallyIntegral := inferInstanceAs (GeometricallyIntegral
        (picardDegreeZeroSubgroup B hX hk fb σ hσ).carrier.X.hom) }
  have : SmoothOfRelativeDimension 1 (B.inclusion.map fb) :=
    AlgebraicGeometry.smoothOfRelativeDimension_one_of_isCurve F _
  have : Smooth (jacobianGrp B hX hk fb σ hσ).X.hom := h2
  have : IsCommMonObj (jacobianGrp B hX hk fb σ hσ).X :=
    isCommMonObj_of_isProper_of_geometricallyIntegral _
  obtain ⟨e⟩ := exists_iso_functorZero B hX hk fb σ hσ
  obtain ⟨-, h0, hu⟩ := KLOS.AV.jacobian_albanese (B.inclusion.map fb)
    (topologicalKrullDim_fiber_le_one_of_isCurve F _) σ hσ e hdim
  refine ⟨(jacobianGrp B hX hk fb σ hσ).X, inferInstance, inferInstance, hJ,
    ⟨jacobianPointsAddEquiv B hX hk fb σ hσ hdim⟩,
    KLOS.AV.abelJacobi (B.inclusion.map fb) (topologicalKrullDim_fiber_le_one_of_isCurve F _)
      σ hσ e, h0, fun A _ _ _ φ hφ => ?_⟩
  obtain ⟨h, ⟨hh, hh'⟩, -⟩ := hu A φ hφ
  exact ⟨h, hh, hh'⟩

end KLOS.MordellWeil.Jacobian

end
