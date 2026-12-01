module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.Algebra.Category.Grp.IsFinite
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Limits
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExamplesSheaves.ConstantSheafSections
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.ConstantSheaf
public import StacksFrontier.AlgebraicGeometry.Topologies.FpqcSmallEtaleSheaf
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleEssentiallySmall

set_option maxSynthPendingDepth 3

/-!
# F3, step 2 (sections): finiteness of sections over the final object

Proofs of the two sorried section lemmas of `F3Skeleton` (same statements, different names):

* `isSerreClass_finite_sections'`: over a separably closed field, evaluation at the final object
  is an equivalence `Sheaf → AddCommGrpCat`, hence `Finite` pulled back along it is a Serre class.
  (The comparison with Mathlib's small étale site is copied from
  `StacksDraft/AlgebraicGeometry/EtaleCohomology/SeparablyClosedFieldSheaves.lean`, which is
  outside the import closure.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open Stacks.EtaleCohomology

universe t u

namespace KLOS.Descent.Lnt.F3

namespace Sections

variable (k : Type u) [Field k] [IsSepClosed k]

theorem coverByImage_mem (U : (Spec (.of k)).Etale) :
    Sieve.coverByImage (Functor.fromPUnit.{0} (Scheme.Etale.mk (𝟙 (Spec (.of k))))) U ∈
      (Spec (.of k)).smallEtaleTopology U := by
  rw [mem_smallEtaleTopology_iff]
  intro x
  obtain ⟨l, hl, hlx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom
    (𝟙 (Spec (.of k))) x (Subsingleton.elim (α := Spec (.of k)) _ _)
  let g : Scheme.Etale.mk (𝟙 (Spec (.of k))) ⟶ U := MorphismProperty.Over.homMk l hl trivial
  exact ⟨Scheme.Etale.mk (𝟙 (Spec (.of k))), g,
    Presieve.in_coverByImage (Functor.fromPUnit.{0} (Scheme.Etale.mk (𝟙 (Spec (.of k)))))
      (Y := ⟨⟨⟩⟩) g,
    ⟨(default : Spec (.of k)), hlx⟩⟩

instance isDenseSubsite_fromPUnit :
    (Functor.fromPUnit.{0} (Scheme.Etale.mk (𝟙 (Spec (.of k))))).IsDenseSubsite
      (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (Spec (.of k)).smallEtaleTopology := by
  let T : (Spec (.of k)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of k)))
  have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have hT : IsTerminal T := isTerminalOfIsIsoHom T
  have : (Functor.fromPUnit.{0} T).Full :=
    ⟨fun {X Y} f ↦ ⟨eqToHom (Subsingleton.elim X Y), hT.hom_ext _ _⟩⟩
  have : (Functor.fromPUnit.{0} T).Faithful :=
    ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  have : (Functor.fromPUnit.{0} T).IsCoverDense (Spec (.of k)).smallEtaleTopology :=
    ⟨coverByImage_mem k⟩
  refine { functorPushforward_mem_iff := fun {X S} ↦ ?_ }
  rw [GrothendieckTopology.bot_covering]
  constructor
  · intro hS
    by_contra hne
    have hbot : S = ⊥ := by
      ext Y f
      simp only [Sieve.bot_apply, iff_false]
      intro hf
      obtain rfl : Y = X := Subsingleton.elim _ _
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      exact hne (Sieve.id_mem_iff_eq_top.mp hf)
    subst hbot
    rw [Sieve.functorPushforward_bot, mem_smallEtaleTopology_iff] at hS
    obtain ⟨_, _, h, _⟩ := hS (show Spec (.of k) from default)
    exact h
  · rintro rfl
    rw [Sieve.functorPushforward_top]
    exact GrothendieckTopology.top_mem _ _

theorem isEquivalence_sheafSections_final
    (A : Type*) [Category* A] [HasLimitsOfSize.{0, u} A] :
    ((sheafSections (Spec (.of k)).smallEtaleTopology A).obj
      (op (Scheme.Etale.mk (𝟙 (Spec (.of k)))))).IsEquivalence := by
  let G := Functor.fromPUnit.{0} (Scheme.Etale.mk (𝟙 (Spec (.of k))))
  let E : ((Discrete PUnit.{1})ᵒᵖ ⥤ A) ≌ A :=
    (Discrete.opposite PUnit.{1}).congrLeft.trans Functor.equiv
  let e : G.sheafPushforwardContinuous A ⊥ (Spec (.of k)).smallEtaleTopology ⋙
      (sheafBotEquivalence A).functor ⋙ E.functor ≅
      (sheafSections (Spec (.of k)).smallEtaleTopology A).obj
        (op (Scheme.Etale.mk (𝟙 (Spec (.of k))))) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  exact Functor.isEquivalence_of_iso e

/-- Evaluation at the final object of the (Stacks 021B) small étale site of `Spec k` is an
equivalence, `k` separably closed. -/
theorem isEquivalence_eval_final (B : BigEtaleSite.{u}) (hX : B.Contains (Spec (.of k))) :
    ((sheafSections (SmallEtale.topology B (Spec (.of k)) hX) AddCommGrpCat.{u + 1}).obj
      (op (SmallEtale.final B (Spec (.of k)) hX))).IsEquivalence := by
  let G := SmallEtale.toEtaleSite B (Spec (.of k)) hX
  let T : (Spec (.of k)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of k)))
  have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have hT : IsTerminal T := isTerminalOfIsIsoHom T
  have : IsIso (G.obj (SmallEtale.final B (Spec (.of k)) hX)).hom := by
    show IsIso (B.inclusion.map (𝟙 _))
    rw [B.inclusion.map_id]; infer_instance
  have hT' : IsTerminal (G.obj (SmallEtale.final B (Spec (.of k)) hX)) :=
    isTerminalOfIsIsoHom _
  have _ := isEquivalence_sheafSections_final k AddCommGrpCat.{u + 1}
  let P := G.sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (SmallEtale.topology B (Spec (.of k)) hX) (Spec (.of k)).smallEtaleTopology
  haveI : ∀ X : (Spec (.of k)).Etaleᵒᵖ,
      HasLimitsOfShape (StructuredArrow X G.op) AddCommGrpCat.{u + 1} :=
    fun _ ↦ hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have hP : P.IsEquivalence := inferInstance
  let e : P ⋙ (sheafSections (SmallEtale.topology B (Spec (.of k)) hX) AddCommGrpCat.{u + 1}).obj
      (op (SmallEtale.final B (Spec (.of k)) hX)) ≅
      (sheafSections (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u + 1}).obj (op T) :=
    NatIso.ofComponents (fun N ↦ N.obj.mapIso ((hT.uniqueUpToIso hT').op))
      (fun f ↦ (f.hom.naturality _).symm)
  have : (P ⋙ (sheafSections (SmallEtale.topology B (Spec (.of k)) hX) AddCommGrpCat.{u + 1}).obj
      (op (SmallEtale.final B (Spec (.of k)) hX))).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left P _

theorem isSerreClass_finite_sections_aux (B : BigEtaleSite.{u}) (S : B.Scheme)
    {k : Type u} [Field k] [IsSepClosed k] (hS : S.obj = Spec (.of k)) :
    (show ObjectProperty (Sheaf (SmallEtale.topology B S.obj S.property) AddCommGrpCat.{u + 1})
      from fun M => Finite (M.obj.obj (op (SmallEtale.final B S.obj S.property)))).IsSerreClass := by
  obtain ⟨X, hX⟩ := S
  dsimp only at hS ⊢
  subst hS
  have := isEquivalence_eval_final k B hX
  exact inferInstanceAs
    ((AddCommGrpCat.isFinite.{u + 1}).inverseImage
      ((sheafSections (SmallEtale.topology B (Spec (.of k)) hX) AddCommGrpCat.{u + 1}).obj
        (op (SmallEtale.final B (Spec (.of k)) hX)))).IsSerreClass


section Copy

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Locally constant maps as an abelian sheaf -/

/-- The presheaf of abelian groups on the small étale site of `S` inside `B` sending an object
`V` to the group of locally constant `A`-valued maps on the scheme underlying `V`. -/
abbrev locallyConstantMapsAbSmallEtale (A : Type (u + 1)) [AddCommGroup A] :
    (SmallEtale B S hS)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (SmallEtale.toScheme B S hS).op ⋙ locallyConstantMapsAb.{u, u + 1} A

/-- Locally constant `A`-valued maps form a sheaf of abelian groups on the small étale site of
`S` inside `B`: they are an fpqc sheaf on schemes, and the canonical functor to the schemes
over `S` is continuous for the fpqc topology. -/
theorem locallyConstantMapsAb_isSheaf_smallEtale (A : Type (u + 1))
    [AddCommGroup A] :
    Presheaf.IsSheaf (SmallEtale.topology B S hS)
      (locallyConstantMapsAbSmallEtale.{u} B S hS A) :=
  (SmallEtale.toOver B S hS).op_comp_isSheaf_of_isSheaf (SmallEtale.topology B S hS)
    (Scheme.fpqcTopology.{u}.over S) _
    ((Over.forget S).op_comp_isSheaf_of_isSheaf (Scheme.fpqcTopology.{u}.over S)
      Scheme.fpqcTopology.{u} _ (locallyConstantMapsAb_isSheaf_fpqc.{u, 0} A))

/-- The sheaf of abelian groups of locally constant `A`-valued maps on the small étale site of
`S` inside `B`. -/
def locallyConstantSheafAb (A : Type (u + 1)) [AddCommGroup A] :
    Sheaf (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1} :=
  ⟨locallyConstantMapsAbSmallEtale.{u} B S hS A,
    locallyConstantMapsAb_isSheaf_smallEtale.{u} B S hS A⟩

/-- An object of the small étale site with empty underlying scheme is covered by the empty
family. -/
theorem smallEtaleTopology_bot_mem {T : SmallEtale B S hS}
    (hT : IsEmpty ((SmallEtale.toScheme B S hS).obj T)) :
    (⊥ : Sieve T) ∈ SmallEtale.topology B S hS T :=
  openCoverData_bottom (SmallEtale.toScheme B S hS) (SmallEtale.topology B S hS)
    (smallEtale_openCoverData B S hS) hT

/-! ### The comparison from the constant presheaf -/

/-- The map of presheaves of abelian groups on the small étale site of `S` inside `B` sending
`a : A` to the constant map with value `a`. -/
def constantToLocallyConstantMapsAb (A : Type (u + 1)) [AddCommGroup A] :
    (Functor.const (SmallEtale B S hS)ᵒᵖ).obj (AddCommGrpCat.of A) ⟶
      locallyConstantMapsAbSmallEtale.{u} B S hS A where
  app T := AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom
    (X := (SmallEtale.toScheme B S hS).obj T.unop))
  naturality T₁ T₂ f := by
    ext a
    rfl

/-- Two sections of the constant presheaf with the same constant map agree locally on the small
étale site: they agree outright as soon as the underlying scheme has a point, and otherwise the
empty family is a cover. -/
theorem constantToLocallyConstantMapsAb_isLocallyInjective (A : Type (u + 1))
    [AddCommGroup A] :
    Presheaf.IsLocallyInjective (SmallEtale.topology B S hS)
      (constantToLocallyConstantMapsAb.{u} B S hS A) := by
  classical
  refine ⟨fun {T} a b hab => ?_⟩
  change LocallyConstant.const ((SmallEtale.toScheme B S hS).obj T.unop) a =
    LocallyConstant.const ((SmallEtale.toScheme B S hS).obj T.unop) b at hab
  by_cases hab' : a = b
  · subst b
    simp
  · have hEmpty : IsEmpty ((SmallEtale.toScheme B S hS).obj T.unop) :=
      ⟨fun x => hab' (by
        simpa using congrArg
          (fun f : LocallyConstant ((SmallEtale.toScheme B S hS).obj T.unop) A => f x) hab)⟩
    have heq : Presheaf.equalizerSieve
        (F := (Functor.const (SmallEtale B S hS)ᵒᵖ).obj (AddCommGrpCat.of A)) (X := T) a b
          = ⊥ := by
      ext V f
      simp only [Presheaf.equalizerSieve_apply, Sieve.bot_apply]
      exact ⟨fun hf => hab' (by simpa using hf), False.elim⟩
    rw [heq]
    exact smallEtaleTopology_bot_mem B S hS hEmpty

/-- Every locally constant `A`-valued map on an object of the small étale site is locally in
the image of the constant presheaf: the sets on which it is constant form an open cover, and an
open cover is refined by a covering family of the site. -/
theorem constantToLocallyConstantMapsAb_isLocallySurjective (A : Type (u + 1))
    [AddCommGroup A] :
    Presheaf.IsLocallySurjective (SmallEtale.topology B S hS)
      (constantToLocallyConstantMapsAb.{u} B S hS A) := by
  classical
  refine ⟨fun {T} s => ?_⟩
  let s₀ : LocallyConstant ((SmallEtale.toScheme B S hS).obj T) A := s
  choose O hO hx hconst using fun x => s₀.isLocallyConstant.exists_open x
  let U : (SmallEtale.toScheme B S hS).obj T → ((SmallEtale.toScheme B S hS).obj T).Opens :=
    fun x => ⟨O x, hO x⟩
  have hU : TopologicalSpace.IsOpenCover U := by
    rw [TopologicalSpace.IsOpenCover]
    refine le_antisymm le_top fun x _ => ?_
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨x, hx x⟩
  obtain ⟨I, W, a, r, hcover, hmaps⟩ := smallEtale_openCoverData B S hS U hU
  refine SmallEtale.topology B S hS |>.superset_covering ?_ hcover
  intro V f hf
  obtain ⟨i, g, rfl⟩ := (Sieve.mem_ofArrows_iff W a f).mp hf
  refine (Presheaf.imageSieve
    (constantToLocallyConstantMapsAb.{u} B S hS A) s).downward_closed ?_ g
  refine ⟨s₀ (r i), ?_⟩
  show LocallyConstant.const ((SmallEtale.toScheme B S hS).obj (W i)) (s₀ (r i)) =
    LocallyConstant.comapAddMonoidHom
      ((SmallEtale.toScheme B S hS).map (a i)).base.hom s₀
  refine LocallyConstant.ext fun y => ?_
  show s₀ (r i) = s₀ ((SmallEtale.toScheme B S hS).map (a i) y)
  exact (hconst (r i) _ (hmaps i y)).symm


/-! ### Sheafification with coefficients in the étale-cohomology universe -/

/-- The local-bijectivity criterion for abelian sheaves on the small étale site of `S` inside
`B` with coefficients in the universe `u + 1`: the site has objects in `Type (u + 1)`
and morphisms in `Type u`, hence is essentially small in the coefficient universe, and the
criterion transports from a small model taken there. -/
instance (priority := low) smallEtaleTopology_wEqualsLocallyBijective_addCommGrpCat :
    (SmallEtale.topology B S hS).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  have : ∀ T : (SmallEtale B S hS)ᵒᵖ, HasLimitsOfShape
      (StructuredArrow T (equivSmallModel.{u + 1} (SmallEtale B S hS)).inverse.op)
      AddCommGrpCat.{u + 1} :=
    fun _ ↦ hasLimitsOfShape_of_essentiallySmall.{u + 1} _ _
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u,
    u + 1, u + 1, u + 1 + 1, u + 1} (SmallEtale.topology B S hS)

/-! ### The constant abelian sheaf -/

/-- **Stacks 03P5 for the small étale site of a chosen big étale site, with abelian
coefficients.** The constant sheaf of abelian groups with value `A` on the small étale site of
`S` inside `B` is the sheaf of locally constant `A`-valued maps. -/
def constantSheafIsoLocallyConstantMapsAb_smallEtale (A : Type (u + 1))
    [AddCommGroup A] :
    (constantSheaf (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of A) ≅
      locallyConstantSheafAb.{u} B S hS A := by
  haveI := constantToLocallyConstantMapsAb_isLocallyInjective.{u} B S hS A
  haveI := constantToLocallyConstantMapsAb_isLocallySurjective.{u} B S hS A
  have hfac : toSheafify (SmallEtale.topology B S hS)
        ((Functor.const (SmallEtale B S hS)ᵒᵖ).obj (AddCommGrpCat.of A)) ≫
      sheafifyLift (SmallEtale.topology B S hS)
        (constantToLocallyConstantMapsAb.{u} B S hS A)
        (locallyConstantSheafAb.{u} B S hS A).property =
      constantToLocallyConstantMapsAb.{u} B S hS A :=
    toSheafify_sheafifyLift _ _ _
  have hinj : Presheaf.IsLocallyInjective (SmallEtale.topology B S hS)
      (sheafifyLift (SmallEtale.topology B S hS)
        (constantToLocallyConstantMapsAb.{u} B S hS A)
        (locallyConstantSheafAb.{u} B S hS A).property) := by
    rw [← Presheaf.comp_isLocallyInjective_iff (SmallEtale.topology B S hS)
      (toSheafify (SmallEtale.topology B S hS)
        ((Functor.const (SmallEtale B S hS)ᵒᵖ).obj (AddCommGrpCat.of A))), hfac]
    infer_instance
  have hsurj : Presheaf.IsLocallySurjective (SmallEtale.topology B S hS)
      (sheafifyLift (SmallEtale.topology B S hS)
        (constantToLocallyConstantMapsAb.{u} B S hS A)
        (locallyConstantSheafAb.{u} B S hS A).property) := by
    rw [← Presheaf.comp_isLocallySurjective_iff (SmallEtale.topology B S hS)
      (toSheafify (SmallEtale.topology B S hS)
        ((Functor.const (SmallEtale B S hS)ᵒᵖ).obj (AddCommGrpCat.of A))), hfac]
    infer_instance
  haveI : IsIso (ObjectProperty.homMk (sheafifyLift (SmallEtale.topology B S hS)
      (constantToLocallyConstantMapsAb.{u} B S hS A)
      (locallyConstantSheafAb.{u} B S hS A).property) :
      (presheafToSheaf (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1}).obj
          ((Functor.const (SmallEtale B S hS)ᵒᵖ).obj (AddCommGrpCat.of A)) ⟶
        locallyConstantSheafAb.{u} B S hS A) :=
    (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨hinj, hsurj⟩
  have e : (presheafToSheaf (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1}).obj
        ((Functor.const (SmallEtale B S hS)ᵒᵖ).obj (AddCommGrpCat.of A)) ≅
      locallyConstantSheafAb.{u} B S hS A :=
    asIso (ObjectProperty.homMk (sheafifyLift (SmallEtale.topology B S hS)
      (constantToLocallyConstantMapsAb.{u} B S hS A)
      (locallyConstantSheafAb.{u} B S hS A).property))
  exact e

end Copy

section Constant

variable (B : BigEtaleSite.{u}) (U : B.Scheme) (M : Type) [AddCommGroup M] [Finite M]

/-- `H⁰(U, const M)` is finite for a connected scheme `U` (indeed it is `M`). -/
theorem finite_H_zero_constant_aux [ConnectedSpace U.obj]
    [HasExt.{u + 1} (Sheaf (SmallEtale.topology B U.obj U.property) AddCommGrpCat.{u + 1})] :
    Finite (Sheaf.H.{u + 1}
      ((constantSheaf (SmallEtale.topology B U.obj U.property) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} M))) 0) := by
  have hT := SmallEtale.finalIsTerminal B U.obj U.property
  let iso := constantSheafIsoLocallyConstantMapsAb_smallEtale.{u} B U.obj U.property
    (ULift.{u + 1} M)
  let e := ((sheafToPresheaf (SmallEtale.topology B U.obj U.property)
    AddCommGrpCat.{u + 1}).mapIso iso).app (op (SmallEtale.final B U.obj U.property))
  haveI : ConnectedSpace ((SmallEtale.toScheme B U.obj U.property).obj
      (SmallEtale.final B U.obj U.property)) := inferInstanceAs (ConnectedSpace U.obj)
  haveI : Finite (LocallyConstant ((SmallEtale.toScheme B U.obj U.property).obj
      (SmallEtale.final B U.obj U.property)) (ULift.{u + 1} M)) := by
    refine Finite.of_injective (fun f => f (Classical.arbitrary _)) fun f g h => ?_
    refine LocallyConstant.ext fun x => ?_
    rw [f.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x)
      (Set.mem_univ (Classical.arbitrary _)),
      g.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x)
      (Set.mem_univ (Classical.arbitrary _))]
    exact h
  haveI : Finite (((constantSheaf (SmallEtale.topology B U.obj U.property)
      AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} M))).obj.obj
      (op (SmallEtale.final B U.obj U.property))) :=
    haveI : Finite (((sheafToPresheaf (SmallEtale.topology B U.obj U.property)
        AddCommGrpCat.{u + 1}).obj (locallyConstantSheafAb B U.obj U.property
          (ULift.{u + 1} M))).obj (op (SmallEtale.final B U.obj U.property))) :=
      inferInstanceAs (Finite (LocallyConstant ((SmallEtale.toScheme B U.obj U.property).obj
        (SmallEtale.final B U.obj U.property)) (ULift.{u + 1} M)))
    Finite.of_equiv _ e.addCommGroupIsoToAddEquiv.toEquiv.symm
  exact Finite.of_equiv _ (Sheaf.H.equiv₀ _ hT).symm.toEquiv

end Constant

end Sections

end KLOS.Descent.Lnt.F3

end
