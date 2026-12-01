module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointSupport.Main
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleStalkFrameworkBridge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointSupportDetection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSmallEtaleSiteComparison

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Global sections of a sheaf supported at finitely many closed points

Bounded-site version of `Γ(Z, F) ≃ ∏_{c ∈ C} F_c` (Stacks Tag 0F1F), over a separably closed
field.  The unit `F ⟶ i_{c*} i_c^* F` along the closed immersion of a closed point is an
isomorphism on stalks at points over `c`; hence `F ≅ ∏_c i_{c*} i_c^* F`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace ChowlaDraft
namespace VanishingCycles

open AlgebraicGeometry

section Unit

variable (B : BigEtaleSite.{u}) {Z X : B.Scheme} (i : Z ⟶ X)
  [IsClosedImmersion (B.inclusion.map i)]

/-- The unit of `i^* ⊣ i_*` as a morphism of sheaves. -/
abbrev adjAb : smallEtalePullbackAbOfScheme B i ⊣ SmallEtale.etalePushforward.{u, u + 1} B i :=
  (smallEtaleBaseChange B i).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    (SmallEtale.topology B X.obj X.property) (SmallEtale.topology B Z.obj Z.property)

/-- For a closed immersion `i`, the pullback `i^*` of the unit `F ⟶ i_* i^* F` of the adjunction
`i^* ⊣ i_*` is an isomorphism (since `i^* i_* ≅ id` for a closed immersion). -/
theorem isIso_pullbackAb_map_unit (F : SmallEtaleAbelianSheaf B X) :
    IsIso ((smallEtalePullbackAbOfScheme B i).map ((adjAb B i).unit.app F)) := by
  have hid : (smallEtalePullbackAbOfScheme B i).map ((adjAb B i).unit.app F) ≫
      (adjAb B i).counit.app ((smallEtalePullbackAbOfScheme B i).obj F) = 𝟙 _ :=
    (adjAb B i).left_triangle_components F
  have h : IsIso ((smallEtalePullbackAbOfScheme B i).map ((adjAb B i).unit.app F) ≫
      (adjAb B i).counit.app ((smallEtalePullbackAbOfScheme B i).obj F)) := by
    rw [hid]; exact IsIso.id _
  exact IsIso.of_isIso_comp_right _
    ((adjAb B i).counit.app ((smallEtalePullbackAbOfScheme B i).obj F))

/-- The unit of `i^* ⊣ i_*` is an isomorphism on stalks at geometric points over the closed
subscheme. -/
theorem isIso_stalk_map_unit (F : SmallEtaleAbelianSheaf B X) (s : GeometricPoint X.obj)
    (hs : s.hom default ∈ Set.range (B.inclusion.map i).base) :
    IsIso ((etaleStalkFunctorAbelian B X.obj X.property s).map ((adjAb B i).unit.app F)) := by
  obtain ⟨t, rfl⟩ := exists_geometricPoint_map_eq_of_mem_range B i s hs
  have e := smallEtalePullbackStalkIsoAbelian B i t
  have h1 : IsIso ((etaleStalkFunctorAbelian B Z.obj Z.property t).map
      ((smallEtalePullbackAbOfScheme B i).map ((adjAb B i).unit.app F))) :=
    have := isIso_pullbackAb_map_unit B i F
    inferInstance
  have h2 := e.hom.naturality ((adjAb B i).unit.app F)
  have h3 : (etaleStalkFunctorAbelian B X.obj X.property (t.map (B.inclusion.map i))).map
      ((adjAb B i).unit.app F) =
      e.inv.app F ≫ (etaleStalkFunctorAbelian B Z.obj Z.property t).map
        ((smallEtalePullbackAbOfScheme B i).map ((adjAb B i).unit.app F)) ≫ e.hom.app _ := by
    rw [eq_comm]
    exact (Iso.inv_comp_eq (e.app F)).2 h2
  rw [h3]
  infer_instance

/-- Global sections of a direct image along a closed immersion are the global sections. -/
def gammaPushforwardIso (N : SmallEtaleAbelianSheaf B Z) :
    (Sheaf.Γ (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}).obj
        ((SmallEtale.etalePushforward.{u, u + 1} B i).obj N) ≅
      (Sheaf.Γ (SmallEtale.topology B Z.obj Z.property) AddCommGrpCat.{u + 1}).obj N :=
  (smallEtaleΓNatIsoSectionsAtFinal.{u, u + 1} B X.obj X.property).app _ ≪≫
    N.obj.mapIso (((smallEtaleBaseChange_finalIsTerminal B i).uniqueUpToIso
      (SmallEtale.finalIsTerminal B Z.obj Z.property)).op.symm) ≪≫
    ((smallEtaleΓNatIsoSectionsAtFinal.{u, u + 1} B Z.obj Z.property).app N).symm

end Unit

section Residue

open Stacks.StrictlyHenselian

variable (B : BigEtaleSite.{u}) {K : Type u} [Field K] [IsSepClosed K] (X : B.Scheme)
  (f : X.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] (a : X.obj) (ha : IsClosed ({a} : Set X.obj))

include ha f in
/-- For the inclusion of a closed point `a` (residue field `κ(a)`) and a sheaf `G` on `Spec κ(a)`,
the global sections of `i_{a*} G` are isomorphic to the stalk of `G` at any geometric point `t` of
`Spec κ(a)`. -/
theorem nonempty_gamma_pushforward_iso_stalk
    [IsClosedImmersion (B.inclusion.map (residueFieldIncl B X a))]
    (G : SmallEtaleAbelianSheaf B (residueFieldObj B X a))
    (t : GeometricPoint (residueFieldObj B X a).obj) :
    Nonempty ((Sheaf.Γ (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}).obj
        ((SmallEtale.etalePushforward.{u, u + 1} B (residueFieldIncl B X a)).obj G) ≅
      etaleStalk B _ (residueFieldObj B X a).property t G.obj) := by
  letI : IsSepClosed (ToType (X.obj.residueField a)) := isSepClosed_residueField_of_isClosed f a ha
  letI : StrictlyHenselianLocalRing (ToType (X.obj.residueField a)) :=
    StrictlyHenselianLocalRing.of_isSepClosed _
  refine ⟨gammaPushforwardIso B _ G ≪≫ ?_⟩
  refine (smallEtaleΓNatIsoSectionsAtFinal.{u, u + 1} B _
      (residueFieldObj B X a).property).app G ≪≫ ?_
  exact (etaleStalkIsoFinalSections B (ToType (X.obj.residueField a))
    (residueFieldObj B X a).property t (Subsingleton.elim _ _) G.obj).symm

end Residue

section Decomp

variable (B : BigEtaleSite.{u}) {X : B.Scheme}

/-- The inclusion `Spec κ(a) ⟶ X` of a closed point is a closed immersion. -/
theorem isClosedImmersion_residueFieldIncl (a : X.obj) (ha : IsClosed ({a} : Set X.obj)) :
    IsClosedImmersion (B.inclusion.map (residueFieldIncl B X a)) :=
  isClosed_singleton_iff_isClosedImmersion.mp ha

/-- `i_{a*} i_a^* F` for the closed point `a`. -/
def closedPart (F : SmallEtaleAbelianSheaf B X) (a : X.obj) (ha : IsClosed ({a} : Set X.obj)) :
    SmallEtaleAbelianSheaf B X :=
  haveI := isClosedImmersion_residueFieldIncl B a ha
  (SmallEtale.etalePushforward.{u, u + 1} B (residueFieldIncl B X a)).obj
    ((smallEtalePullbackAbOfScheme B (residueFieldIncl B X a)).obj F)

/-- The unit `F ⟶ i_{a*} i_a^* F`. -/
def closedUnit (F : SmallEtaleAbelianSheaf B X) (a : X.obj) (ha : IsClosed ({a} : Set X.obj)) :
    F ⟶ closedPart B F a ha :=
  haveI := isClosedImmersion_residueFieldIncl B a ha
  (adjAb B (residueFieldIncl B X a)).unit.app F

/-- The stalk at a geometric point lying over the closed point `a` of the unit `F ⟶ i_{a*} i_a^* F`
is an isomorphism. -/
theorem isIso_stalk_map_closedUnit (F : SmallEtaleAbelianSheaf B X) (a : X.obj)
    (ha : IsClosed ({a} : Set X.obj)) (s : GeometricPoint X.obj) (hs : s.hom default = a) :
    IsIso ((etaleStalkFunctorAbelian B X.obj X.property s).map (closedUnit B F a ha)) := by
  haveI := isClosedImmersion_residueFieldIncl B a ha
  exact isIso_stalk_map_unit B (residueFieldIncl B X a) F s
    (by rw [hs]; exact (Scheme.range_fromSpecResidueField a).ge rfl)

/-- The stalk of `i_{a*} i_a^* F` at a geometric point not lying over the closed point `a` vanishes. -/
theorem isZero_stalk_closedPart (F : SmallEtaleAbelianSheaf B X) (a : X.obj)
    (ha : IsClosed ({a} : Set X.obj)) (s : GeometricPoint X.obj) (hs : s.hom default ≠ a) :
    IsZero (etaleStalkFunctorAbelian B X.obj X.property s |>.obj (closedPart B F a ha)) := by
  haveI := isClosedImmersion_residueFieldIncl B a ha
  exact smallEtalePushforward_stalk_isZero_of_not_mem_range B (residueFieldIncl B X a) _ s
    (by
      intro h
      apply hs
      have := (Scheme.range_fromSpecResidueField a).le h
      exact this)

end Decomp

section ProdLemmas

/-- A product of zero objects is zero. -/
theorem isZero_pi_of_forall_isZero {𝒞 : Type*} [Category 𝒞] [HasZeroMorphisms 𝒞] {J : Type*}
    {H : J → 𝒞} [HasProduct H] (h : ∀ k, IsZero (H k)) : IsZero (∏ᶜ H) := by
  rw [IsZero.iff_id_eq_zero]
  exact Pi.hom_ext _ _ fun k => (h k).eq_of_tgt _ _

/-- If all factors but the `j`-th of a product are zero, the projection `∏ᶜ f ⟶ f j` is an
isomorphism. -/
theorem isIso_pi_π_of_isZero {𝒞 : Type*} [Category 𝒞] [HasZeroMorphisms 𝒞] {J : Type*}
    [DecidableEq J] {H : J → 𝒞} [HasProduct H] (j : J) (h : ∀ k, k ≠ j → IsZero (H k)) :
    IsIso (Pi.π H j) := by
  refine ⟨Pi.lift fun k => if hk : k = j then eqToHom (by rw [hk]) else 0, ?_, ?_⟩
  · apply Pi.hom_ext
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · exact (h k hk).eq_of_tgt _ _
  · simp

end ProdLemmas

section Iso

variable (B : BigEtaleSite.{u}) {X : B.Scheme}

/-- The étale stalk functor on abelian sheaves at a geometric point preserves finite limits. -/
instance preservesFiniteLimits_etaleStalkFunctorAbelian (s : GeometricPoint X.obj) :
    PreservesFiniteLimits (etaleStalkFunctorAbelian B X.obj X.property s) := by
  haveI := preservesFiniteLimits_etaleStalkPresheafFunctor B X.obj X.property s
  dsimp only [etaleStalkFunctorAbelian]
  infer_instance

/-- The canonical map `F ⟶ ∏_j i_{a j *} i_{a j}^* F`. -/
def piClosedUnit {ι : Type u} (a : ι → X.obj) (ha : ∀ j, IsClosed ({a j} : Set X.obj))
    (F : SmallEtaleAbelianSheaf B X) :
    F ⟶ ∏ᶜ fun j => closedPart B F (a j) (ha j) :=
  Pi.lift fun j => closedUnit B F (a j) (ha j)

/-- **`F ≅ ∏_c i_{c*} i_c^* F`** for a sheaf whose stalks vanish off finitely many closed
points. -/
theorem isIso_pi_lift_closedUnit {ι : Type u} [Finite ι] [DecidableEq ι] (a : ι → X.obj)
    (hinj : Function.Injective a) (ha : ∀ j, IsClosed ({a j} : Set X.obj))
    (F : SmallEtaleAbelianSheaf B X)
    (hF : ∀ s : GeometricPoint X.obj, (∀ j, s.hom default ≠ a j) →
      IsZero (etaleStalkFunctorAbelian B X.obj X.property s |>.obj F)) :
    IsIso (piClosedUnit B a ha F) := by
  have hfin := Fintype.ofFinite ι
  refine isIso_of_isIso_etaleStalkMap.{u, u + 1} B X.obj X.property _ fun s => ?_
  change IsIso ((etaleStalkFunctorAbelian B X.obj X.property s).map _)
  set P := etaleStalkFunctorAbelian B X.obj X.property s with hP
  set G := fun j => closedPart B F (a j) (ha j) with hG
  have hcomp : ∀ j, P.map (piClosedUnit B a ha F) ≫
      P.map (Pi.π G j) = P.map (closedUnit B F (a j) (ha j)) := fun j => by
    rw [← P.map_comp]; congr 1; exact Pi.lift_comp_π _ _
  let e := piComparison P G
  have hπ : ∀ j, piComparison P G ≫ Pi.π (fun j => P.obj (G j)) j = P.map (Pi.π G j) :=
    fun j => piComparison_comp_π P G j
  by_cases hs : ∃ j, s.hom default = a j
  · obtain ⟨j, hj⟩ := hs
    have h1 : IsIso (P.map (closedUnit B F (a j) (ha j))) :=
      isIso_stalk_map_closedUnit B F (a j) (ha j) s hj
    have h2 : IsIso (Pi.π (fun j => P.obj (G j)) j) :=
      isIso_pi_π_of_isZero j fun k hk =>
        isZero_stalk_closedPart B F (a k) (ha k) s (by rw [hj]; exact fun h => hk (hinj h.symm))
    have h3 : IsIso (P.map (Pi.π G j)) := by
      rw [← hπ j]; infer_instance
    have : IsIso (P.map (piClosedUnit B a ha F) ≫ P.map (Pi.π G j)) := by
      rw [hcomp]; exact h1
    exact IsIso.of_isIso_comp_right _ (P.map (Pi.π G j))
  · push Not at hs
    have hz1 := hF s fun j => hs j
    have hz2 : IsZero (P.obj (∏ᶜ G)) := by
      refine (isZero_pi_of_forall_isZero fun k => ?_).of_iso (asIso (piComparison P G))
      exact isZero_stalk_closedPart B F (a k) (ha k) s (hs k)
    exact ⟨⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩⟩

end Iso

section Sections

variable (B : BigEtaleSite.{u}) {K : Type u} [Field K] [IsSepClosed K] {X : B.Scheme}
  (f : X.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]

include f in
/-- The global sections of `i_{a*} i_a^* F` for a closed point `a` are isomorphic to the stalk of
`F` at any geometric point `s` lying over `a`. -/
theorem nonempty_gamma_closedPart_iso (F : SmallEtaleAbelianSheaf B X) (a : X.obj)
    (ha : IsClosed ({a} : Set X.obj)) (s : GeometricPoint X.obj) (hs : s.hom default = a) :
    Nonempty ((Sheaf.Γ (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}).obj
      (closedPart B F a ha) ≅ (etaleStalkFunctorAbelian B X.obj X.property s).obj F) := by
  haveI := isClosedImmersion_residueFieldIncl B a ha
  obtain ⟨t, rfl⟩ := exists_geometricPoint_map_eq_of_mem_range B (residueFieldIncl B X a) s
    (by rw [hs]; exact (Scheme.range_fromSpecResidueField a).ge rfl)
  obtain ⟨e⟩ := nonempty_gamma_pushforward_iso_stalk B X f a ha
    ((smallEtalePullbackAbOfScheme B (residueFieldIncl B X a)).obj F) t
  exact ⟨e ≪≫ (smallEtalePullbackStalkIsoAbelian B (residueFieldIncl B X a) t).app F⟩

/-- The product in `AddCommGrpCat` is the Pi type. -/
theorem nonempty_addEquiv_pi_of_prod {J : Type u} (g : J → AddCommGrpCat.{u + 1})
    [HasProduct g] : Nonempty ((∏ᶜ g : AddCommGrpCat.{u + 1}) ≃+ ∀ j, g j) :=
  ⟨(IsLimit.conePointUniqueUpToIso (limit.isLimit (Discrete.functor g))
    (AddCommGrpCat.HasLimit.productLimitCone.{u, u + 1} g).isLimit).addCommGroupIsoToAddEquiv⟩

include f in
/-- **Bounded-site version of Tag 0F1F**: global sections of an abelian sheaf whose stalks vanish
off finitely many closed points are the product of the stalks at those points. -/
theorem nonempty_addEquiv_gamma_pi_stalk {ι : Type u} [Finite ι] (a : ι → X.obj)
    (hinj : Function.Injective a) (ha : ∀ j, IsClosed ({a j} : Set X.obj))
    (F : SmallEtaleAbelianSheaf B X)
    (hF : ∀ s : GeometricPoint X.obj, (∀ j, s.hom default ≠ a j) →
      IsZero (etaleStalkFunctorAbelian B X.obj X.property s |>.obj F))
    (s : ι → GeometricPoint X.obj) (hs : ∀ j, (s j).hom default = a j) :
    Nonempty ((Sheaf.Γ (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}).obj F ≃+
      ∀ j, (etaleStalkFunctorAbelian B X.obj X.property (s j)).obj F) := by
  classical
  have hfin := Fintype.ofFinite ι
  haveI := isIso_pi_lift_closedUnit B a hinj ha F hF
  let Γ := Sheaf.Γ (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}
  let G := fun j => closedPart B F (a j) (ha j)
  have e : ∀ j, Nonempty (Γ.obj (G j) ≅ (etaleStalkFunctorAbelian B X.obj X.property (s j)).obj F) :=
    fun j => nonempty_gamma_closedPart_iso B f F (a j) (ha j) (s j) (hs j)
  let e := fun j => (e j).some
  obtain ⟨p⟩ := nonempty_addEquiv_pi_of_prod
    (fun j => (etaleStalkFunctorAbelian B X.obj X.property (s j)).obj F)
  exact ⟨(Γ.mapIso (asIso (piClosedUnit B a ha F)) ≪≫ asIso (piComparison Γ G) ≪≫
    Pi.mapIso e).addCommGroupIsoToAddEquiv.trans p⟩

end Sections

section Bridge

open Stacks.EtaleCohomology

open Classical in
/-- Restricting a Pi type to a subtype of indices is an `AddEquiv` when the other factors are
subsingletons. -/
def addEquivPiSubtype {α : Type*} (p : α → Prop) {P : α → Type*} [∀ a, AddCommGroup (P a)]
    (h : ∀ a, ¬ p a → Subsingleton (P a)) : (∀ a, P a) ≃+ (∀ a : {a // p a}, P a.1) :=
  AddEquiv.ofBijective
    ({ toFun := fun x j => x j.1
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : (∀ a, P a) →+ (∀ a : {a // p a}, P a.1))
    ⟨fun x y hxy => funext fun a => by
        by_cases ha : p a
        · exact congrFun hxy ⟨a, ha⟩
        · exact @Subsingleton.elim _ (h a ha) _ _,
     fun y => ⟨fun a => if ha : p a then y ⟨a, ha⟩ else 0, by
        funext j; simp [j.2]⟩⟩

/-- **Abelian-sheaf case of Tag 0F1F on Mathlib's small étale site**: for `F` with stalks
vanishing off a finite set `C` and at non-closed points, `Γ(Z, F) ≃+ ∏_{c ∈ C} F_{zc c}`. -/
theorem nonempty_addEquiv_sections_pi_stalk_aux
    {k : Type u} [Field k] [IsSepClosed k] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType g] [QuasiCompact g]
    (F : Sheaf Z.smallEtaleTopology Ab.{u + 1}) (C : Set Z) (hC : C.Finite)
    (hF : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
      IsZero ((smallEtaleStalkAb z.hom).obj F))
    (hnc : ∀ z : GeometricPoint Z, ¬ IsClosed (Set.range z.hom) →
      IsZero ((smallEtaleStalkAb z.hom).obj F))
    (zc : ∀ c : C, GeometricPoint Z) (hzc : ∀ c : C, Set.range (zc c).hom = {c.1}) :
    Nonempty ((Sheaf.Γ Z.smallEtaleTopology Ab.{u + 1}).obj F ≃+
      ∀ c : C, (smallEtaleStalkAb (zc c).hom).obj F) := by
  classical
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains Z
  let X : B.Scheme := ⟨Z, hB⟩
  let G := (SmallEtale.sheafEquiv B Z hB Ab.{u + 1}).inverse.obj F
  let st : ∀ s : GeometricPoint Z, (etaleStalkFunctorAbelian B Z hB s).obj G ≅
      (smallEtaleStalkAb s.hom).obj F :=
    fun s => SmallEtale.etaleStalkSheafEquivInverseIso B Z hB Ab.{u + 1} s F
  let ι := {c : C // IsClosed ({c.1} : Set Z)}
  let a : ι → Z := fun j => j.1.1
  have hinj : Function.Injective a := fun x y h => Subtype.ext (Subtype.ext h)
  have ha : ∀ j, IsClosed ({a j} : Set Z) := fun j => j.2
  have hrange : ∀ s : GeometricPoint Z, Set.range s.hom = {s.hom default} := fun s => by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y default]; rfl
    · rintro rfl; exact ⟨default, rfl⟩
  have hzc' : ∀ c : C, (zc c).hom default = c.1 := fun c => by
    have := hrange (zc c)
    rw [hzc c] at this
    exact (Set.singleton_eq_singleton_iff.mp this).symm
  have hF' : ∀ s : GeometricPoint Z, (∀ j : ι, s.hom default ≠ a j) →
      IsZero ((etaleStalkFunctorAbelian B Z hB s).obj G) := by
    intro s hs
    refine IsZero.of_iso ?_ (st s)
    by_cases hcl : IsClosed (Set.range s.hom)
    · apply hF
      rw [hrange s, Set.disjoint_singleton_left]
      intro hxC
      rw [hrange s] at hcl
      exact hs ⟨⟨_, hxC⟩, hcl⟩ rfl
    · exact hnc s hcl
  have := hC.to_subtype
  have : Finite ι := inferInstance
  obtain ⟨e1⟩ := nonempty_addEquiv_gamma_pi_stalk (X := X) B g a hinj ha G hF'
    (fun j => zc j.1) (fun j => hzc' j.1)
  have hsub : ∀ c : C, ¬ IsClosed ({c.1} : Set Z) →
      Subsingleton ((smallEtaleStalkAb (zc c).hom).obj F) := fun c hc =>
    AddCommGrpCat.subsingleton_of_isZero (hnc (zc c) (by rw [hzc c]; exact hc))
  have eA := (((SmallEtale.sheafEquivInverseCompΓIso B Z hB).app F).addCommGroupIsoToAddEquiv.symm.trans
    e1)
  have eB := AddEquiv.piCongrRight fun j : ι =>
      (st (zc j.1)).addCommGroupIsoToAddEquiv
  have eC := (addEquivPiSubtype (fun c : C => IsClosed ({c.1} : Set Z)) hsub).symm
  exact ⟨(eA.trans eB).trans eC⟩

end Bridge

end VanishingCycles
end ChowlaDraft
