module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.P1
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.PicardQuotient

set_option maxSynthPendingDepth 3

/-!
# Geometry of the total space `T` of the Néron setting (helpers for N1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The composite `T ⟶ U ⟶ ℙ¹_k ⟶ Spec k` is smooth. -/
theorem Setting.smooth_toSpec (h : Setting k U T j π) : Smooth (π ≫ j ≫ P1.toSpec k) := by
  haveI := h.isOpenImmersion
  haveI := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 1
  haveI : Smooth (P1.toSpec k) := by rw [P1.toSpec_eq]; infer_instance
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  infer_instance

theorem Setting.isRegular_T (h : Setting k U T j π) : IsRegular T :=
  haveI := h.smooth_toSpec
  isRegular_of_smooth_over_field (π ≫ j ≫ P1.toSpec k)

theorem Setting.locallyOfFiniteType_toSpec (h : Setting k U T j π) :
    LocallyOfFiniteType (π ≫ j ≫ P1.toSpec k) := by
  haveI := h.smooth_toSpec
  infer_instance

theorem Setting.isLocallyNoetherian_T (h : Setting k U T j π) : IsLocallyNoetherian T := by
  haveI := h.locallyOfFiniteType_toSpec
  exact LocallyOfFiniteType.isLocallyNoetherian (π ≫ j ≫ P1.toSpec k)

theorem Setting.isNormal_T (h : Setting k U T j π) : IsNormal T :=
  isNormal_of_isRegular T h.isRegular_T

/-- A continuous open map with preconnected fibres onto a preconnected space has preconnected
source. -/
theorem preconnectedSpace_of_isOpenMap_of_fibres {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PreconnectedSpace Y] (f : X → Y) (hf : IsOpenMap f)
    (hsurj : Function.Surjective f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) : PreconnectedSpace X := by
  refine ⟨?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  have hdisj' : Disjoint u v := by
    rw [Set.disjoint_iff]
    intro x hx
    have : x ∈ (Set.univ ∩ (u ∩ v) : Set X) := ⟨Set.mem_univ x, hx⟩
    rwa [hdisj] at this
  -- each fibre lies entirely in `u` or in `v`
  have hfibre : ∀ y, f ⁻¹' {y} ⊆ u ∨ f ⁻¹' {y} ⊆ v := fun y =>
    (hfib y).subset_or_subset hu hv hdisj' (fun x _ => hcov (Set.mem_univ x))
  have hd : Disjoint (f '' u) (f '' v) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases hfibre (f a) with h | h
    · exact Set.disjoint_left.mp hdisj' (h (show b ∈ f ⁻¹' {f a} from hab)) hb
    · exact Set.disjoint_left.mp hdisj' ha (h (show a ∈ f ⁻¹' {f a} from rfl))
  have hcover : f '' u ∪ f '' v = Set.univ := by
    rw [← Set.image_union]
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, hcov (Set.mem_univ x), rfl⟩
  have hY : IsPreconnected (Set.univ : Set Y) := isPreconnected_univ
  rcases (isPreconnected_iff_subset_of_disjoint.mp hY) (f '' u) (f '' v) (hf u hu) (hf v hv)
    hcover.ge (by rw [Set.univ_inter]; exact Set.disjoint_iff_inter_eq_empty.mp hd) with h | h
  · left
    intro x _
    obtain ⟨a, ha, haf⟩ := h (Set.mem_univ (f x))
    rcases hfibre (f x) with h' | h'
    · exact h' rfl
    · exact (Set.disjoint_left.mp hdisj' ha (h' (show a ∈ f ⁻¹' {f x} from haf))).elim
  · right
    intro x _
    obtain ⟨a, ha, haf⟩ := h (Set.mem_univ (f x))
    rcases hfibre (f x) with h' | h'
    · exact (Set.disjoint_left.mp hdisj' (h' (show a ∈ f ⁻¹' {f x} from haf)) ha).elim
    · exact h' rfl

theorem Setting.isIntegral_U (h : Setting k U T j π) : IsIntegral U := by
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  exact isIntegral_of_openImmersion (j := j)

/-- The fibre of `π` over a point of `U`, as a subspace of `T`, is connected. -/
theorem Setting.connectedSpace_fibre (h : Setting k U T j π) (y : U) :
    ConnectedSpace (π.base ⁻¹' {y}) := by
  have hc : ConnectedSpace (Scheme.Hom.fiber π y) := h.connected (U.residueField y) _
  exact (Scheme.Hom.fiberHomeo π y).surjective.connectedSpace (Scheme.Hom.fiberHomeo π y).continuous

theorem Setting.surjective_base (h : Setting k U T j π) : Function.Surjective π.base := by
  intro y
  obtain ⟨⟨x, hx⟩⟩ := (h.connectedSpace_fibre y).toNonempty
  exact ⟨x, hx⟩

theorem Setting.connectedSpace_T (h : Setting k U T j π) : ConnectedSpace T := by
  haveI := h.isIntegral_U
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : PreconnectedSpace U := inferInstance
  haveI : PreconnectedSpace T := preconnectedSpace_of_isOpenMap_of_fibres π.base π.isOpenMap
    h.surjective_base fun y => isPreconnected_iff_preconnectedSpace.mpr (h.connectedSpace_fibre y).toPreconnectedSpace
  exact { toNonempty := ⟨(h.surjective_base (Classical.choice h.nonempty)).choose⟩ }

theorem Setting.isIntegral_T (h : Setting k U T j π) : IsIntegral T := by
  haveI := h.isLocallyNoetherian_T
  haveI := h.isNormal_T
  haveI := h.connectedSpace_T
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal

theorem Setting.uniqueFactorizationMonoid_stalk_T (h : Setting k U T j π) (t : T) :
    UniqueFactorizationMonoid (T.presheaf.stalk t) :=
  haveI := h.isRegular_T.isRegularLocalRing_stalk t
  IsRegularLocalRing.uniqueFactorizationMonoid _

end KLOS.Neron

end
