module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionReconstruct
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionSurjection

@[expose] public section

open CategoryTheory Group

namespace AbsoluteProfiniteRigidity.SubgroupSeparability

open CompletionSurjection

universe u

noncomputable section

/-- A subgroup is closed in the profinite topology when every point outside it
can be separated from it in a finite quotient. -/
def IsFiniteQuotientClosed {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, g ∉ H →
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (q : G →* Q),
      q g ∉ Subgroup.map q H

/-- The subgroup-separability property, restricted to finitely generated
subgroups. -/
def IsLERF (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, Group.FG H → IsFiniteQuotientClosed H

/-- A homomorphism has full image in finite quotients when composing it with
any finite quotient of the codomain remains onto. -/
def HasFullFiniteQuotientImage {L G : Type u} [Group L] [Group G]
    (rho : L →* G) : Prop :=
  ∀ (Q : Type u) [Group Q] [Finite Q] (q : G →* Q),
    Function.Surjective q → Function.Surjective (q.comp rho)

/-- Finite-index subgroups are closed in the finite-quotient topology. -/
theorem finiteIndex_isFiniteQuotientClosed
    {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    IsFiniteQuotientClosed H := by
  intro g hg
  let N : Subgroup G := H.normalCore
  letI : N.Normal := Subgroup.normalCore_normal H
  letI : N.FiniteIndex := Subgroup.finiteIndex_normalCore H
  letI : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  refine ⟨G ⧸ N, inferInstance, inferInstance, q, ?_⟩
  rintro ⟨h, hh, heq⟩
  have hdivN : g / h ∈ N := by
    apply QuotientGroup.eq_iff_div_mem.mp
    exact heq.symm
  have hdivH : g / h ∈ H := H.normalCore_le hdivN
  apply hg
  rw [← div_mul_cancel g h]
  exact H.mul_mem hdivH hh

/-- A finite-quotient-dense homomorphism whose range is profinitely closed is
surjective. -/
theorem surjective_of_fullFiniteQuotientImage_of_closedRange
    {L G : Type u} [Group L] [Group G]
    (rho : L →* G) (hfull : HasFullFiniteQuotientImage rho)
    (hclosed : IsFiniteQuotientClosed rho.range) :
    Function.Surjective rho := by
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  intro g _
  by_contra hg
  obtain ⟨Q, groupQ, finiteQ, q, hq⟩ := hclosed g hg
  letI : Group Q := groupQ
  letI : Finite Q := finiteQ
  let q' : G →* q.range := q.rangeRestrict
  have hq' : Function.Surjective q' :=
    MonoidHom.rangeRestrict_surjective q
  obtain ⟨a, ha⟩ := hfull q.range q' hq' ⟨q g, ⟨g, rfl⟩⟩
  apply hq
  refine ⟨rho a, ⟨a, rfl⟩, ?_⟩
  exact congrArg Subtype.val ha

/-- Consequently, full image in finite quotients already forces a
homomorphism with finite-index range to be onto. -/
theorem surjective_of_fullFiniteQuotientImage_of_finiteIndex
    {L G : Type u} [Group L] [Group G]
    (rho : L →* G) (hfull : HasFullFiniteQuotientImage rho)
    [rho.range.FiniteIndex] : Function.Surjective rho :=
  surjective_of_fullFiniteQuotientImage_of_closedRange rho hfull
    (finiteIndex_isFiniteQuotientClosed rho.range)

/-- The completion construction respects composition. -/
theorem completionMap_comp
    {G H K : Type u} [Group G] [Group H] [Group K]
    (f : G →* H) (g : H →* K) :
    completionMap (g.comp f) = completionMap f ≫ completionMap g := by
  change ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom (g.comp f)) = _
  rw [show GrpCat.ofHom (g.comp f) =
      GrpCat.ofHom f ≫ GrpCat.ofHom g by rfl]
  exact ProfiniteGrp.profiniteCompletion.map_comp _ _

/-- Surjectivity on completions reflects surjectivity when the codomain is
finite. -/
theorem surjective_of_completionMap_surjective_finite
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : G →* Q) (hf : Function.Surjective (completionMap f)) :
    Function.Surjective f := by
  let etaG := ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G)
  let etaQ := ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Q)
  have hdense : DenseRange (etaQ ∘ f) := by
    have h := hf.denseRange.comp
      (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G))
      (completionMap f).hom.continuous_toFun
    have heq : completionMap f ∘ etaG = etaQ ∘ f := by
      funext x
      exact completionMap_eta f x
    rw [← heq]
    exact h
  have hfinite : (Set.range (etaQ ∘ f)).Finite := by
    apply (Set.finite_range etaQ).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  have hclosed : IsClosed (Set.range (etaQ ∘ f)) := hfinite.isClosed
  have hrange : Set.range (etaQ ∘ f) = Set.univ := by
    calc
      Set.range (etaQ ∘ f) = closure (Set.range (etaQ ∘ f)) :=
        hclosed.closure_eq.symm
      _ = Set.univ := hdense.closure_range
  have hetaQ : Function.Injective etaQ :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (.mk Q)).2 (by infer_instance)
  intro y
  have hy : etaQ y ∈ Set.range (etaQ ∘ f) := by rw [hrange]; trivial
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hetaQ hx⟩

/-- A surjective completion map forces full image in every finite quotient. -/
theorem fullFiniteQuotientImage_of_completionMap_surjective
    {L G : Type u} [Group L] [Group G]
    (rho : L →* G) (hrho : Function.Surjective (completionMap rho)) :
    HasFullFiniteQuotientImage rho := by
  intro Q _ _ q hq
  apply surjective_of_completionMap_surjective_finite (q.comp rho)
  rw [completionMap_comp]
  exact (completionMap_surjective q hq).comp hrho

/-- A dense completion map is surjective because its compact image is closed. -/
theorem completionMap_surjective_of_denseRange
    {L G : Type u} [Group L] [Group G] (rho : L →* G)
    (hrho : DenseRange (completionMap rho)) :
    Function.Surjective (completionMap rho) := by
  have hclosed : IsClosed (Set.range (completionMap rho)) :=
    (completionMap rho).hom.continuous_toFun.isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hclosed,
    hrho.closure_range]

/-- Subgroup separability upgrades a dense completion map to a surjective
discrete homomorphism. -/
theorem surjective_of_lerf_of_dense_completionMap
    {L G : Type u} [Group L] [Group G] [Group.FG L]
    (hG : IsLERF G) (rho : L →* G)
    (hrho : DenseRange (completionMap rho)) :
    Function.Surjective rho := by
  apply surjective_of_fullFiniteQuotientImage_of_closedRange rho
  · exact fullFiniteQuotientImage_of_completionMap_surjective rho
      (completionMap_surjective_of_denseRange rho hrho)
  · exact hG rho.range (by infer_instance)

/-- Injectivity together with the preceding LERF bridge gives the desired
abstract equivalence. -/
def mulEquivOf_injective_dense_lerf
    {L G : Type u} [Group L] [Group G] [Group.FG L]
    (hG : IsLERF G) (rho : L →* G) (hinj : Function.Injective rho)
    (hrho : DenseRange (completionMap rho)) : G ≃* L :=
  (MulEquiv.ofBijective rho
    ⟨hinj, surjective_of_lerf_of_dense_completionMap hG rho hrho⟩).symm

end

end AbsoluteProfiniteRigidity.SubgroupSeparability
