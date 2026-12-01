module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiEtaRestriction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionSurjection
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SubgroupSeparability

@[expose] public section

open CategoryTheory Group

namespace AbsoluteProfiniteRigidity.ProfiniteSeparation

universe u

open CompletionSurjection

noncomputable section

/-- A subgroup is separated by finite quotients if every element outside it
stays outside its image in some finite quotient of the ambient group. -/
def FiniteQuotientSeparable {G : Type u} [Group G]
    (H : Subgroup G) : Prop :=
  ∀ g : G, g ∉ H →
    ∃ Q : FiniteGrp.{u}, ∃ q : G →* Q,
      Function.Surjective q ∧ q g ∉ q '' (H : Set G)

/-- Every finite-index subgroup is separated by a finite quotient. -/
theorem finiteQuotientSeparable_of_finiteIndex
    {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    FiniteQuotientSeparable H := by
  intro g hg
  let N : Subgroup G := H.normalCore
  letI : N.Normal := Subgroup.normalCore_normal H
  letI : N.FiniteIndex := Subgroup.finiteIndex_normalCore H
  letI : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let Q : FiniteGrp.{u} := FiniteGrp.of (G ⧸ N)
  let q : G →* Q := QuotientGroup.mk' N
  refine ⟨Q, q, QuotientGroup.mk'_surjective N, ?_⟩
  rintro ⟨h, hh, heq⟩
  have hdivN : g / h ∈ N := by
    apply QuotientGroup.eq_iff_div_mem.mp
    exact heq.symm
  have hdivH : g / h ∈ H := H.normalCore_le hdivN
  apply hg
  rw [← div_mul_cancel g h]
  exact H.mul_mem hdivH hh

/-- A dense canonical image in the completion remains onto after every
finite quotient. -/
theorem finiteQuotient_surjective_of_dense_etaRange
    {L G Q : Type u} [Group L] [Group G] [Group Q] [Finite Q]
    (rho : L →* G)
    (hdense : DenseRange
      ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom.comp rho))
    (q : G →* Q) (hq : Function.Surjective q) :
    Function.Surjective (q.comp rho) := by
  let etaRho : L →* profiniteCompletion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom.comp rho
  let F := completionMap q
  let rCompletion : L →* profiniteCompletion Q :=
    F.hom.toMonoidHom.comp etaRho
  have hrDense : DenseRange rCompletion := by
    have h := (completionMap_surjective q hq).denseRange.comp hdense
      F.hom.continuous_toFun
    change DenseRange (F ∘ etaRho)
    exact h
  let eQ := CompletionReconstruct.finiteMulEquivCompletion Q
  letI : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  have hrClosed : IsClosed (Set.range rCompletion) :=
    (Set.finite_univ.subset (Set.subset_univ _)).isClosed
  have hrSurjective : Function.Surjective rCompletion := by
    rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hrClosed,
      hrDense.closure_range]
  have hetaQ : Function.Injective
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Q)) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (.mk Q)).2 (by infer_instance)
  intro y
  obtain ⟨a, ha⟩ := hrSurjective
    (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Q) y)
  refine ⟨a, hetaQ ?_⟩
  change ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Q) (q (rho a)) =
    ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Q) y
  rw [← completionMap_eta q (rho a)]
  exact ha

/-- If the canonical image of a homomorphism is dense in the target
completion and its range is separated by finite quotients, the homomorphism
is onto. -/
theorem range_eq_top_of_dense_etaRange_of_separable
    {L G : Type u} [Group L] [Group G] (rho : L →* G)
    (hdense : DenseRange
      ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom.comp rho))
    (hseparable : FiniteQuotientSeparable rho.range) :
    rho.range = ⊤ := by
  apply top_unique
  intro g _
  by_contra hg
  obtain ⟨Q, q, hq, hseparate⟩ := hseparable g hg
  have hqrho : Function.Surjective (q.comp rho) :=
    finiteQuotient_surjective_of_dense_etaRange rho hdense q hq
  obtain ⟨a, ha⟩ := hqrho (q g)
  apply hseparate
  exact ⟨rho a, ⟨a, rfl⟩, ha⟩

/-- Finite-index ranges are therefore onto as soon as their canonical image
is dense in the target completion. -/
theorem range_eq_top_of_dense_etaRange_of_finiteIndex
    {L G : Type u} [Group L] [Group G] (rho : L →* G)
    [rho.range.FiniteIndex]
    (hdense : DenseRange
      ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom.comp rho)) :
    rho.range = ⊤ :=
  range_eq_top_of_dense_etaRange_of_separable rho hdense
    (finiteQuotientSeparable_of_finiteIndex rho.range)

end

end AbsoluteProfiniteRigidity.ProfiniteSeparation

namespace AbsoluteProfiniteRigidity.BianchiEtaRestriction

universe u

open BianchiFiniteQuotients CompletionSurjection ProfiniteSeparation

noncomputable section

/-- Eta-compatibility determines the induced map on completions: it is the
inverse of the original completion equivalence. -/
theorem completionMap_eq_symm_of_eta_compat
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (rho : Lambda →* BianchiGroup 3)
    (hcompat : ∀ a : Lambda,
      etaBianchi (rho a) = completionRepresentation e a) :
    completionMap rho =
      (ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso e.symm).hom := by
  apply ProfiniteGrp.ProfiniteCompletion.lift_unique
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro a
  change completionMap rho
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Lambda) a) =
    e.symm (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Lambda) a)
  rw [CompletionSurjection.completionMap_eta]
  exact hcompat a

/-- In particular, eta-compatibility makes the induced completion map onto. -/
theorem completionMap_surjective_of_eta_compat
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (rho : Lambda →* BianchiGroup 3)
    (hcompat : ∀ a : Lambda,
      etaBianchi (rho a) = completionRepresentation e a) :
    Function.Surjective (completionMap rho) := by
  rw [completionMap_eq_symm_of_eta_compat e rho hcompat]
  exact e.symm.surjective

/-- Eta-compatibility can equivalently be consumed at finite level: the
representation is onto after composition with every finite quotient. -/
theorem fullFiniteQuotientImage_of_eta_compat
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (rho : Lambda →* BianchiGroup 3)
    (hcompat : ∀ a : Lambda,
      etaBianchi (rho a) = completionRepresentation e a) :
    SubgroupSeparability.HasFullFiniteQuotientImage rho :=
  SubgroupSeparability.fullFiniteQuotientImage_of_completionMap_surjective
    rho (completionMap_surjective_of_eta_compat e rho hcompat)

/-- A Bianchi-valued representation compatible with the canonical dense
completion representation is onto whenever its range is separated by finite
quotients. -/
theorem bianchiHom_surjective_of_separable
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (rho : Lambda →* BianchiGroup 3)
    (hcompat : ∀ a : Lambda,
      etaBianchi (rho a) = completionRepresentation e a)
    (hseparable : FiniteQuotientSeparable rho.range) :
    Function.Surjective rho := by
  have hetaRho :
      (ProfiniteGrp.ProfiniteCompletion.eta
        (.mk (BianchiGroup 3))).hom.comp rho =
        completionRepresentation e := by
    ext a
    exact hcompat a
  have hdense : DenseRange
      ((ProfiniteGrp.ProfiniteCompletion.eta
        (.mk (BianchiGroup 3))).hom.comp rho) := by
    rw [hetaRho]
    exact denseRange_completionRepresentation e
  rw [← MonoidHom.range_eq_top]
  exact range_eq_top_of_dense_etaRange_of_separable rho hdense hseparable

/-- In particular, a compatible Bianchi representation with finite-index
image cannot have proper image. -/
theorem bianchiHom_surjective_of_finiteIndex
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (rho : Lambda →* BianchiGroup 3)
    (hcompat : ∀ a : Lambda,
      etaBianchi (rho a) = completionRepresentation e a)
    [rho.range.FiniteIndex] : Function.Surjective rho := by
  apply bianchiHom_surjective_of_separable e rho hcompat
  exact finiteQuotientSeparable_of_finiteIndex rho.range

/-- A paper-style finite-index landing datum. -/
def HasFiniteIndexLandingAutomorphism
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) : Prop :=
  ∃ alpha : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion (BianchiGroup 3),
    ∃ hcert : FiniteLandingCertificate (alpha.trans e),
      let hland := landsInEtaRange_of_finiteCertificate (alpha.trans e) hcert
      (restrictedRepresentation (alpha.trans e) hland).range.FiniteIndex

/-- Finite-index landing already gives the desired discrete equivalence. -/
theorem nonempty_mulEquiv_of_finiteIndexLandingAutomorphism
    {Lambda : Type} [Group Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (hfinite : HasFiniteIndexLandingAutomorphism e) :
    Nonempty (BianchiGroup 3 ≃* Lambda) := by
  obtain ⟨alpha, hcert, hindex⟩ := hfinite
  let ec := alpha.trans e
  let hland : LandsInEtaRange ec :=
    landsInEtaRange_of_finiteCertificate ec hcert
  let rho : Lambda →* BianchiGroup 3 :=
    restrictedRepresentation ec hland
  letI : rho.range.FiniteIndex := hindex
  have hrho : Function.Surjective rho := by
    apply bianchiHom_surjective_of_finiteIndex ec rho
    exact eta_restrictedRepresentation ec hland
  have hirho : Function.Injective rho :=
    restrictedRepresentation_injective ec hland
  exact ⟨(MulEquiv.ofBijective rho ⟨hirho, hrho⟩).symm⟩

end

end AbsoluteProfiniteRigidity.BianchiEtaRestriction
