module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionReconstruct
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionSurjection

@[expose] public section

open CategoryTheory Group

namespace AbsoluteProfiniteRigidity.BianchiFiniteQuotients

open CompletionSurjection

noncomputable section

/-- The unconditional representation supplied directly by an equivalence of
completions: the competing group maps densely into the profinite completion
of the Bianchi group. -/
def completionRepresentation
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) :
    Lambda →* profiniteCompletion (BianchiGroup 3) :=
  e.symm.toMulEquiv.toMonoidHom.comp
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk Lambda)).hom

/-- The representation in the Bianchi completion has dense image. -/
theorem denseRange_completionRepresentation
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) :
    DenseRange (completionRepresentation e) := by
  have h := e.symm.surjective.denseRange.comp
    (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk Lambda))
    e.symm.continuous
  change DenseRange
    (e.symm ∘ ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Lambda))
  exact h

/-- Residual finiteness makes the dense completion representation faithful. -/
theorem injective_completionRepresentation
    {Lambda : Type} [Group Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda) :
    Function.Injective (completionRepresentation e) := by
  have heta : Function.Injective
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Lambda)) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (.mk Lambda)).2 (by infer_instance)
  exact e.symm.injective.comp heta

/-- Transport a specified finite quotient of the Bianchi group to an
explicit homomorphism from the competing group. -/
def transportedFiniteQuotientMap
    {Lambda Q : Type} [Group Lambda] [Group Q] [Finite Q]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (q : BianchiGroup 3 →* Q) : Lambda →* Q :=
  let E := ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso e.symm
  let F : ProfiniteGrp.ProfiniteCompletion.completion (.mk Lambda) ⟶
      ProfiniteGrp.ProfiniteCompletion.completion (.mk Q) :=
    E.hom ≫ completionMap q
  let rCompletion : Lambda →*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk Q) :=
    F.hom.toMonoidHom.comp
      (ProfiniteGrp.ProfiniteCompletion.eta (.mk Lambda)).hom
  (CompletionReconstruct.finiteMulEquivCompletion Q).symm.toMonoidHom.comp
    rCompletion

/-- Surjective finite Bianchi quotients remain surjective after the explicit
transport. -/
theorem transportedFiniteQuotientMap_surjective
    {Lambda Q : Type} [Group Lambda] [Group Q] [Finite Q]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (q : BianchiGroup 3 →* Q) (hq : Function.Surjective q) :
    Function.Surjective (transportedFiniteQuotientMap e q) := by
  let E := ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso e.symm
  let F : ProfiniteGrp.ProfiniteCompletion.completion (.mk Lambda) ⟶
      ProfiniteGrp.ProfiniteCompletion.completion (.mk Q) :=
    E.hom ≫ completionMap q
  have hFsurjective : Function.Surjective F :=
    (completionMap_surjective q hq).comp e.symm.surjective
  let rCompletion : Lambda →*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk Q) :=
    F.hom.toMonoidHom.comp
      (ProfiniteGrp.ProfiniteCompletion.eta (.mk Lambda)).hom
  have hrDense : DenseRange rCompletion := by
    have h := hFsurjective.denseRange.comp
      (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk Lambda))
      F.hom.continuous_toFun
    change DenseRange
      (F ∘ ProfiniteGrp.ProfiniteCompletion.etaFn (.mk Lambda))
    exact h
  let eQ := CompletionReconstruct.finiteMulEquivCompletion Q
  letI : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  have hrClosed : IsClosed (Set.range rCompletion) :=
    (Set.finite_univ.subset (Set.subset_univ _)).isClosed
  have hrSurjective : Function.Surjective rCompletion := by
    rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hrClosed,
      hrDense.closure_range]
  have hfinal : Function.Surjective
      (eQ.symm.toMonoidHom.comp rCompletion) :=
    eQ.symm.surjective.comp hrSurjective
  simpa only [transportedFiniteQuotientMap, E, F, rCompletion, eQ] using
    hfinal

/-- In particular, every quotient by a finite-index normal subgroup of the
Bianchi group is realized as a quotient of the competing group. -/
def finiteIndexNormalQuotientMap
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (N : FiniteIndexNormalSubgroup (BianchiGroup 3)) :
    Lambda →* (BianchiGroup 3 ⧸ N.toSubgroup) :=
  transportedFiniteQuotientMap e (QuotientGroup.mk' N.toSubgroup)

theorem finiteIndexNormalQuotientMap_surjective
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (N : FiniteIndexNormalSubgroup (BianchiGroup 3)) :
    Function.Surjective (finiteIndexNormalQuotientMap e N) := by
  simpa only [finiteIndexNormalQuotientMap] using
    (transportedFiniteQuotientMap_surjective e
      (QuotientGroup.mk' N.toSubgroup)
      (QuotientGroup.mk'_surjective N.toSubgroup))

end

end AbsoluteProfiniteRigidity.BianchiFiniteQuotients
