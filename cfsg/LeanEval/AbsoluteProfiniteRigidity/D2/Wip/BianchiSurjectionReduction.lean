module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionReconstruct
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionSurjection

@[expose] public section

open CategoryTheory Group

namespace AbsoluteProfiniteRigidity.BianchiSurjectionReduction

universe u

open CompletionSurjection

noncomputable section

/-- A subgroup has a new finite quotient (relative to its ambient group) if
it surjects onto some finite group onto which the ambient group does not
surject. -/
def HasNewFiniteQuotient {G : Type u} [Group G] (L : Subgroup G) : Prop :=
  ∃ Q : FiniteGrp.{u},
    (∃ q : L →* Q, Function.Surjective q) ∧
      ∀ q : G →* Q, ¬ Function.Surjective q

/-- The geometric subgroup theorem needed in Section 7, stated at exactly the
strength claimed in the paper: every proper finitely generated infinite
subgroup has a finite quotient unavailable to the ambient Bianchi group. -/
def ProperInfiniteSubgroupsHaveNewFiniteQuotient : Prop :=
  ∀ L : Subgroup (BianchiGroup 3),
    Group.FG L → Infinite L → L ≠ ⊤ → HasNewFiniteQuotient L

/-- A finite quotient of one group can be transported across a continuous
equivalence of profinite completions. -/
private theorem transport_finite_surjection
    {G H Q : Type u} [Group G] [Group H] [Group Q] [Finite Q]
    (e : profiniteCompletion G ≃ₜ* profiniteCompletion H)
    (q : H →* Q) (hq : Function.Surjective q) :
    ∃ r : G →* Q, Function.Surjective r := by
  let E := ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso e
  let F : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ⟶
      ProfiniteGrp.ProfiniteCompletion.completion (.mk Q) :=
    E.hom ≫ completionMap q
  have hFsurjective : Function.Surjective F :=
    (completionMap_surjective q hq).comp e.surjective
  let etaG : G →* ProfiniteGrp.ProfiniteCompletion.completion (.mk G) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let rCompletion : G →*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk Q) :=
    F.hom.toMonoidHom.comp etaG
  have hrDense : DenseRange rCompletion := by
    have h := hFsurjective.denseRange.comp
      (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G))
      F.hom.continuous_toFun
    change DenseRange (F ∘ ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G))
    exact h
  let eQ := CompletionReconstruct.finiteMulEquivCompletion Q
  letI : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  have hrClosed : IsClosed (Set.range rCompletion) :=
    (Set.finite_univ.subset (Set.subset_univ _)).isClosed
  have hrSurjective : Function.Surjective rCompletion := by
    rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hrClosed,
      hrDense.closure_range]
  let r : G →* Q := eQ.symm.toMonoidHom.comp rCompletion
  exact ⟨r, eQ.symm.surjective.comp hrSurjective⟩

/-- Any Bianchi-valued representation is surjective as soon as its image, if
proper, would have a finite quotient unavailable to the Bianchi group. -/
theorem bianchi_surjective_of_new_finite_quotient_obstruction
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (rho : Lambda →* BianchiGroup 3)
    (hobstruction : rho.range ≠ ⊤ → HasNewFiniteQuotient rho.range) :
    Function.Surjective rho := by
  rw [← MonoidHom.range_eq_top]
  by_contra hrange
  obtain ⟨Q, ⟨q, hq⟩, hnew⟩ := hobstruction hrange
  let qLambda : Lambda →* Q := q.comp rho.rangeRestrict
  have hqLambda : Function.Surjective qLambda :=
    hq.comp (MonoidHom.rangeRestrict_surjective rho)
  obtain ⟨r, hr⟩ := transport_finite_surjection e qLambda hqLambda
  exact hnew r hr

/-- A Bianchi representation with infinite image is onto once the geometric
new-finite-quotient theorem is available. -/
theorem bianchi_surjective_of_infiniteImage_of_subgroup_obstruction
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (rho : Lambda →* BianchiGroup 3)
    (hinfinite : Infinite rho.range)
    (hsubgroups : ProperInfiniteSubgroupsHaveNewFiniteQuotient) :
    Function.Surjective rho :=
  bianchi_surjective_of_new_finite_quotient_obstruction e rho
    (hsubgroups rho.range (by infer_instance) hinfinite)

/-- Combining the preceding surjectivity reduction with the Hopfian bridge
turns the candidate map into the desired abstract group equivalence. -/
theorem bianchi_mulEquiv_of_new_finite_quotient_obstruction
    {Lambda : Type} [Group Lambda] [ResiduallyFinite Lambda]
    (hfinite : FiniteNormalSubgroupsOfEachIndex
      (profiniteCompletion (BianchiGroup 3)))
    (e : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda)
    (rho : Lambda →* BianchiGroup 3)
    (hobstruction : rho.range ≠ ⊤ → HasNewFiniteQuotient rho.range) :
    Nonempty (BianchiGroup 3 ≃* Lambda) := by
  have hrho : Function.Surjective rho :=
    bianchi_surjective_of_new_finite_quotient_obstruction e rho hobstruction
  exact nonempty_mulEquiv_of_surjective hfinite e.toMulEquiv rho hrho

end

end AbsoluteProfiniteRigidity.BianchiSurjectionReduction
