module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionSurjection
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteAttempt

@[expose] public section

open Group

namespace Submission.ContinuousProfiniteHopf

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionSurjection
open Submission.StrongCompleteAttempt

universe u

noncomputable section

/-- The open normal subgroups of a prescribed finite index, represented by
finite-index normal subgroups together with an openness certificate. -/
def OpenNormalSubgroupsOfIndex (P : Type u) [Group P]
    [TopologicalSpace P] (n : ℕ) :=
  {N : FiniteIndexNormalSubgroup P //
    IsOpen (N.toSubgroup : Set P) ∧ N.toSubgroup.index = n}

/-- Restriction along the dense canonical map sends an open normal subgroup
of a completion to a normal subgroup of the same index in the discrete
group.  Unlike the earlier strong-completeness version, openness is carried
as part of the input. -/
noncomputable def completionOpenNormalSubgroupComap
    {Gamma : Type u} [Group Gamma] {n : ℕ}
    (N : OpenNormalSubgroupsOfIndex (profiniteCompletion Gamma) n) :
    {K : FiniteIndexNormalSubgroup Gamma // K.toSubgroup.index = n} := by
  let eta : Gamma →* profiniteCompletion Gamma :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk Gamma)).hom
  let K : FiniteIndexNormalSubgroup Gamma := N.1.comap eta
  refine ⟨K, ?_⟩
  let Q := profiniteCompletion Gamma ⧸ N.1.toSubgroup
  let q : profiniteCompletion Gamma →* Q :=
    QuotientGroup.mk' N.1.toSubgroup
  let qeta : Gamma →* Q := q.comp eta
  letI : DiscreteTopology Q := QuotientGroup.discreteTopology N.2.1
  have hetaDense : DenseRange eta := by
    change DenseRange
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.mk Gamma))
    exact ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.mk Gamma)
  have hqDense : DenseRange q :=
    (QuotientGroup.mk'_surjective N.1.toSubgroup).denseRange
  have hqetaDense : DenseRange qeta := by
    change DenseRange (q ∘ eta)
    exact hqDense.comp hetaDense continuous_quotient_mk'
  have hqetaSurjective : Function.Surjective qeta :=
    denseRange_discrete.mp hqetaDense
  have hker : qeta.ker = K.toSubgroup := by
    ext x
    change q (eta x) = 1 ↔ eta x ∈ N.1.toSubgroup
    exact QuotientGroup.eq_one_iff (eta x)
  calc
    K.toSubgroup.index = qeta.ker.index :=
      congrArg Subgroup.index hker.symm
    _ = Nat.card (Gamma ⧸ qeta.ker) := qeta.ker.index_eq_card
    _ = Nat.card Q := Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective
        qeta hqetaSurjective).toEquiv
    _ = N.1.toSubgroup.index := N.1.toSubgroup.index_eq_card.symm
    _ = n := N.2.2

/-- Two open normal subgroups of a completion are equal when their
restrictions to the dense discrete subgroup agree. -/
theorem completionOpenNormalSubgroupComap_injective
    {Gamma : Type u} [Group Gamma] (n : ℕ) :
    Function.Injective
      (completionOpenNormalSubgroupComap (Gamma := Gamma) (n := n)) := by
  intro N M hNM
  let eta : Gamma →* profiniteCompletion Gamma :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk Gamma)).hom
  have hetaDense : DenseRange eta := by
    change DenseRange
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.mk Gamma))
    exact ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.mk Gamma)
  have hcomap : N.1.comap eta = M.1.comap eta :=
    congrArg Subtype.val hNM
  apply Subtype.ext
  apply FiniteIndexNormalSubgroup.ext
  apply Set.ext
  intro x
  constructor
  · intro hxN
    by_contra hxM
    have hO : IsOpen
        ((N.1.toSubgroup : Set (profiniteCompletion Gamma)) ∩
          (M.1.toSubgroup : Set (profiniteCompletion Gamma))ᶜ) :=
      N.2.1.inter
        (Subgroup.isClosed_of_isOpen M.1.toSubgroup M.2.1).isOpen_compl
    obtain ⟨g, hgN, hgM⟩ :=
      hetaDense.exists_mem_open hO ⟨x, hxN, hxM⟩
    have hg : eta g ∈ N.1.toSubgroup ↔ eta g ∈ M.1.toSubgroup := by
      change g ∈ (N.1.comap eta).toSubgroup ↔
        g ∈ (M.1.comap eta).toSubgroup
      rw [hcomap]
    exact hgM (hg.mp hgN)
  · intro hxM
    by_contra hxN
    have hO : IsOpen
        ((M.1.toSubgroup : Set (profiniteCompletion Gamma)) ∩
          (N.1.toSubgroup : Set (profiniteCompletion Gamma))ᶜ) :=
      M.2.1.inter
        (Subgroup.isClosed_of_isOpen N.1.toSubgroup N.2.1).isOpen_compl
    obtain ⟨g, hgM, hgN⟩ :=
      hetaDense.exists_mem_open hO ⟨x, hxM, hxN⟩
    have hg : eta g ∈ N.1.toSubgroup ↔ eta g ∈ M.1.toSubgroup := by
      change g ∈ (N.1.comap eta).toSubgroup ↔
        g ∈ (M.1.comap eta).toSubgroup
      rw [hcomap]
    exact hgN (hg.mpr hgM)

/-- A completion of a finitely generated group has only finitely many open
normal subgroups of each prescribed index.  No strong-completeness theorem
is used here. -/
theorem finite_openNormalSubgroupsOfIndex_completion
    (Gamma : Type u) [Group Gamma] [Group.FG Gamma] (n : ℕ) :
    Finite (OpenNormalSubgroupsOfIndex (profiniteCompletion Gamma) n) := by
  letI : Finite
      {K : FiniteIndexNormalSubgroup Gamma // K.toSubgroup.index = n} :=
    finite_normalSubgroupsOfIndex_of_fg Gamma n
  exact Finite.of_injective
    (completionOpenNormalSubgroupComap (Gamma := Gamma) (n := n))
    (completionOpenNormalSubgroupComap_injective
      (Gamma := Gamma) n)

/-- A continuous surjective endomorphism of the profinite completion of a
finitely generated group is injective.  This is the open-normal-only Hopf
argument, and therefore does not require Nikolov--Segal strong completeness. -/
theorem completion_injective_of_continuous_surjective
    (Gamma : Type u) [Group Gamma] [Group.FG Gamma]
    (f : profiniteCompletion Gamma →* profiniteCompletion Gamma)
    (hfContinuous : Continuous f) (hfSurjective : Function.Surjective f) :
    Function.Injective f := by
  rw [← f.ker_eq_bot_iff]
  apply le_antisymm
  · intro x hx
    change f x = 1 at hx
    have hx1 : x = 1 := by
      by_contra hxne
      have h1U : (1 : profiniteCompletion Gamma) ∈ ({x} :
          Set (profiniteCompletion Gamma))ᶜ := by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
          Ne.symm hxne
      obtain ⟨H, hH⟩ :=
        ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
          isOpen_compl_singleton h1U
      let N : FiniteIndexNormalSubgroup (profiniteCompletion Gamma) :=
        H.toFiniteIndexNormalSubgroup
      let C := OpenNormalSubgroupsOfIndex
        (profiniteCompletion Gamma) N.toSubgroup.index
      letI : Finite C :=
        finite_openNormalSubgroupsOfIndex_completion
          Gamma N.toSubgroup.index
      let c : C → C := fun K ↦
        ⟨K.1.comap f, by
          refine ⟨?_, ?_⟩
          · change IsOpen
              (f ⁻¹' (K.1.toSubgroup : Set (profiniteCompletion Gamma)))
            exact K.2.1.preimage hfContinuous
          · change (Subgroup.comap f K.1.toSubgroup).index =
              N.toSubgroup.index
            rw [Subgroup.index_comap_of_surjective
              K.1.toSubgroup hfSurjective]
            exact K.2.2⟩
      have hc : Function.Injective c := by
        intro K L hKL
        apply Subtype.ext
        apply FiniteIndexNormalSubgroup.ext
        have hsub : K.1.toSubgroup = L.1.toSubgroup := by
          apply Subgroup.comap_injective hfSurjective
          simpa only [c,
            FiniteIndexNormalSubgroup.toSubgroup_comap] using
              congrArg (fun M : C ↦ M.1.toSubgroup) hKL
        exact congrArg (fun S : Subgroup (profiniteCompletion Gamma) ↦
          (S : Set (profiniteCompletion Gamma))) hsub
      let n : C := ⟨N, H.isOpen, rfl⟩
      have hnPeriodic : n ∈ Function.periodicPts c :=
        hc.mem_periodicPts n
      obtain ⟨k, hkpos, hk⟩ :=
        Function.mem_periodicPts.mp hnPeriodic
      have hxComap (K : C) : x ∈ (c K).1.toSubgroup := by
        change f x ∈ K.1.toSubgroup
        simpa only [hx] using K.1.toSubgroup.one_mem
      have hxIterate : x ∈ (c^[k] n).1.toSubgroup := by
        obtain ⟨m, rfl⟩ :=
          Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        rw [Function.iterate_succ_apply']
        exact hxComap (c^[m] n)
      have hxN : x ∈ N.toSubgroup := by
        change c^[k] n = n at hk
        have hk' : (c^[k] n).1.toSubgroup = N.toSubgroup := by
          simpa only [n] using
            congrArg (fun K : C ↦ K.1.toSubgroup) hk
        rw [← hk']
        exact hxIterate
      have hxH : x ∈ H := hxN
      have := hH hxH
      simpa using this
    simpa only [Subgroup.mem_bot] using hx1
  · exact bot_le

/-- A single continuity proof for the supplied abstract equivalence is enough
to recover the topological equivalence of completions: compactness and the
Hausdorff target make the inverse continuous automatically. -/
noncomputable def topologicalCompletionEquivOfContinuous
    {Gamma Lambda : Type u} [Group Gamma] [Group Lambda]
    (e : profiniteCompletion Gamma ≃* profiniteCompletion Lambda)
    (heContinuous : Continuous e) :
    profiniteCompletion Gamma ≃ₜ* profiniteCompletion Lambda where
  toMulEquiv := e
  continuous_toFun := heContinuous
  continuous_invFun :=
    heContinuous.continuous_symm_of_equiv_compact_to_t2

/-- Once the abstract equivalence of completions is known to be continuous,
the final Hopf step needs no strong-completeness hypothesis.  In fact, the
argument only needs continuity of the single endomorphism obtained by
following the equivalence with the completion map of `rho`. -/
theorem nonempty_mulEquiv_of_surjective_of_continuous_completion_composite
    {Gamma Lambda : Type u} [Group Gamma] [Group Lambda]
    [Group.FG Gamma] [ResiduallyFinite Lambda]
    (e : profiniteCompletion Gamma ≃* profiniteCompletion Lambda)
    (rho : Lambda →* Gamma) (hrho : Function.Surjective rho) :
    Continuous
      ((completionMap rho).hom.toMonoidHom.comp e.toMonoidHom) →
    Nonempty (Gamma ≃* Lambda) := by
  let F : profiniteCompletion Gamma →* profiniteCompletion Gamma :=
    (completionMap rho).hom.toMonoidHom.comp e.toMonoidHom
  intro hFContinuous
  have hFSurjective : Function.Surjective F :=
    (completionMap_surjective rho hrho).comp e.surjective
  have hFInjective : Function.Injective F :=
    completion_injective_of_continuous_surjective
      Gamma F hFContinuous hFSurjective
  have hcompletionMapInjective : Function.Injective (completionMap rho) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    have hab : a = b := hFInjective (by
      change F a = F b
      exact hxy)
    exact congrArg e hab
  have hrhoInjective : Function.Injective rho :=
    injective_of_completionMap_injective rho hcompletionMapInjective
  exact ⟨(MulEquiv.ofBijective rho
    ⟨hrhoInjective, hrho⟩).symm⟩

/-- Global continuity of the supplied equivalence is one sufficient way to
obtain the relative continuity hypothesis above. -/
theorem nonempty_mulEquiv_of_surjective_of_continuous_completion_equiv
    {Gamma Lambda : Type u} [Group Gamma] [Group Lambda]
    [Group.FG Gamma] [ResiduallyFinite Lambda]
    (e : profiniteCompletion Gamma ≃* profiniteCompletion Lambda)
    (heContinuous : Continuous e)
    (rho : Lambda →* Gamma) (hrho : Function.Surjective rho) :
    Nonempty (Gamma ≃* Lambda) := by
  apply nonempty_mulEquiv_of_surjective_of_continuous_completion_composite
    e rho hrho
  exact (completionMap rho).hom.continuous_toFun.comp heContinuous

end

end Submission.ContinuousProfiniteHopf
