module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps

@[expose] public section

open Group
open Filter

namespace AbsoluteProfiniteRigidity

universe u

/-- A profinite group is strongly complete if each of its abstract finite-index
subgroups is open.  Nikolov--Segal says that every topologically finitely
generated profinite group has this property. -/
def StronglyComplete (P : ProfiniteGrp.{u}) : Prop :=
  ∀ H : Subgroup P, H.FiniteIndex → IsOpen (H : Set P)

namespace StronglyComplete

/-- Strong completeness makes every abstract homomorphism from `P` to a
profinite group continuous. -/
theorem continuous_monoidHom {P Q : ProfiniteGrp.{u}}
    (hP : StronglyComplete P) (f : P →* Q) : Continuous f := by
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt, tendsto_def]
  intro U hU
  obtain ⟨V, hVU, hVopen, h1V⟩ := mem_nhds_iff.mp hU
  obtain ⟨N, hNV⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVopen (by simpa using h1V)
  let K : FiniteIndexNormalSubgroup P :=
    N.toFiniteIndexNormalSubgroup.comap f
  have hKopen : IsOpen (K.toSubgroup : Set P) :=
    hP K.toSubgroup K.isFiniteIndex'
  refine mem_of_superset (hKopen.mem_nhds K.toSubgroup.one_mem) ?_
  intro x hx
  apply hVU
  apply hNV
  change f x ∈ N
  exact hx

end StronglyComplete

section SubgroupCorrespondence

variable {P Q : Type u} [Group P] [Group Q]
  [TopologicalSpace P] [TopologicalSpace Q]

/-- A topological group equivalence preserves openness of subgroups. -/
theorem isOpen_mapSubgroup_iff (e : P ≃ₜ* Q) (H : Subgroup P) :
    IsOpen (e.toMulEquiv.mapSubgroup H : Set Q) ↔ IsOpen (H : Set P) := by
  constructor
  · intro h
    have hopen := e.symm.toHomeomorph.isOpenMap
      (e.toMulEquiv.mapSubgroup H : Set Q) h
    rw [e.toMulEquiv.coe_mapSubgroup, Subgroup.coe_map] at hopen
    change IsOpen (⇑e.symm '' (⇑e '' (H : Set P))) at hopen
    have himage : ⇑e.symm '' (⇑e '' (H : Set P)) = (H : Set P) :=
      e.toEquiv.symm_image_image _
    rw [himage] at hopen
    exact hopen
  · intro h
    rw [e.toMulEquiv.coe_mapSubgroup, Subgroup.coe_map]
    exact e.toHomeomorph.isOpenMap (H : Set P) h

/-- An abstract group equivalence preserves subgroup index, hence the
finite-index property. -/
theorem finiteIndex_mapSubgroup_iff (e : P ≃ₜ* Q) (H : Subgroup P) :
    (e.toMulEquiv.mapSubgroup H).FiniteIndex ↔ H.FiniteIndex := by
  change (Subgroup.map e.toMulEquiv.toMonoidHom H).FiniteIndex ↔ H.FiniteIndex
  rw [Subgroup.finiteIndex_iff, Subgroup.finiteIndex_iff,
    Subgroup.index_map_of_bijective e.bijective H]

/-- Under strong completeness, an abstract equivalence of profinite groups
therefore identifies their abstract finite-index subgroups with their open
subgroups. -/
theorem finiteIndex_iff_isOpen_of_stronglyComplete
    {P Q : ProfiniteGrp.{u}} (hP : StronglyComplete P)
    (hQ : StronglyComplete Q) (e : P ≃* Q) (H : Subgroup P) :
    H.FiniteIndex ↔ IsOpen (e.mapSubgroup H : Set Q) := by
  let e' : P ≃ₜ* Q := {
    toMulEquiv := e
    continuous_toFun := hP.continuous_monoidHom e.toMonoidHom
    continuous_invFun := hQ.continuous_monoidHom e.symm.toMonoidHom }
  constructor
  · intro h
    exact hQ _ ((finiteIndex_mapSubgroup_iff e' H).2 h)
  · intro h
    have hHopen : IsOpen (H : Set P) := (isOpen_mapSubgroup_iff e' H).1 h
    exact Subgroup.finiteIndex_iff_finite_quotient.2
      (Subgroup.quotient_finite_of_isOpen H hHopen)

end SubgroupCorrespondence

/-- Upgrade an abstract isomorphism of completions to a topological one once
automatic continuity is available for both sources. -/
def continuousCompletionEquivOfMulEquiv
    {G H : Type u} [Group G] [Group H]
    (hG : StronglyComplete (ProfiniteGrp.ProfiniteCompletion.completion (.mk G)))
    (hH : StronglyComplete (ProfiniteGrp.ProfiniteCompletion.completion (.mk H)))
    (e : profiniteCompletion G ≃* profiniteCompletion H) :
    profiniteCompletion G ≃ₜ* profiniteCompletion H where
  toMulEquiv := e
  continuous_toFun := hG.continuous_monoidHom e.toMonoidHom
  continuous_invFun := hH.continuous_monoidHom e.symm.toMonoidHom

section ProfiniteHopfian

/-- A group has only finitely many finite-index normal subgroups of each
specified index.  This is the exact finiteness input in the standard proof
that finitely generated profinite groups are Hopfian. -/
def FiniteNormalSubgroupsOfEachIndex (G : Type u) [Group G] : Prop :=
  ∀ n : ℕ, Finite
    {N : FiniteIndexNormalSubgroup G // N.toSubgroup.index = n}

/-- A surjective endomorphism of a profinite group is injective as soon as
there are only finitely many finite-index normal subgroups of each index. -/
theorem profinite_injective_of_surjective
    (P : ProfiniteGrp.{u}) (hfinite : FiniteNormalSubgroupsOfEachIndex P)
    (f : P →* P) (hf : Function.Surjective f) : Function.Injective f := by
  rw [← f.ker_eq_bot_iff]
  apply le_antisymm
  · intro x hx
    change f x = 1 at hx
    have hx1 : x = 1 := by
      by_contra hxne
      have h1U : (1 : P) ∈ ({x} : Set P)ᶜ := by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using Ne.symm hxne
      obtain ⟨H, hH⟩ :=
        ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
          isOpen_compl_singleton h1U
      let N : FiniteIndexNormalSubgroup P := H.toFiniteIndexNormalSubgroup
      let C :=
        {K : FiniteIndexNormalSubgroup P // K.toSubgroup.index = N.toSubgroup.index}
      letI : Finite C := by
        dsimp only [C]
        exact hfinite N.toSubgroup.index
      let c : C → C := fun K ↦
        ⟨K.1.comap f, by
          change (Subgroup.comap f K.1.toSubgroup).index = N.toSubgroup.index
          rw [Subgroup.index_comap_of_surjective K.1.toSubgroup hf]
          exact K.2⟩
      have hc : Function.Injective c := by
        intro K L hKL
        apply Subtype.ext
        apply FiniteIndexNormalSubgroup.ext
        have hsub : K.1.toSubgroup = L.1.toSubgroup := by
          apply Subgroup.comap_injective hf
          simpa only [c, FiniteIndexNormalSubgroup.toSubgroup_comap] using
            congrArg (fun M : C ↦ M.1.toSubgroup) hKL
        exact congrArg (fun S : Subgroup P ↦ (S : Set P)) hsub
      let n : C := ⟨N, rfl⟩
      have hnperiodic : n ∈ Function.periodicPts c := hc.mem_periodicPts n
      obtain ⟨k, hkpos, hk⟩ := Function.mem_periodicPts.mp hnperiodic
      have hxcomap (K : C) : x ∈ (c K).1.toSubgroup := by
        change f x ∈ K.1.toSubgroup
        simpa only [hx] using K.1.toSubgroup.one_mem
      have hxiterate : x ∈ (c^[k] n).1.toSubgroup := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        rw [Function.iterate_succ_apply']
        exact hxcomap (c^[m] n)
      have hxN : x ∈ N.toSubgroup := by
        change c^[k] n = n at hk
        have hk' : (c^[k] n).1.toSubgroup = N.toSubgroup := by
          simpa only [n] using congrArg (fun K : C ↦ K.1.toSubgroup) hk
        rw [← hk']
        exact hxiterate
      have hxH : x ∈ H := hxN
      have := hH hxH
      simpa using this
    simpa only [Subgroup.mem_bot] using hx1
  · exact bot_le

/-- Under the same finiteness hypothesis, every surjective endomorphism is an
abstract group automorphism. -/
noncomputable def profiniteMulEquivOfSurjective
    (P : ProfiniteGrp.{u}) (hfinite : FiniteNormalSubgroupsOfEachIndex P)
    (f : P →* P) (hf : Function.Surjective f) : P ≃* P :=
  MulEquiv.ofBijective f ⟨profinite_injective_of_surjective P hfinite f hf, hf⟩

end ProfiniteHopfian

/-- The final assembly separates the two genuinely missing inputs: automatic
continuity of abstract maps out of finitely generated completions, and the
continuous form of absolute profinite rigidity for the concrete group. -/
theorem profinitelyRigid_of_continuous_completion_rigidity
    {Γ : Type u} [Group Γ]
    (hfg : FG Γ) (hrf : ResiduallyFinite Γ)
    (stronglyComplete : ∀ (G : Type u) [Group G] [FG G],
      StronglyComplete (ProfiniteGrp.ProfiniteCompletion.completion (.mk G)))
    (rigid : ∀ (Λ : Type u) [Group Λ] [FG Λ] [ResiduallyFinite Λ],
      Nonempty (profiniteCompletion Γ ≃ₜ* profiniteCompletion Λ) →
        Nonempty (Γ ≃* Λ)) :
    ProfinitelyRigid Γ := by
  refine ⟨hfg, hrf, ?_⟩
  intro Λ _ _ _ h
  obtain ⟨e⟩ := h
  exact rigid Λ ⟨continuousCompletionEquivOfMulEquiv
    (stronglyComplete Γ) (stronglyComplete Λ) e⟩

end AbsoluteProfiniteRigidity
