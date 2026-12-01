module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps

@[expose] public section

namespace AbsoluteProfiniteRigidity.CompletionReconstruct

open Group

universe u

noncomputable section

/-- A residually finite group is multiplicatively equivalent to its canonical image in its
profinite completion. -/
def etaRangeMulEquiv (G : Type u) [Group G] [ResiduallyFinite G] :
    G ≃* MonoidHom.range (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom := by
  let f := (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  have hf : Function.Injective f := by
    exact (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (.mk G)).2
      (by infer_instance)
  exact MulEquiv.ofBijective f.rangeRestrict ⟨
    fun _ _ h ↦ hf (congrArg Subtype.val h),
    MonoidHom.rangeRestrict_surjective f⟩

/-- The canonical image is dense in the profinite completion. -/
theorem dense_etaRange (G : Type u) [Group G] :
    Dense ((MonoidHom.range (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom :
      Subgroup (profiniteCompletion G)) : Set (profiniteCompletion G)) := by
  rw [MonoidHom.coe_range]
  change DenseRange (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G))
  exact ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)

/-- Finite generation passes to the canonical image. -/
theorem fg_etaRange (G : Type u) [Group G] [FG G] :
    FG (MonoidHom.range (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom) := by
  infer_instance

/-- For a finite group the dense canonical map onto its profinite completion is surjective. -/
theorem etaFn_surjective_of_finite (G : Type u) [Group G] [Finite G] :
    Function.Surjective (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G)) := by
  rw [← Set.range_eq_univ]
  let f := ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G)
  change Set.range f = Set.univ
  calc
    Set.range f = closure (Set.range f) := (Set.finite_range f).isClosed.closure_eq.symm
    _ = Set.univ := (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)).closure_eq

/-- Profinite completion does reconstruct a finite group without any additional rigidity input. -/
def finiteMulEquivCompletion (G : Type u) [Group G] [Finite G] :
    G ≃* profiniteCompletion G := by
  let f := (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  apply MulEquiv.ofBijective f
  refine ⟨?_, etaFn_surjective_of_finite G⟩
  exact (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (.mk G)).2
    (by infer_instance)

/-- Consequently, finite groups are rigid among residually finite groups with equivalent
profinite completions. -/
theorem nonempty_mulEquiv_of_finite_completion_equiv
    (G H : Type u) [Group G] [Group H] [Finite G] [ResiduallyFinite H]
    (e : profiniteCompletion G ≃* profiniteCompletion H) : Nonempty (G ≃* H) := by
  let eG := finiteMulEquivCompletion G
  have hetaH : Function.Injective
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H)) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (.mk H)).2
      (by infer_instance)
  let j : H → G := fun x ↦
    eG.symm (e.symm (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H) x))
  have hj : Function.Injective j :=
    eG.symm.injective.comp (e.symm.injective.comp hetaH)
  let finiteH : Finite H := Finite.of_injective j hj
  let eH := @finiteMulEquivCompletion H _ finiteH
  exact ⟨eG.trans (e.trans eH.symm)⟩

/-- The extra condition needed to restrict an equivalence of profinite completions to the
canonical copies of the original groups. -/
def PreservesEtaRange {G H : Type u} [Group G] [Group H]
    (e : profiniteCompletion G ≃* profiniteCompletion H) : Prop :=
  MonoidHom.range
      (e.toMonoidHom.comp (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom) =
    MonoidHom.range (ProfiniteGrp.ProfiniteCompletion.eta (.mk H)).hom

/-- An equivalence of completions which carries the canonical image of `G` onto that of `H`
restricts to an equivalence of the original residually finite groups. -/
theorem nonempty_mulEquiv_of_preservesEtaRange
    (G H : Type u) [Group G] [Group H] [ResiduallyFinite G] [ResiduallyFinite H]
    (e : profiniteCompletion G ≃* profiniteCompletion H)
    (h : PreservesEtaRange e) : Nonempty (G ≃* H) := by
  let f := e.toMonoidHom.comp (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  have heta : Function.Injective
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G)) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (.mk G)).2
      (by infer_instance)
  have hf : Function.Injective f := by
    intro x y hxy
    apply heta
    exact e.injective hxy
  let ef : G ≃* MonoidHom.range f := MulEquiv.ofBijective f.rangeRestrict ⟨
    fun _ _ hxy ↦ hf (congrArg Subtype.val hxy),
    MonoidHom.rangeRestrict_surjective f⟩
  exact ⟨ef.trans ((MulEquiv.subgroupCongr h).trans (etaRangeMulEquiv H).symm)⟩

end

end AbsoluteProfiniteRigidity.CompletionReconstruct
