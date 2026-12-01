module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.RigidityReduction

@[expose] public section

open CategoryTheory Group

namespace AbsoluteProfiniteRigidity.CompletionSurjection

universe u

noncomputable section

/-- The continuous homomorphism of profinite completions induced by a group
homomorphism. -/
def completionMap {G H : Type u} [Group G] [Group H] (f : G →* H) :
    ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ⟶
      ProfiniteGrp.ProfiniteCompletion.completion (.mk H) :=
  ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom f)

/-- The induced map on completions extends the original homomorphism along the
two canonical dense maps. -/
theorem completionMap_eta {G H : Type u} [Group G] [Group H]
    (f : G →* H) (x : G) :
    completionMap f (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) x) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H) (f x) := by
  have hmap :
      ProfiniteGrp.ProfiniteCompletion.eta (.mk G) ≫
          (forget₂ ProfiniteGrp GrpCat).map (completionMap f) =
        GrpCat.ofHom f ≫ ProfiniteGrp.ProfiniteCompletion.eta (.mk H) := by
    simpa only [completionMap, ProfiniteGrp.profiniteCompletion_map] using
      (ProfiniteGrp.ProfiniteCompletion.lift_eta
        (GrpCat.ofHom f ≫ ProfiniteGrp.ProfiniteCompletion.eta (.mk H)))
  simpa [GrpCat.comp_apply] using!
    (ConcreteCategory.congr_hom hmap x)

/-- A surjection of discrete groups induces a surjection of their profinite
completions.  The proof uses density of the canonical map and compactness of
the source completion. -/
theorem completionMap_surjective {G H : Type u} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (completionMap f) := by
  have hdenseComp : DenseRange
      (completionMap f ∘ ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G)) := by
    have heq :
        completionMap f ∘ ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) =
          ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H) ∘ f := by
      funext x
      exact completionMap_eta f x
    rw [heq]
    change Dense (Set.range
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H) ∘ f))
    rw [hf.range_comp]
    exact ProfiniteGrp.ProfiniteCompletion.denseRange (.mk H)
  have hdense : DenseRange (completionMap f) :=
    DenseRange.of_comp hdenseComp
  have hclosed : IsClosed (Set.range (completionMap f)) :=
    (completionMap f).hom.continuous_toFun.isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hclosed,
    hdense.closure_range]

/-- If the induced map on completions is injective, then the original map is
injective whenever its source is residually finite. -/
theorem injective_of_completionMap_injective
    {G H : Type u} [Group G] [Group H] [ResiduallyFinite G]
    (f : G →* H) (hf : Function.Injective (completionMap f)) :
    Function.Injective f := by
  have heta : Function.Injective
      (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G)) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (.mk G)).2 (by infer_instance)
  intro x y hxy
  apply heta
  apply hf
  simpa only [completionMap_eta] using
    congrArg (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk H)) hxy

/-- The final Hopfian step in the rigidity argument.  Once a surjection from
the competing group to the target has been constructed, an equivalence of
completions makes it an isomorphism, provided the target completion has the
finite-normal-subgroup property used in the profinite Hopf theorem. -/
theorem nonempty_mulEquiv_of_surjective
    {Gamma Lambda : Type u} [Group Gamma] [Group Lambda]
    [ResiduallyFinite Lambda]
    (hfinite : FiniteNormalSubgroupsOfEachIndex (profiniteCompletion Gamma))
    (e : profiniteCompletion Gamma ≃* profiniteCompletion Lambda)
    (rho : Lambda →* Gamma) (hrho : Function.Surjective rho) :
    Nonempty (Gamma ≃* Lambda) := by
  let F : profiniteCompletion Gamma →* profiniteCompletion Gamma :=
    (completionMap rho).hom.toMonoidHom.comp e.toMonoidHom
  have hFsurjective : Function.Surjective F :=
    (completionMap_surjective rho hrho).comp e.surjective
  have hFinjective : Function.Injective F :=
    profinite_injective_of_surjective _ hfinite F hFsurjective
  have hcompInjective : Function.Injective (completionMap rho) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    have hab : a = b := hFinjective (by
      change F a = F b
      exact hxy)
    exact congrArg e hab
  have hrhoInjective : Function.Injective rho :=
    injective_of_completionMap_injective rho hcompInjective
  exact ⟨(MulEquiv.ofBijective rho ⟨hrhoInjective, hrho⟩).symm⟩

end

end AbsoluteProfiniteRigidity.CompletionSurjection
